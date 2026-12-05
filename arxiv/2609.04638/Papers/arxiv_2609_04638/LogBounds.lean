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

public import Papers.arxiv_2609_04638.PeligradBounds
public import Papers.arxiv_2609_04638.VarianceBounds
public import PaperLib.Analysis.Asymptotics.RegularVariation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Logarithmic Asymptotics, Test Function $q_0$, and Sum-Integral Bounds (`arXiv:2609.04638`)

This module collects base-$2$ logarithmic identities and asymptotics, the logarithmic test
function $q_0(m) = (\log_2^{\vee 2} m)^{-4}$ (`qZero`) with its slow-variation and
$2_*^i$-growth bounds, general Abel and Cesàro summation lemmas, and sum-to-integral bounds
for Muneya Matsui, *"Can we further improve the central limit theorem for stationary $\rho$-mixing
sequences $?$"*, `arXiv:2609.04638` (`v1`), proved under the standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology Asymptotics

namespace Papers.arxiv_2609_04638

section Log2Algebra

lemma log2_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  rw [log2_def, log2_def, log2_def, Real.logb, Real.logb, Real.logb,
    Real.log_mul hx.ne' hy.ne', add_div]

lemma log2_div_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  rw [log2_def, log2_def, log2_def, Real.logb, Real.logb, Real.logb,
    Real.log_div hx.ne' hy.ne', sub_div]

lemma log2_rpow_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    log2 (x ^ y) = y * log2 x := by
  rw [log2_def, log2_def, Real.logb, Real.logb, Real.log_rpow hx, mul_div_assoc]

lemma log2_exp_eq (y : ℝ) : log2 (Real.exp y) = y / Real.log 2 := by
  rw [log2_def, Real.logb, Real.log_exp]

lemma log2_two_eq_one : log2 2 = 1 := by
  simpa using log2_two_pow 1

lemma log2_ge_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ log2 x :=
  log2_two_eq_one ▸ log2_mono (by norm_num) hx

lemma tendsto_log2_natCast_atTop : Tendsto (fun n : ℕ ↦ log2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.log_pos (by norm_num))

lemma tendsto_log2_div_id_nhds_zero :
    Tendsto (fun x : ℝ ↦ log2 x / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := h1.const_mul (Real.log 2)⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun x ↦ ?_
  rw [log2_def, Real.logb]; ring

lemma tendsto_log2_rpow_neg_nhds_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ log2 (n : ℝ) ^ (-s)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hs).comp tendsto_log2_natCast_atTop

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have : Real.log 2 ≤ Real.log (Real.exp 1) :=
    Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  simpa using this

lemma log_two_le_34 : Real.log 2 ≤ 3 / 4 := by
  have h24 : (2 : ℝ) ^ (4 : ℕ) ≤ Real.exp 3 := by
    have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial] at h2
    norm_num at h2
    linarith
  have hlog := Real.log_le_log (by positivity) h24
  rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith

end Log2Algebra

section QZeroBounds

/-- Test sequence $q_0(m) = (\log_2^{\vee 2} m)^{-4}$ satisfying $\sum q_0^{1/2}(2^i) < \infty$.
-/
noncomputable def qZero (m : ℕ) : ℝ :=
  (log2Vee2 (m : ℝ))⁻¹ ^ 4

lemma qZero_def (m : ℕ) : qZero m = (log2Vee2 (m : ℝ))⁻¹ ^ 4 := by rfl

lemma qZero_pos (m : ℕ) : 0 < qZero m := by
  rw [qZero_def]
  have h1 : 1 ≤ log2Vee2 (m : ℝ) := log2Vee2_ge_one (m : ℝ)
  positivity

lemma qZero_anti : Antitone qZero := by
  intro m n hmn
  rw [qZero_def, qZero_def]
  have hm : 1 ≤ log2Vee2 (m : ℝ) := log2Vee2_ge_one (m : ℝ)
  have hle : log2Vee2 (m : ℝ) ≤ log2Vee2 (n : ℝ) := log2Vee2_mono (Nat.cast_le.mpr hmn)
  have hinv : (log2Vee2 (n : ℝ))⁻¹ ≤ (log2Vee2 (m : ℝ))⁻¹ := inv_anti₀ (by linarith) hle
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv 4

lemma qZero_two_pow (i : ℕ) (hi : 1 ≤ i) : qZero (2 ^ i) = ((i : ℝ)⁻¹) ^ 4 := by
  rw [qZero_def, log2Vee2_def]
  have h2i : (2 : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by
    have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    exact_mod_cast this
  rw [max_eq_left h2i, Nat.cast_pow, Nat.cast_ofNat, log2_two_pow]

lemma qZero_sqrt_summable :
    Summable (fun i : ℕ ↦ Real.sqrt (qZero (2 ^ (i + 1)))) := by
  have hrew : (fun i : ℕ ↦ Real.sqrt (qZero (2 ^ (i + 1)))) =
      fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
    ext i
    rw [qZero_two_pow (i + 1) (by omega), Real.rpow_two]
    have hsq : (((i + 1 : ℕ) : ℝ)⁻¹) ^ 4 = ((((i + 1 : ℕ) : ℝ)⁻¹) ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (sq_nonneg _), inv_pow]
  rw [hrew]
  exact (summable_nat_add_iff 1).mpr ((summable_nat_rpow_inv (p := 2)).mpr (by norm_num))

theorem qZero_isSlowlyVarying : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ qZero ⌊x⌋₊) := by
  have hlog_eq : (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ)) ~[atTop] Real.log := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      Asymptotics.isSlowlyVarying_log.eventually_ne_zero]
    have hlo : Tendsto (fun x : ℝ ↦ 1 - Real.log 2 / Real.log x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hfl_gt : x / 2 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hlog_ge : Real.log x - Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) := by
        rw [← Real.log_div hx_pos.ne' (by norm_num)]
        exact Real.log_le_log (by positivity) hfl_gt.le
      change 1 - Real.log 2 / Real.log x ≤ Real.log (⌊x⌋₊ : ℝ) / Real.log x
      rw [le_div_iff₀ hlogx_pos]
      calc (1 - Real.log 2 / Real.log x) * Real.log x
          = Real.log x - Real.log 2 := by field_simp [hlogx_pos.ne']
        _ ≤ Real.log (⌊x⌋₊ : ℝ) := hlog_ge
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hfl_pos : 0 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      exact (div_le_one hlogx_pos).mpr (Real.log_le_log hfl_pos hfl_le)
  have hsv_log : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ)) :=
    Asymptotics.isSlowlyVarying_log.of_isEquivalent hlog_eq
  have hsv_base := (hsv_log.const_mul (inv_pos.mpr (Real.log_pos one_lt_two))).inv.rpow_const 4
  refine hsv_base.congr ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h2_le_fl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h2_le_r : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h2_le_fl
  rw [qZero_def, log2Vee2_def, max_eq_left h2_le_r, log2_def, Real.logb,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

lemma underlineEll_qZero_pos {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (m : ℕ) :
    0 < underlineEll qZero (underlineH X μ c₂ ε₁ ε₂) m := by
  rw [underlineEll_def]
  exact mul_pos (pow_pos (underlineH_pos X μ hc₂ m) 4) (qZero_pos m)

lemma underlineEll_qZero_anti {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂)
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1) :
    AntitoneOn (underlineEll qZero (underlineH X μ c₂ ε₁ ε₂)) {m : ℕ | 1 ≤ m} := by
  intro m hm n hn hmn
  rw [underlineEll_def, underlineEll_def]
  have hh_le : underlineH X μ c₂ ε₁ ε₂ n ≤ underlineH X μ c₂ ε₁ ε₂ m :=
    underlineH_anti X μ hc₂ hε₁1 hε₂1 hm hmn
  exact mul_le_mul (pow_le_pow_left₀ (underlineH_pos X μ hc₂ n).le hh_le 4)
    (qZero_anti hmn) (qZero_pos n).le (pow_nonneg (underlineH_pos X μ hc₂ m).le 4)

lemma rpow_two_neg_mul_eventually_le {k : ℕ} {c M : ℝ} (hc : 0 < c) (hM : 0 < M) :
    ∀ᶠ i : ℕ in atTop, (i : ℝ) ^ k * (2 : ℝ) ^ (-c * (i : ℝ)) ≤ M := by
  have hlim : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hscale : Tendsto (fun i : ℕ ↦ (c * Real.log 2) * (i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hc (Real.log_pos (by norm_num)))
  have hcomp := (hlim.comp hscale).const_mul (((c * Real.log 2) ^ k)⁻¹)
  rw [mul_zero] at hcomp
  filter_upwards [(tendsto_order.mp hcomp).2 M hM] with i hi
  have hclog : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have heq : ((c * Real.log 2) ^ k)⁻¹ *
      (((c * Real.log 2) * (i : ℝ)) ^ k * Real.exp (-((c * Real.log 2) * (i : ℝ)))) =
      (i : ℝ) ^ k * (2 : ℝ) ^ (-c * (i : ℝ)) := by
    rw [mul_pow (c * Real.log 2) (i : ℝ) k, Real.rpow_def_of_pos (by norm_num)]
    have harg : Real.log 2 * (-c * (i : ℝ)) = -((c * Real.log 2) * (i : ℝ)) := by ring
    rw [harg]; field_simp [hclog.ne']
  rw [← heq]; exact hi.le

lemma twoStar_qZero_eventually_ge_rpow {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IbragimovCondition X μ) {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂)
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1) :
    ∀ᶠ i : ℕ in atTop,
      Nat.floor ((2 : ℝ) ^ ((i : ℝ) / 2)) ≤
        twoStar (underlineEll qZero (underlineH X μ c₂ ε₁ ε₂)) i := by
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₁ : ℕ := Nat.ceil (1 - ε₁) + 1
  have hC₁_pos : 0 < (C₁ : ℝ) := by positivity
  let eps0 : ℝ := ((1 - ε₂) * Real.log 2) / (32 * (C₁ : ℝ))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_order.mp hX.rho_tendsto_zero).2 eps0 (by positivity))
  let C_head : ℝ := 4 * (K : ℝ) / (1 - ε₂)
  have hc_pos : 0 < c₂ ^ 4 * Real.exp (-C_head) := by positivity
  filter_upwards [eventually_ge_atTop (max K 4),
    rpow_two_neg_mul_eventually_le (k := 0) (c := 1 / 8) (by norm_num) hc_pos,
    rpow_two_neg_mul_eventually_le (k := 4) (c := 1 / 4) (by norm_num) one_pos] with
    i hi hi_c hi_q
  have hiK : K ≤ i := (le_max_left _ _).trans hi
  have hi4 : 4 ≤ i := (le_max_right _ _).trans hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le : ∑ j ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ)))),
      rhoCoeff X μ (2 ^ j) ≤ (K : ℝ) + (C₁ : ℝ) * (i : ℝ) * eps0 := by
    have hfl_le_Ci : intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ))) ≤ C₁ * i := by
      rw [Nat.cast_pow, Nat.cast_ofNat, log2_two_pow, intPart_def]
      refine Nat.floor_le_of_le ?_
      have h1 : 1 - ε₁ ≤ (C₁ : ℝ) := by
        have := Nat.le_ceil (1 - ε₁); dsimp only [C₁]; push_cast; linarith
      push_cast; nlinarith
    have hsub : Finset.Icc 1 (intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ)))) ⊆
        Finset.Icc 1 K ∪ Finset.Icc (K + 1) (C₁ * i) := by
      intro j hj; simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (C₁ * i)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have h1 : ∑ j ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ)))),
          rhoCoeff X μ (2 ^ j) ≤
        ∑ j ∈ Finset.Icc 1 K, rhoCoeff X μ (2 ^ j) +
          ∑ j ∈ Finset.Icc (K + 1) (C₁ * i), rhoCoeff X μ (2 ^ j) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ rhoCoeff_nonneg X μ _).trans_eq
        (Finset.sum_union hdisj)
    have hhead : ∑ j ∈ Finset.Icc 1 K, rhoCoeff X μ (2 ^ j) ≤ (K : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ rhoCoeff_le_one X μ _).trans (by simp)
    have htail : ∑ j ∈ Finset.Icc (K + 1) (C₁ * i), rhoCoeff X μ (2 ^ j) ≤
        (C₁ : ℝ) * (i : ℝ) * eps0 := by
      have hpt : ∀ j ∈ Finset.Icc (K + 1) (C₁ * i), rhoCoeff X μ (2 ^ j) ≤ eps0 := fun j hj ↦
        (hK (2 ^ j) ((by simp only [Finset.mem_Icc] at hj; omega : K ≤ j).trans
          (Nat.le_of_lt Nat.lt_two_pow_self))).le
      exact (Finset.sum_le_sum hpt).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have : ((Finset.Icc (K + 1) (C₁ * i)).card : ℝ) ≤ (C₁ : ℝ) * (i : ℝ) := by
          exact_mod_cast (show (Finset.Icc (K + 1) (C₁ * i)).card ≤ C₁ * i by
            rw [Nat.card_Icc]; omega)
        gcongr)
    linarith
  have hh_ge : (2 : ℝ) ^ (-((i : ℝ) / 4)) ≤ underlineH X μ c₂ ε₁ ε₂ (2 ^ i) ^ 4 := by
    rw [underlineH_def, mul_pow, ← Real.exp_nat_mul]
    have hexp_ge : -C_head - ((i : ℝ) / 8) * Real.log 2 ≤
        ((4 : ℕ) : ℝ) * -((∑ j ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ)))),
          rhoCoeff X μ (2 ^ j)) / (1 - ε₂)) := by
      have hdiv : (∑ j ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ)))),
          rhoCoeff X μ (2 ^ j)) / (1 - ε₂) ≤
          ((K : ℝ) + (C₁ : ℝ) * (i : ℝ) * eps0) / (1 - ε₂) :=
        div_le_div_of_nonneg_right hsum_le h1m₂.le
      have heps_eq : ((4 : ℕ) : ℝ) * (((K : ℝ) + (C₁ : ℝ) * (i : ℝ) * eps0) / (1 - ε₂)) =
          C_head + ((i : ℝ) / 8) * Real.log 2 := by
        norm_num; dsimp only [C_head, eps0]; field_simp [h1m₂.ne', hC₁_pos.ne']; ring
      linarith
    have hi_c' : (2 : ℝ) ^ (-((i : ℝ) / 8)) ≤ c₂ ^ 4 * Real.exp (-C_head) := by
      have h1 : (i : ℝ) ^ 0 * (2 : ℝ) ^ (-(1 / 8 : ℝ) * (i : ℝ)) =
          (2 : ℝ) ^ (-((i : ℝ) / 8)) := by
        rw [pow_zero, one_mul]; congr 1; ring
      rwa [h1] at hi_c
    have h2_ge' : (2 : ℝ) ^ (-((i : ℝ) / 4)) ≤
        (c₂ ^ 4 * Real.exp (-C_head)) * (2 : ℝ) ^ (-((i : ℝ) / 8)) := by
      have hsplit2 : (2 : ℝ) ^ (-((i : ℝ) / 4)) =
          (2 : ℝ) ^ (-((i : ℝ) / 8)) * (2 : ℝ) ^ (-((i : ℝ) / 8)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      rw [hsplit2]
      exact mul_le_mul_of_nonneg_right hi_c' (by positivity)
    have hrpow_exp : (c₂ ^ 4 * Real.exp (-C_head)) * (2 : ℝ) ^ (-((i : ℝ) / 8)) =
        c₂ ^ 4 * Real.exp (-C_head - ((i : ℝ) / 8) * Real.log 2) := by
      conv_rhs => rw [sub_eq_add_neg, Real.exp_add]
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2), mul_assoc, neg_mul]
    calc
      (2 : ℝ) ^ (-((i : ℝ) / 4))
          ≤ (c₂ ^ 4 * Real.exp (-C_head)) * (2 : ℝ) ^ (-((i : ℝ) / 8)) := h2_ge'
      _ = c₂ ^ 4 * Real.exp (-C_head - ((i : ℝ) / 8) * Real.log 2) := hrpow_exp
      _ ≤ c₂ ^ 4 * Real.exp (((4 : ℕ) : ℝ) *
            -((∑ j ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ)))),
              rhoCoeff X μ (2 ^ j)) / (1 - ε₂))) := by gcongr
  have hq_ge : (2 : ℝ) ^ (-((i : ℝ) / 4)) ≤ qZero (2 ^ i) := by
    rw [qZero_two_pow i (by omega), inv_pow]
    have hi_q' : (i : ℝ) ^ 4 * (2 : ℝ) ^ (-((i : ℝ) / 4)) ≤ 1 := by
      convert hi_q using 3; ring
    have hpow4 : (i : ℝ) ^ 4 ≤ (2 : ℝ) ^ ((i : ℝ) / 4) := by
      rw [Real.rpow_neg (by norm_num), mul_inv_le_iff₀ (by positivity), one_mul] at hi_q'
      exact hi_q'
    rw [Real.rpow_neg (by norm_num), inv_le_inv₀ (by positivity) (by positivity)]
    exact hpow4
  rw [twoStar_def, intPart_def]
  refine Nat.floor_mono ?_
  rw [underlineEll_def]
  calc
    (2 : ℝ) ^ ((i : ℝ) / 2)
        = (2 : ℝ) ^ (i : ℝ) * ((2 : ℝ) ^ (-((i : ℝ) / 4)) * (2 : ℝ) ^ (-((i : ℝ) / 4))) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ i * (underlineH X μ c₂ ε₁ ε₂ (2 ^ i) ^ 4 * qZero (2 ^ i)) := by
          rw [Real.rpow_natCast]; gcongr

lemma twoStar_qZero_eventually_ge_one {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IbragimovCondition X μ) {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂)
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1) :
    ∀ᶠ i : ℕ in atTop,
      1 ≤ twoStar (underlineEll qZero (underlineH X μ c₂ ε₁ ε₂)) i := by
  filter_upwards [twoStar_qZero_eventually_ge_rpow hX hc₂ hε₁1 hε₂1] with i hi
  have h1 : 1 ≤ Nat.floor ((2 : ℝ) ^ ((i : ℝ) / 2)) :=
    Nat.le_floor (by norm_cast; exact Real.one_le_rpow (by norm_num) (by positivity))
  exact h1.trans hi

lemma twoStar_qZero_eventually_rho_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IbragimovCondition X μ) {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂)
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1) :
    ∀ᶠ i : ℕ in atTop,
      rhoCoeff X μ (twoStar (underlineEll qZero (underlineH X μ c₂ ε₁ ε₂)) i) < 1 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hX.rho_tendsto_zero).2 1 one_pos)
  filter_upwards [twoStar_qZero_eventually_ge_rpow hX hc₂ hε₁1 hε₂1,
    eventually_ge_atTop (2 * K + 4)] with i hi hiK
  have hK_le : K ≤ Nat.floor ((2 : ℝ) ^ ((i : ℝ) / 2)) := by
    refine Nat.le_floor ?_
    have h1 : (K : ℝ) ≤ ((2 ^ (i / 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K ≤ i / 2).trans (Nat.le_of_lt Nat.lt_two_pow_self)
    refine h1.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : ((i / 2 : ℕ) : ℝ) * 2 ≤ (i : ℝ) := by exact_mod_cast Nat.div_mul_le_self i 2
      linarith)
  exact hK _ (hK_le.trans hi)

lemma log2_twoStar_qZero_sub_ge {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IbragimovCondition X μ) {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1) :
    ∀ᶠ i : ℕ in atTop,
      (i : ℝ) - (4 / ((1 - ε₂) * Real.log 2)) *
        (∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j)) -
        4 * log2 (i : ℝ) - 4 * |log2 c₂| - 4 ≤
        log2 (twoStar (underlineEll qZero (underlineH X μ c₂ ε₁ ε₂)) i : ℝ) := by
  let ellUnder := underlineEll qZero (underlineH X μ c₂ ε₁ ε₂)
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [twoStar_qZero_eventually_ge_rpow hX hc₂ hε₁1 hε₂1,
    eventually_ge_atTop 4] with i hi hi4
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hell_ge' : (2 : ℝ) ^ (-((i : ℝ) / 2) - 1) ≤ ellUnder (2 ^ i) := by
    have hfl_r : (Nat.floor ((2 : ℝ) ^ ((i : ℝ) / 2)) : ℝ) ≤ (twoStar ellUnder i : ℝ) := by
      exact_mod_cast hi
    have hfl_lo : (2 : ℝ) ^ ((i : ℝ) / 2) - 1 < (Nat.floor ((2 : ℝ) ^ ((i : ℝ) / 2)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hts_hi : (twoStar ellUnder i : ℝ) ≤ (2 : ℝ) ^ i * ellUnder (2 ^ i) := by
      rw [twoStar_def, intPart_def]
      exact Nat.floor_le (mul_nonneg (by positivity) (underlineEll_qZero_pos X μ hc₂ _).le)
    have h2i_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) / 2) :=
      (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi4
        linarith))
    have h1 : (2 : ℝ) ^ ((i : ℝ) / 2) / 2 ≤ (2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i) := by
      rw [Real.rpow_natCast]; linarith
    have h3 : (2 : ℝ) ^ ((i : ℝ) / 2) / 2 =
        (2 : ℝ) ^ (i : ℝ) * (2 : ℝ) ^ (-((i : ℝ) / 2) - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    exact le_of_mul_le_mul_left (h3 ▸ h1) (by positivity)
  have hts_ge_half : (2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i) / 2 ≤ (twoStar ellUnder i : ℝ) := by
    have hts_lo : (2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i) - 1 < (twoStar ellUnder i : ℝ) := by
      rw [twoStar_def, intPart_def, ← Real.rpow_natCast]; exact Nat.sub_one_lt_floor _
    have hprod_ge2 : 2 ≤ (2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((i : ℝ) / 2 - 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi4
                linarith)
        _ = (2 : ℝ) ^ (i : ℝ) * (2 : ℝ) ^ (-((i : ℝ) / 2) - 1) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i) :=
              mul_le_mul_of_nonneg_left hell_ge' (by positivity)
    linarith
  have hlog_ts : log2 ((2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i)) - 1 ≤
      log2 (twoStar ellUnder i : ℝ) := by
    have hhalf : log2 (((2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i)) / 2) =
        log2 ((2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i)) - 1 := by
      rw [log2_div_pos (mul_pos (by positivity) (underlineEll_qZero_pos X μ hc₂ _)) two_pos,
        log2_two_eq_one]
    exact hhalf ▸ log2_mono
      (div_pos (mul_pos (by positivity) (underlineEll_qZero_pos X μ hc₂ _)) two_pos) hts_ge_half
  have hlog_ell : log2 ((2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i)) =
      (i : ℝ) + 4 * log2 c₂ -
        (4 / ((1 - ε₂) * Real.log 2)) *
          (∑ j ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ)))),
            rhoCoeff X μ (2 ^ j)) -
        4 * log2 (i : ℝ) := by
    dsimp only [ellUnder]
    rw [underlineEll_def, underlineH_def, qZero_two_pow i (by omega)]
    rw [log2_def, Real.logb,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_inv,
      Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow (by norm_num)]
    simp only [log2_def, Real.logb]
    field_simp [hlog2_pos.ne', h1m₂.ne']
    ring
  have hfl_le_i : intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ))) ≤ i := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log2_two_pow, intPart_def]
    exact Nat.floor_le_of_le (by nlinarith)
  have hsum_le : ∑ j ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (((2 ^ i : ℕ) : ℝ)))),
      rhoCoeff X μ (2 ^ j) ≤ ∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl_le_i)
      fun _ _ _ ↦ rhoCoeff_nonneg X μ _
  have hc₂_abs : -|log2 c₂| ≤ log2 c₂ := neg_abs_le (log2 c₂)
  have hcoeff_nn : 0 ≤ 4 / ((1 - ε₂) * Real.log 2) := by positivity
  nlinarith

end QZeroBounds

section GeneralAbelCesaroBounds

theorem twoStar_eventually_ge_rpow_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    {q₀ : ℕ → ℝ} (_hq₀_pos : ∀ n : ℕ, 1 ≤ n → 0 < q₀ n)
    (hq₀_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₀ ⌊x⌋₊))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ i : ℕ in atTop,
      2 ^ intPart ((1 - θ) * (i : ℝ)) ≤
        twoStar (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) i := by
  let hUnder : ℕ → ℝ := underlineH X μ c₂ ε₁ ε₂
  let ellUnder : ℕ → ℝ := underlineEll q₀ hUnder
  have hu_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ hUnder ⌊x⌋₊) :=
    underlineH_isSlowlyVarying hX hc₂ hε₁1 hε₂1
  have hell_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ ellUnder ⌊x⌋₊) := by
    have h4 : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ (hUnder ⌊x⌋₊) ^ 4) := by
      simpa [Real.rpow_natCast] using hu_sv.rpow_const 4
    exact (h4.mul hq₀_sv).congr (Eventually.of_forall fun x ↦ by simp [ellUnder, underlineEll_def])
  have hell_meas : Measurable (fun x : ℝ ↦ ellUnder ⌊x⌋₊) :=
    Measurable.comp (g := ellUnder) measurable_from_nat Nat.measurable_floor
  have h2i_top : Tendsto (fun i : ℕ ↦ ((2 ^ i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun i hi ↦ hi.trans Nat.lt_two_pow_self.le⟩)
  have hell_pow_top :
      Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ (θ * (i : ℝ)) * ellUnder (2 ^ i)) atTop atTop :=
    ((hell_sv.tendsto_rpow_mul_atTop hell_meas hθ0).comp h2i_top).congr fun i ↦ by
      dsimp only [Function.comp_apply]
      rw [Nat.floor_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 2; ring
  filter_upwards [hell_pow_top.eventually_ge_atTop 1] with i hi
  have h1mθ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
  have hell_ge : (2 : ℝ) ^ (-(θ * (i : ℝ))) ≤ ellUnder (2 ^ i) := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    rwa [mul_comm]
  have hprod_ge : (2 : ℝ) ^ ((1 - θ) * (i : ℝ)) ≤ (2 : ℝ) ^ (i : ℝ) * ellUnder (2 ^ i) := by
    rw [show (1 - θ) * (i : ℝ) = (i : ℝ) + -(θ * (i : ℝ)) by ring, Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_left hell_ge (by positivity)
  have h2fl_le : ((2 ^ intPart ((1 - θ) * (i : ℝ)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((1 - θ) * (i : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, intPart_def]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
  have h2fl_lt : ((2 ^ intPart ((1 - θ) * (i : ℝ)) : ℕ) : ℝ) <
      (twoStar ellUnder i : ℝ) + 1 := by
    rw [Real.rpow_natCast] at hprod_ge
    simp only [twoStar_def, intPart_def] at h2fl_le ⊢
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ i * ellUnder (2 ^ i))]
  have hnat : 2 ^ intPart ((1 - θ) * (i : ℝ)) < twoStar ellUnder i + 1 := by
    exact_mod_cast h2fl_lt
  exact Nat.lt_succ_iff.mp hnat

private lemma abel_sum_antitone_le {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc_cum : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, c i ≤ C * ((m : ℝ) + 1)) (M : ℕ) :
    ∀ {a : ℕ → ℝ}, Antitone a → (∀ i : ℕ, 0 ≤ a i) →
      ∑ i ∈ Finset.Icc 1 M, c i * a i ≤ C * (a 1 + ∑ i ∈ Finset.Icc 1 M, a i) := by
  induction M with
  | zero =>
    intro a _ ha_nn
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, add_zero]
    exact mul_nonneg hC (ha_nn 1)
  | succ m ihm =>
    intro a ha_anti ha_nn
    have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm_notMem : m + 1 ∉ Finset.Icc 1 m := by simp
    let a' : ℕ → ℝ := fun i ↦ max (a i - a (m + 1)) 0
    have ha'_anti : Antitone a' := fun i j hij ↦
      max_le_max_right 0 (sub_le_sub_right (ha_anti hij) _)
    have ha'_nn : ∀ i : ℕ, 0 ≤ a' i := fun _ ↦ le_max_right _ _
    have ha'_eq : ∀ i ∈ Finset.Icc 1 m, a' i = a i - a (m + 1) := by
      intro i hi
      have hle : i ≤ m + 1 := by simp only [Finset.mem_Icc] at hi; omega
      exact max_eq_left (sub_nonneg.mpr (ha_anti hle))
    have hih := ihm ha'_anti ha'_nn
    have hsum_split : ∑ i ∈ Finset.Icc 1 (m + 1), c i * a i =
        ∑ i ∈ Finset.Icc 1 m, c i * a' i +
          (∑ i ∈ Finset.Icc 1 (m + 1), c i) * a (m + 1) := by
      rw [hIcc_succ, Finset.sum_insert hm_notMem, Finset.sum_insert hm_notMem, add_mul]
      have hcongr : ∑ i ∈ Finset.Icc 1 m, c i * a' i =
          ∑ i ∈ Finset.Icc 1 m, c i * (a i - a (m + 1)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ha'_eq i hi]
      rw [hcongr]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hsum_a' : ∑ i ∈ Finset.Icc 1 m, a' i =
        (∑ i ∈ Finset.Icc 1 m, a i) - (m : ℝ) * a (m + 1) := by
      have hcongr : ∑ i ∈ Finset.Icc 1 m, a' i =
          ∑ i ∈ Finset.Icc 1 m, (a i - a (m + 1)) :=
        Finset.sum_congr rfl fun i hi ↦ ha'_eq i hi
      rw [hcongr]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
        nsmul_eq_mul]
    have ha'1 : a' 1 = a 1 - a (m + 1) := max_eq_left (sub_nonneg.mpr (ha_anti (by omega)))
    have hsum_a_succ : ∑ i ∈ Finset.Icc 1 (m + 1), a i =
        a (m + 1) + ∑ i ∈ Finset.Icc 1 m, a i := by
      rw [hIcc_succ, Finset.sum_insert hm_notMem]
    have hcum_m1 : (∑ i ∈ Finset.Icc 1 (m + 1), c i) * a (m + 1) ≤
        (C * (((m + 1 : ℕ) : ℝ) + 1)) * a (m + 1) :=
      mul_le_mul_of_nonneg_right (hc_cum (m + 1) (by omega)) (ha_nn (m + 1))
    rw [hsum_split, hsum_a_succ]
    rw [ha'1, hsum_a'] at hih
    push_cast at hcum_m1
    linarith [show C * (a 1 - a (m + 1) +
      ((∑ i ∈ Finset.Icc 1 m, a i) - (m : ℝ) * a (m + 1))) +
      C * ((m : ℝ) + 1 + 1) * a (m + 1) =
      C * (a 1 + (a (m + 1) + ∑ i ∈ Finset.Icc 1 m, a i)) by ring]

lemma abel_floor_sum_le_simple {α : ℝ} (hα0 : 0 < α) (_hα1 : α < 1)
    {f : ℕ → ℝ} (hf_nn : ∀ m, 0 ≤ f m) (hf_anti : AntitoneOn f {m | 1 ≤ m})
    (k₁ r : ℕ)
    (hk₁ : ∀ i ∈ Finset.Icc k₁ r, 1 ≤ intPart (α * (i : ℝ)))
    (hr : ∀ i ∈ Finset.Icc k₁ r, intPart (α * (i : ℝ)) ≤ r) :
    α * ∑ i ∈ Finset.Icc k₁ r, f (intPart (α * (i : ℝ))) ≤ f 1 + ∑ s ∈ Finset.Icc 1 r, f s := by
  let g : ℕ → ℕ := fun i ↦ intPart (α * (i : ℝ))
  have hg_maps : ∀ i ∈ Finset.Icc k₁ r, g i ∈ Finset.Icc 1 r := fun i hi ↦
    Finset.mem_Icc.mpr ⟨hk₁ i hi, hr i hi⟩
  let f' : ℕ → ℝ := fun m ↦ f (max m 1)
  have hf'_nn : ∀ m, 0 ≤ f' m := fun m ↦ hf_nn (max m 1)
  have hf'_anti : Antitone f' := fun m n hmn ↦
    hf_anti (le_max_right m 1) (le_max_right n 1) (max_le_max_right 1 hmn)
  have hf'_eq : ∀ m : ℕ, 1 ≤ m → f' m = f m := fun m hm ↦ by
    dsimp only [f']; rw [max_eq_left hm]
  have hfib : ∑ i ∈ Finset.Icc k₁ r, f (g i) =
      ∑ s ∈ Finset.Icc 1 r,
        (((Finset.Icc k₁ r).filter fun i ↦ g i = s).card : ℝ) * f' s := by
    rw [← Finset.sum_fiberwise_of_maps_to hg_maps fun i ↦ f (g i)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hcongr : ∑ i ∈ (Finset.Icc k₁ r).filter (fun i ↦ g i = s), f (g i) =
        ∑ _i ∈ (Finset.Icc k₁ r).filter (fun i ↦ g i = s), f' s :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, hf'_eq s hs1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  let c : ℕ → ℝ := fun s ↦ (((Finset.Icc k₁ r).filter fun i ↦ g i = s).card : ℝ)
  have hc_cum : ∀ m : ℕ, 1 ≤ m → ∑ s ∈ Finset.Icc 1 m, c s ≤ (1 / α) * ((m : ℝ) + 1) := by
    intro m _hm
    have hcard_eq : ∑ s ∈ Finset.Icc 1 m,
        ((Finset.Icc k₁ r).filter fun i ↦ g i = s).card =
        ((Finset.Icc k₁ r).filter fun i ↦ g i ∈ Finset.Icc 1 m).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro ⟨s, hs, hi, rfl⟩; exact ⟨hi, hs⟩
        · rintro ⟨hi, hs⟩; exact ⟨g i, hs, hi, rfl⟩
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne <| by
          simp only [Finset.mem_filter] at hi₁ hi₂; exact hi₁.2.symm.trans hi₂.2
    have hsub : ((Finset.Icc k₁ r).filter fun i ↦ g i ∈ Finset.Icc 1 m) ⊆
        Finset.Icc 1 (Nat.floor (((m : ℝ) + 1) / α)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      refine ⟨?_, ?_⟩
      · by_contra h0
        have hi0 : i = 0 := by omega
        have hg0 : g i = 0 := by dsimp only [g]; rw [hi0, intPart_def]; simp
        omega
      · rw [Nat.le_floor_iff (by positivity), le_div_iff₀' hα0]
        have hfl : α * (i : ℝ) < (g i : ℝ) + 1 := Nat.lt_floor_add_one _
        have hgi : (g i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi.2.2
        linarith
    have hcard_le : ((Finset.Icc k₁ r).filter fun i ↦ g i ∈ Finset.Icc 1 m).card ≤
        Nat.floor (((m : ℝ) + 1) / α) :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hcast : ∑ s ∈ Finset.Icc 1 m, c s =
        (((Finset.Icc k₁ r).filter fun i ↦ g i ∈ Finset.Icc 1 m).card : ℝ) := by
      dsimp only [c]; exact_mod_cast hcard_eq
    rw [hcast]
    calc
      (((Finset.Icc k₁ r).filter fun i ↦ g i ∈ Finset.Icc 1 m).card : ℝ)
          ≤ (Nat.floor (((m : ℝ) + 1) / α) : ℝ) := Nat.cast_le.mpr hcard_le
      _ ≤ ((m : ℝ) + 1) / α := Nat.floor_le (by positivity)
      _ = (1 / α) * ((m : ℝ) + 1) := by ring
  have habel := abel_sum_antitone_le (by positivity : (0 : ℝ) ≤ 1 / α) hc_cum r hf'_anti hf'_nn
  have hsum_f' : ∑ s ∈ Finset.Icc 1 r, f' s = ∑ s ∈ Finset.Icc 1 r, f s :=
    Finset.sum_congr rfl fun s hs ↦ hf'_eq s (Finset.mem_Icc.mp hs).1
  have h1 : ∑ i ∈ Finset.Icc k₁ r, f (g i) ≤ (1 / α) * (f 1 + ∑ s ∈ Finset.Icc 1 r, f s) := by
    rw [hfib]
    refine habel.trans_eq ?_
    rw [hf'_eq 1 le_rfl, hsum_f']
  calc
    α * ∑ i ∈ Finset.Icc k₁ r, f (intPart (α * (i : ℝ)))
        ≤ α * ((1 / α) * (f 1 + ∑ s ∈ Finset.Icc 1 r, f s)) :=
          mul_le_mul_of_nonneg_left h1 hα0.le
    _ = f 1 + ∑ s ∈ Finset.Icc 1 r, f s := by field_simp [hα0.ne']

lemma antitone_Icc_sum_le_ratio {a : ℕ → ℝ} (ha_anti : AntitoneOn a {i | 1 ≤ i})
    {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (r : ℝ) * ∑ i ∈ Finset.Icc 1 m, a i ≤ (m : ℝ) * ∑ i ∈ Finset.Icc 1 r, a i := by
  have hsplit : Finset.Icc 1 m = Finset.Icc 1 r ∪ Finset.Ioc r m := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Ioc r m) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hsum_split : ∑ i ∈ Finset.Icc 1 m, a i =
      ∑ i ∈ Finset.Icc 1 r, a i + ∑ i ∈ Finset.Ioc r m, a i := by
    rw [hsplit, Finset.sum_union hdisj]
  have hhead : (r : ℝ) * a r ≤ ∑ i ∈ Finset.Icc 1 r, a i := by
    have hpt : ∀ i ∈ Finset.Icc 1 r, a r ≤ a i := fun i hi ↦ by
      have hi_mem := Finset.mem_Icc.mp hi
      exact ha_anti hi_mem.1 hr hi_mem.2
    have hle := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at hle
    exact hle
  have htail : ∑ i ∈ Finset.Ioc r m, a i ≤ ((m - r : ℕ) : ℝ) * a r := by
    have hpt : ∀ i ∈ Finset.Ioc r m, a i ≤ a r := fun i hi ↦ by
      have hi_mem := Finset.mem_Ioc.mp hi
      exact ha_anti hr (hr.trans hi_mem.1.le) hi_mem.1.le
    have hle := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hle
    exact hle
  have hmul1 : ((m - r : ℕ) : ℝ) * ((r : ℝ) * a r) ≤
      ((m - r : ℕ) : ℝ) * ∑ i ∈ Finset.Icc 1 r, a i :=
    mul_le_mul_of_nonneg_left hhead (Nat.cast_nonneg _)
  have hmul2 : (r : ℝ) * ∑ i ∈ Finset.Ioc r m, a i ≤ (r : ℝ) * (((m - r : ℕ) : ℝ) * a r) :=
    mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
  have hsub : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
  rw [hsub] at hmul1 hmul2
  rw [hsum_split]
  linarith

lemma tendsto_cesaro_zero {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_lim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (∑ i ∈ Finset.Icc 1 m, a i) / (m : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_order.mp ha_lim).2 (ε / 2) (by positivity))
  let K : ℕ := max K₀ 1
  let S_K : ℝ := ∑ i ∈ Finset.Icc 1 K, a i
  have hSK_nn : 0 ≤ S_K := Finset.sum_nonneg fun i _ ↦ ha_nn i
  let M : ℕ := max K (Nat.ceil (2 * S_K / ε) + 1)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hKm : K ≤ m := (le_max_left _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr ((le_max_right K₀ 1).trans hKm)
  have hsplit : Finset.Icc 1 m = Finset.Icc 1 K ∪ Finset.Ioc K m := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K m) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have htail : ∑ i ∈ Finset.Ioc K m, a i ≤ (m : ℝ) * (ε / 2) := by
    have hpt : ∀ i ∈ Finset.Ioc K m, a i ≤ ε / 2 := fun i hi ↦
      (hK₀ i ((le_max_left K₀ 1).trans (Finset.mem_Ioc.mp hi).1.le)).le
    have hle := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hle
    have hcard : ((m - K : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m K
    exact hle.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hSK_lt : S_K < (m : ℝ) * (ε / 2) := by
    have hceil : 2 * S_K / ε < (Nat.ceil (2 * S_K / ε) + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (2 * S_K / ε)]
    have hm_gt : 2 * S_K / ε < (m : ℝ) :=
      hceil.trans_le (by exact_mod_cast (le_max_right K _).trans hm)
    have h1 := (div_lt_iff₀ hε).mp hm_gt
    linarith
  have hnum_lt : ∑ i ∈ Finset.Icc 1 m, a i < (m : ℝ) * ε := by
    rw [hsplit, Finset.sum_union hdisj]
    change S_K + ∑ i ∈ Finset.Ioc K m, a i < (m : ℝ) * ε
    linarith
  have hdiv_nn : 0 ≤ (∑ i ∈ Finset.Icc 1 m, a i) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ ha_nn i) hm_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn, div_lt_iff₀ hm_pos]
  linarith

end GeneralAbelCesaroBounds

section SumIntegralBounds

lemma sum_Icc_le_of_hasDerivAt_ge {u : ℕ → ℝ} {f f' : ℝ → ℝ} {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc ((a - 1 : ℕ) : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hle : ∀ i ∈ Finset.Icc a b, ∀ ξ ∈ Set.Ioo ((i - 1 : ℕ) : ℝ) (i : ℝ), u i ≤ f' ξ) :
    ∑ i ∈ Finset.Icc a b, u i ≤ f (b : ℝ) - f ((a - 1 : ℕ) : ℝ) := by
  induction b with
  | zero => exfalso; omega
  | succ b ih =>
    by_cases h_eq : a = b + 1
    · rw [h_eq, Finset.Icc_self, Finset.sum_singleton]
      have hlt : ((b + 1 - 1 : ℕ) : ℝ) < ((b + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : b + 1 - 1 < b + 1)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun t ht ↦ (hderiv t (by rwa [h_eq])).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t (by rw [h_eq]; exact Set.Ioo_subset_Icc_self ht))
      have hsub1 : ((b + 1 : ℕ) : ℝ) - ((b + 1 - 1 : ℕ) : ℝ) = 1 := by
        have hb1 : b + 1 - 1 = b := by omega
        rw [hb1]; push_cast; ring
      have hmul : f ((b + 1 : ℕ) : ℝ) - f ((b + 1 - 1 : ℕ) : ℝ) = f' ξ := by
        have h1 : f ((b + 1 : ℕ) : ℝ) - f ((b + 1 - 1 : ℕ) : ℝ) =
            f' ξ * (((b + 1 : ℕ) : ℝ) - ((b + 1 - 1 : ℕ) : ℝ)) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rwa [hsub1, mul_one] at h1
      have h2 := hle (b + 1) (Finset.right_mem_Icc.mpr hab) ξ hξ
      linarith
    · have hab' : a ≤ b := by omega
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := ih hab'
        (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.le_succ b)⟩)
        (fun i hi ξ hξ ↦ hle i (Finset.Icc_subset_Icc_right (Nat.le_succ b) hi) ξ hξ)
      have hmem : b + 1 ∈ Finset.Icc a (b + 1) := Finset.right_mem_Icc.mpr hab
      have hlt : ((b + 1 - 1 : ℕ) : ℝ) < ((b + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : b + 1 - 1 < b + 1)
      have ha_le : ((a - 1 : ℕ) : ℝ) ≤ ((b + 1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a - 1 ≤ b + 1 - 1)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun t ht ↦ (hderiv t ⟨ha_le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t ⟨ha_le.trans ht.1.le, ht.2.le⟩)
      have hb_eq : b + 1 - 1 = b := by omega
      have hsub1 : ((b + 1 : ℕ) : ℝ) - (b : ℝ) = 1 := by push_cast; ring
      have hmul : f ((b + 1 : ℕ) : ℝ) - f (b : ℝ) = f' ξ := by
        have hstep : f ((b + 1 : ℕ) : ℝ) - f ((b + 1 - 1 : ℕ) : ℝ) =
            f' ξ * (((b + 1 : ℕ) : ℝ) - ((b + 1 - 1 : ℕ) : ℝ)) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [hb_eq, hsub1, mul_one] at hstep
        exact hstep
      have h2 := hle (b + 1) hmem ξ hξ
      calc
        u (b + 1) + ∑ x ∈ Finset.Icc a b, u x
            ≤ (f ((b + 1 : ℕ) : ℝ) - f (b : ℝ)) + (f (b : ℝ) - f ((a - 1 : ℕ) : ℝ)) :=
              add_le_add (by linarith) h1
        _ = f ((b + 1 : ℕ) : ℝ) - f ((a - 1 : ℕ) : ℝ) := by ring

lemma sum_Icc_le_of_hasDerivAt_succ_ge {u : ℕ → ℝ} {f f' : ℝ → ℝ} {a b : ℕ}
    (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc (a : ℝ) ((b + 1 : ℕ) : ℝ), HasDerivAt f (f' t) t)
    (hle : ∀ i ∈ Finset.Icc a b, ∀ ξ ∈ Set.Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ), u i ≤ f' ξ) :
    ∑ i ∈ Finset.Icc a b, u i ≤ f ((b + 1 : ℕ) : ℝ) - f (a : ℝ) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0, Finset.Icc_self, Finset.sum_singleton]
    have hlt : ((0 : ℕ) : ℝ) < ((0 + 1 : ℕ) : ℝ) := by norm_num
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht ↦ (hderiv t (by rwa [ha0])).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (by rw [ha0]; exact Set.Ioo_subset_Icc_self ht))
    have hsub1 : ((0 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 1 := by norm_num
    have hmul : f ((0 + 1 : ℕ) : ℝ) - f ((0 : ℕ) : ℝ) = f' ξ := by
      have h1 : f ((0 + 1 : ℕ) : ℝ) - f ((0 : ℕ) : ℝ) =
          f' ξ * (((0 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rwa [hsub1, mul_one] at h1
    have h2 := hle 0 (by rw [ha0]; exact Finset.left_mem_Icc.mpr le_rfl) ξ hξ
    linarith
  | succ b ih =>
    by_cases h_eq : a = b + 1
    · rw [h_eq, Finset.Icc_self, Finset.sum_singleton]
      have hlt : ((b + 1 : ℕ) : ℝ) < ((b + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : b + 1 < b + 1 + 1)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun t ht ↦ (hderiv t (by rwa [h_eq])).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t (by rw [h_eq]; exact Set.Ioo_subset_Icc_self ht))
      have hsub1 : ((b + 1 + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      have hmul : f ((b + 1 + 1 : ℕ) : ℝ) - f ((b + 1 : ℕ) : ℝ) = f' ξ := by
        have h1 : f ((b + 1 + 1 : ℕ) : ℝ) - f ((b + 1 : ℕ) : ℝ) =
            f' ξ * (((b + 1 + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ)) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rwa [hsub1, mul_one] at h1
      have h2 := hle (b + 1) (Finset.right_mem_Icc.mpr hab) ξ hξ
      linarith
    · have hab' : a ≤ b := by omega
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := ih hab'
        (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.le_succ (b + 1))⟩)
        (fun i hi ξ hξ ↦ hle i (Finset.Icc_subset_Icc_right (Nat.le_succ b) hi) ξ hξ)
      have hmem : b + 1 ∈ Finset.Icc a (b + 1) := Finset.right_mem_Icc.mpr hab
      have hlt : ((b + 1 : ℕ) : ℝ) < ((b + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : b + 1 < b + 1 + 1)
      have ha_le : (a : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast hab
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun t ht ↦ (hderiv t ⟨ha_le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t ⟨ha_le.trans ht.1.le, ht.2.le⟩)
      have hsub1 : ((b + 1 + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      have hmul : f ((b + 1 + 1 : ℕ) : ℝ) - f ((b + 1 : ℕ) : ℝ) = f' ξ := by
        have hstep : f ((b + 1 + 1 : ℕ) : ℝ) - f ((b + 1 : ℕ) : ℝ) =
            f' ξ * (((b + 1 + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ)) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rwa [hsub1, mul_one] at hstep
      have h2 := hle (b + 1) hmem ξ hξ
      calc
        u (b + 1) + ∑ x ∈ Finset.Icc a b, u x
            ≤ (f ((b + 1 + 1 : ℕ) : ℝ) - f ((b + 1 : ℕ) : ℝ)) +
                (f ((b + 1 : ℕ) : ℝ) - f (a : ℝ)) :=
              add_le_add (by linarith) h1
        _ = f ((b + 1 + 1 : ℕ) : ℝ) - f (a : ℝ) := by ring

lemma sum_Icc_rpow_neg_le {β : ℝ} (_hβ0 : 0 ≤ β) (hβ1 : β < 1) (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, (i : ℝ) ^ (-β) ≤ (M : ℝ) ^ (1 - β) / (1 - β) + 1 := by
  have h1mβ : 0 < 1 - β := by linarith
  rcases lt_or_ge M 2 with hMlt2 | hM2
  · interval_cases M
    · simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]; positivity
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, one_div]
      have h1 : 1 ≤ (1 - β)⁻¹ := (one_le_inv₀ h1mβ).mpr (by linarith)
      linarith
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hsum2 := sum_Icc_le_of_hasDerivAt_ge (a := 2) (b := M) (by omega) (by omega)
      (f := fun t ↦ t ^ (1 - β) / (1 - β)) (f' := fun t ↦ t ^ (-β))
      (fun t ht ↦ by
        have ht_pos : 0 < t := (by norm_num : (0 : ℝ) < ((2 - 1 : ℕ) : ℝ)).trans_le ht.1
        refine ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := 1 - β)).div_const
          (1 - β)).congr_deriv ?_
        have hsub : 1 - β - 1 = -β := by ring
        rw [hsub]; field_simp [h1mβ.ne'])
      (fun i hi ξ hξ ↦ by
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hξ_pos : 0 < ξ := (Nat.cast_pos.mpr (by omega : 0 < i - 1)).trans hξ.1
        exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith))
    have hF1 : 0 ≤ (((2 - 1 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) := by positivity
    calc
      1 + ∑ x ∈ Finset.Icc 2 M, (x : ℝ) ^ (-β)
          ≤ 1 + ((M : ℝ) ^ (1 - β) / (1 - β) - (((2 - 1 : ℕ) : ℝ)) ^ (1 - β) / (1 - β)) :=
            add_le_add le_rfl hsum2
      _ ≤ (M : ℝ) ^ (1 - β) / (1 - β) + 1 := by linarith

lemma sum_Icc_inv_le_log (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹ ≤ Real.log (max (M : ℝ) 1) + 1 := by
  rcases lt_or_ge M 2 with hMlt2 | hM2
  · interval_cases M <;> simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, inv_one,
      max_eq_left (by exact_mod_cast (by omega : 1 ≤ M))]
    have hsum2 := sum_Icc_le_of_hasDerivAt_ge (u := fun i : ℕ ↦ (i : ℝ)⁻¹)
      (a := 2) (b := M) (by omega) (by omega)
      (f := Real.log) (f' := fun t ↦ t⁻¹)
      (fun t ht ↦ Real.hasDerivAt_log
        ((by norm_num : (0 : ℝ) < ((2 - 1 : ℕ) : ℝ)).trans_le ht.1).ne')
      (fun i hi ξ hξ ↦ by
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hξ_pos : 0 < ξ := (Nat.cast_pos.mpr (by omega : 0 < i - 1)).trans hξ.1
        exact inv_anti₀ hξ_pos hξ.2.le)
    have hF1 : Real.log ((2 - 1 : ℕ) : ℝ) = 0 := by simp
    calc
      1 + ∑ x ∈ Finset.Icc 2 M, (x : ℝ)⁻¹
          ≤ 1 + (Real.log (M : ℝ) - Real.log ((2 - 1 : ℕ) : ℝ)) := add_le_add le_rfl hsum2
      _ = Real.log (M : ℝ) + 1 := by rw [hF1]; ring

lemma sum_Icc_inv_le (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹ ≤ log2 (max (M : ℝ) 1) + 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nn : 0 ≤ Real.log (max (M : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
  have hlog_le : Real.log (max (M : ℝ) 1) ≤ log2 (max (M : ℝ) 1) := by
    rw [log2_def, Real.logb, le_div_iff₀ hlog2_pos]
    exact mul_le_of_le_one_right hlog_nn log_two_le_one
  exact (sum_Icc_inv_le_log M).trans (by linarith)

private lemma sum_Icc_inv_mul_log2_inv_le_sharp_one (M : ℕ) :
    ∑ i ∈ Finset.Icc 2 M, (i : ℝ)⁻¹ * (log2 (i : ℝ))⁻¹ ≤
      Real.log 2 * Real.log (max (log2 (max (M : ℝ) 2)) 1) + 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases lt_or_ge M 3 with hMlt3 | hM3
  · interval_cases M
    · simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 2), Finset.sum_empty]
      exact add_nonneg (mul_nonneg hlog2_pos.le (Real.log_nonneg (le_max_right _ 1))) zero_le_one
    · simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 1 < 2), Finset.sum_empty]
      exact add_nonneg (mul_nonneg hlog2_pos.le (Real.log_nonneg (le_max_right _ 1))) zero_le_one
    · simp only [Finset.Icc_self, Finset.sum_singleton]
      norm_num [log2_two_eq_one, log2_def]
  · have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h2 : log2 ((2 : ℕ) : ℝ) = 1 := by norm_num; exact log2_two_eq_one
    have hmaxM : max (M : ℝ) 2 = (M : ℝ) := max_eq_left (by exact_mod_cast (by omega : 2 ≤ M))
    have hlogM_ge1 : 1 ≤ log2 (M : ℝ) :=
      log2_ge_one_of_two_le (by exact_mod_cast (by omega : 2 ≤ M))
    rw [h2, hmaxM, max_eq_left hlogM_ge1]
    have hsum3 := sum_Icc_le_of_hasDerivAt_ge
      (u := fun i : ℕ ↦ (i : ℝ)⁻¹ * (log2 (i : ℝ))⁻¹) (a := 3) (b := M) (by omega) (by omega)
      (f := fun t ↦ Real.log 2 * Real.log (log2 t))
      (f' := fun t ↦ t⁻¹ * (log2 t)⁻¹)
      (fun t ht ↦ by
        have ht2 : 2 ≤ t := (by norm_num : (2 : ℝ) ≤ ((3 - 1 : ℕ) : ℝ)).trans ht.1
        have ht_pos : 0 < t := by linarith
        have hlt_pos : 0 < log2 t := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le ht2)
        have h1 := (Real.hasDerivAt_log ht_pos.ne').div_const (Real.log 2)
        have h2 := ((Real.hasDerivAt_log hlt_pos.ne').comp t h1).const_mul (Real.log 2)
        refine h2.congr_deriv ?_
        rw [log2_def, Real.logb]
        field_simp [hlog2_pos.ne', ht_pos.ne', (Real.log_pos (by linarith : 1 < t)).ne'])
      (fun i hi ξ hξ ↦ by
        have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
        have hξ2 : 2 ≤ ξ :=
          (by exact_mod_cast (by omega : 2 ≤ i - 1) : (2 : ℝ) ≤ ((i - 1 : ℕ) : ℝ)).trans hξ.1.le
        have hξ_pos : 0 < ξ := by linarith
        have hlogξ_pos : 0 < log2 ξ := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hξ2)
        rw [← mul_inv, ← mul_inv]
        exact inv_anti₀ (mul_pos hξ_pos hlogξ_pos)
          (mul_le_mul hξ.2.le (log2_mono hξ_pos hξ.2.le) hlogξ_pos.le (by positivity)))
    have hF2 : Real.log 2 * Real.log (log2 ((3 - 1 : ℕ) : ℝ)) = 0 := by
      have : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [this, log2_two_eq_one, Real.log_one, mul_zero]
    calc
      ((2 : ℕ) : ℝ)⁻¹ * 1⁻¹ + ∑ x ∈ Finset.Icc 3 M, (x : ℝ)⁻¹ * (log2 (x : ℝ))⁻¹
          ≤ 1 + (Real.log 2 * Real.log (log2 (M : ℝ)) -
              Real.log 2 * Real.log (log2 ((3 - 1 : ℕ) : ℝ))) :=
            add_le_add (by norm_num) hsum3
      _ = Real.log 2 * Real.log (log2 (M : ℝ)) + 1 := by rw [hF2]; ring

lemma sum_Icc_inv_mul_log2_inv_le (M : ℕ) :
    ∑ i ∈ Finset.Icc 2 M, (i : ℝ)⁻¹ * (log2 (i : ℝ))⁻¹ ≤
      log2 (max (log2 (max (M : ℝ) 2)) 1) + 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u : ℝ := max (log2 (max (M : ℝ) 2)) 1
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (le_max_right _ _)
  have hle : Real.log 2 * Real.log u ≤ log2 u := by
    rw [log2_def, Real.logb, le_div_iff₀ hlog2_pos]
    have hsq : Real.log 2 * Real.log 2 ≤ 1 := by nlinarith [log_two_le_one]
    calc
      (Real.log 2 * Real.log u) * Real.log 2
          = (Real.log 2 * Real.log 2) * Real.log u := by ring
      _ ≤ 1 * Real.log u := mul_le_mul_of_nonneg_right hsq hlog_nn
      _ = Real.log u := one_mul _
  exact (sum_Icc_inv_mul_log2_inv_le_sharp_one M).trans (by linarith)

lemma sum_Icc_inv_mul_log2_inv_le_sharp (M : ℕ) :
    ∑ i ∈ Finset.Icc 2 M, (i : ℝ)⁻¹ * (log2 (i : ℝ))⁻¹ ≤
      Real.log 2 * Real.log (max (log2 (max (M : ℝ) 2)) 1) + 2 :=
  (sum_Icc_inv_mul_log2_inv_le_sharp_one M).trans (by linarith)

lemma sum_Icc_inv_mul_log2_rpow_neg_le {β : ℝ} (hβ1 : β < 1) (M : ℕ) :
    ∑ i ∈ Finset.Icc 2 M, (i : ℝ)⁻¹ * (log2 (i : ℝ)) ^ (-β) ≤
      (log2 (max (M : ℝ) 2) + 1) ^ (1 - β) / (1 - β) + 2 := by
  have h1mβ : 0 < 1 - β := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := log_two_le_one
  have hlog_nn : 0 ≤ log2 (max (M : ℝ) 2) := log2_nonneg (by linarith [le_max_right (M : ℝ) 2])
  have hbase_nn : 0 ≤ (log2 (max (M : ℝ) 2) + 1) ^ (1 - β) / (1 - β) := by positivity
  have h2 : log2 ((2 : ℕ) : ℝ) = 1 := by norm_num; exact log2_two_eq_one
  rcases lt_or_ge M 3 with hMlt3 | hM3
  · interval_cases M
    · simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 2), Finset.sum_empty]; linarith
    · simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 1 < 2), Finset.sum_empty]; linarith
    · simp only [Finset.Icc_self, Finset.sum_singleton, h2, Real.one_rpow]; norm_num
      have hpos2 : 0 ≤ (log2 2 + 1) ^ (1 - β) / (1 - β) :=
        div_nonneg (Real.rpow_nonneg (add_nonneg (log2_nonneg (by norm_num)) zero_le_one) _)
          h1mβ.le
      linarith
  · have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), h2, Real.one_rpow]
    rcases le_or_gt 0 β with hβ0 | hβ_neg
    · have hsum3 := sum_Icc_le_of_hasDerivAt_ge (a := 3) (b := M) (by omega) (by omega)
        (f := fun t ↦ (log2 t) ^ (1 - β) / (1 - β))
        (f' := fun t ↦ (Real.log 2)⁻¹ * t⁻¹ * (log2 t) ^ (-β))
        (fun t ht ↦ by
          have ht2 : 2 ≤ t := (by norm_num : (2 : ℝ) ≤ ((3 - 1 : ℕ) : ℝ)).trans ht.1
          have ht_pos : 0 < t := by linarith
          have hlt_pos : 0 < log2 t := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le ht2)
          have h1 := ((Real.hasDerivAt_log ht_pos.ne').div_const (Real.log 2))
          have h2 :=
            ((Real.hasDerivAt_rpow_const (Or.inl hlt_pos.ne') (p := 1 - β)).comp t h1).div_const
              (1 - β)
          refine h2.congr_deriv ?_
          have hsub : 1 - β - 1 = -β := by ring
          rw [log2_def, Real.logb, hsub]; field_simp [h1mβ.ne'])
        (fun i hi ξ hξ ↦ by
          have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
          have hξ2 : 2 ≤ ξ :=
            (by exact_mod_cast (by omega : 2 ≤ i - 1) : (2 : ℝ) ≤ ((i - 1 : ℕ) : ℝ)).trans hξ.1.le
          have hξ_pos : 0 < ξ := by linarith
          have hlogξ_pos : 0 < log2 ξ := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le hξ2)
          have h1 : (i : ℝ)⁻¹ ≤ (Real.log 2)⁻¹ * ξ⁻¹ := by
            have := mul_le_mul ((one_le_inv₀ hlog2_pos).mpr hlog2_le1)
              (inv_anti₀ hξ_pos hξ.2.le) (by positivity) (by positivity)
            simpa using this
          have h2 : (log2 (i : ℝ)) ^ (-β) ≤ (log2 ξ) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos hlogξ_pos (log2_mono hξ_pos hξ.2.le) (by linarith)
          exact mul_le_mul h1 h2 (Real.rpow_nonneg (log2_nonneg (by
            have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
            linarith)) _) (by positivity))
      have hF2 : 0 ≤ (log2 ((3 - 1 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) :=
        div_nonneg (Real.rpow_nonneg (log2_nonneg (by norm_num)) _) h1mβ.le
      have hFM : (log2 (M : ℝ)) ^ (1 - β) / (1 - β) ≤
          (log2 (max (M : ℝ) 2) + 1) ^ (1 - β) / (1 - β) := by
        have hlogM_nn : 0 ≤ log2 (M : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
        have hlog_le : log2 (M : ℝ) ≤ log2 (max (M : ℝ) 2) :=
          log2_mono (by positivity) (le_max_left (M : ℝ) 2)
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hlogM_nn (by linarith) h1mβ.le)
          h1mβ.le
      norm_num at hsum3 ⊢; linarith
    · have hlog2_le_34 : Real.log 2 ≤ 3 / 4 := log_two_le_34
      have hsum3 := sum_Icc_le_of_hasDerivAt_succ_ge (a := 3) (b := M) (by omega)
        (f := fun t ↦ (log2 t) ^ (1 - β) / (1 - β))
        (f' := fun t ↦ (Real.log 2)⁻¹ * t⁻¹ * (log2 t) ^ (-β))
        (fun t ht ↦ by
          have ht2 : 2 ≤ t := (by norm_num : (2 : ℝ) ≤ (3 : ℕ)).trans ht.1
          have ht_pos : 0 < t := by linarith
          have hlt_pos : 0 < log2 t := lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le ht2)
          have h1 := ((Real.hasDerivAt_log ht_pos.ne').div_const (Real.log 2))
          have h2 :=
            ((Real.hasDerivAt_rpow_const (Or.inl hlt_pos.ne') (p := 1 - β)).comp t h1).div_const
              (1 - β)
          refine h2.congr_deriv ?_
          have hsub : 1 - β - 1 = -β := by ring
          rw [log2_def, Real.logb, hsub]; field_simp [h1mβ.ne'])
        (fun i hi ξ hξ ↦ by
          have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
          have hi_ge3 : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi3
          have hξ_pos : 0 < ξ := (by linarith : (0 : ℝ) < (i : ℝ)).trans hξ.1
          have hlogi_pos : 0 < log2 (i : ℝ) :=
            lt_of_lt_of_le zero_lt_one (log2_ge_one_of_two_le (by linarith))
          have h1 : (4 / 3 : ℝ) ≤ (Real.log 2)⁻¹ := by
            rw [le_inv_comm₀ (by norm_num) hlog2_pos]; norm_num; exact hlog2_le_34
          have h2' : ((i + 1 : ℕ) : ℝ)⁻¹ ≤ ξ⁻¹ := inv_anti₀ hξ_pos hξ.2.le
          have h3' : (i : ℝ)⁻¹ ≤ (4 / 3 : ℝ) * ((i + 1 : ℕ) : ℝ)⁻¹ := by
            push_cast
            have hpos_i1 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            have hfrac : (1 : ℝ) ≤ ((4 / 3 : ℝ) * (i : ℝ)) / ((i : ℝ) + 1) := by
              rw [le_div_iff₀ hpos_i1]; linarith
            calc
              (1 : ℝ) ≤ ((4 / 3 : ℝ) * (i : ℝ)) / ((i : ℝ) + 1) := hfrac
              _ = (4 / 3 * ((i : ℝ) + 1)⁻¹) * (i : ℝ) := by ring
          have hinv_ge : (i : ℝ)⁻¹ ≤ (Real.log 2)⁻¹ * ξ⁻¹ :=
            h3'.trans (mul_le_mul h1 h2' (by positivity) (by positivity))
          have hlog_rpow : (log2 (i : ℝ)) ^ (-β) ≤ (log2 ξ) ^ (-β) :=
            Real.rpow_le_rpow hlogi_pos.le (log2_mono (by positivity) hξ.1.le) (by linarith)
          exact mul_le_mul hinv_ge hlog_rpow (Real.rpow_nonneg hlogi_pos.le _) (by positivity))
      have hF3_nn : 0 ≤ (log2 ((3 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) :=
        div_nonneg (Real.rpow_nonneg (log2_nonneg (by norm_num)) _) h1mβ.le
      have hFM1_le : (log2 ((M + 1 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) ≤
          (log2 (max (M : ℝ) 2) + 1) ^ (1 - β) / (1 - β) := by
        have hmaxM : max (M : ℝ) 2 = (M : ℝ) := max_eq_left (by exact_mod_cast (by omega : 2 ≤ M))
        rw [hmaxM]
        have hM1_2M : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
          push_cast; linarith [show (3 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM3]
        have hlog_2M : log2 (2 * (M : ℝ)) = 1 + log2 (M : ℝ) := by
          rw [log2_mul_pos two_pos (by positivity), log2_two_eq_one]
        have hlog_M1 : log2 ((M + 1 : ℕ) : ℝ) ≤ log2 (M : ℝ) + 1 := by
          have h1 := log2_mono (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ)) hM1_2M
          rw [hlog_2M] at h1; linarith
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (log2_nonneg (by exact_mod_cast (by omega : 1 ≤ M + 1)))
            hlog_M1 h1mβ.le) h1mβ.le
      norm_num at hsum3 ⊢; push_cast at hFM1_le; linarith

lemma sum_Icc_inv_mul_log_rpow_neg_le {β : ℝ} (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      ∑ i ∈ Finset.Icc 3 M, (i : ℝ)⁻¹ * (Real.log (i : ℝ)) ^ (-β) ≤
        C + (Real.log (max (M : ℝ) 3)) ^ (1 - β) / (1 - β) := by
  have h1mβ : 0 < 1 - β := by linarith
  have hderiv_F : ∀ t : ℝ, 2 ≤ t →
      HasDerivAt (fun x ↦ (Real.log x) ^ (1 - β) / (1 - β))
        (t⁻¹ * (Real.log t) ^ (-β)) t := by
    intro t ht2
    have ht_pos : 0 < t := by linarith
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 := ((Real.hasDerivAt_rpow_const (Or.inl hlogt_pos.ne') (p := 1 - β)).comp t
      (Real.hasDerivAt_log ht_pos.ne')).div_const (1 - β)
    refine h1.congr_deriv ?_
    have hsub : 1 - β - 1 = -β := by ring
    rw [hsub]; field_simp [h1mβ.ne']
  rcases le_or_gt 0 β with hβ0 | hβ_neg
  · refine ⟨0, le_rfl, fun M ↦ ?_⟩
    rw [zero_add]
    have hrhs_nn : 0 ≤ (Real.log (max (M : ℝ) 3)) ^ (1 - β) / (1 - β) :=
      div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith [le_max_right (M : ℝ) 3])) _)
        h1mβ.le
    rcases lt_or_ge M 3 with hM3 | hM3
    · rw [Finset.Icc_eq_empty_of_lt hM3, Finset.sum_empty]; exact hrhs_nn
    · have hsum3 := sum_Icc_le_of_hasDerivAt_ge
        (u := fun i : ℕ ↦ (i : ℝ)⁻¹ * (Real.log (i : ℝ)) ^ (-β))
        (a := 3) (b := M) (by omega) hM3
        (fun t ht ↦ hderiv_F t ((by norm_num : (2 : ℝ) ≤ ((3 - 1 : ℕ) : ℝ)).trans ht.1))
        (fun i hi ξ hξ ↦ by
          have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
          have hξ2 : 2 ≤ ξ :=
            (by exact_mod_cast (by omega : 2 ≤ i - 1) : (2 : ℝ) ≤ ((i - 1 : ℕ) : ℝ)).trans
              hξ.1.le
          have hξ_pos : 0 < ξ := by linarith
          have hlogξ_pos : 0 < Real.log ξ := Real.log_pos (by linarith)
          exact mul_le_mul (inv_anti₀ hξ_pos hξ.2.le)
            (Real.rpow_le_rpow_of_nonpos hlogξ_pos (Real.log_le_log hξ_pos hξ.2.le)
              (by linarith))
            (Real.rpow_nonneg (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
              exact this)) _)
            (by positivity))
      have hF2_nn : 0 ≤ (Real.log ((3 - 1 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) :=
        div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _) h1mβ.le
      rw [max_eq_left (by exact_mod_cast hM3 : (3 : ℝ) ≤ (M : ℝ))]
      linarith
  · let T₀ : ℝ := max 3 (Real.exp (-β))
    let g : ℝ → ℝ := fun t ↦ t⁻¹ * (Real.log t) ^ (-β)
    have hg_deriv : ∀ t ∈ Set.Ioi T₀,
        HasDerivAt g (-((t ^ 2)⁻¹ * (Real.log t) ^ (-β - 1) * (Real.log t + β))) t := by
      intro t ht
      have ht3 : (3 : ℝ) < t := (le_max_left (3 : ℝ) _).trans_lt ht
      have ht_pos : 0 < t := by linarith
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hmul := (hasDerivAt_inv ht_pos.ne').mul
        ((Real.hasDerivAt_rpow_const (Or.inl hlogt_pos.ne') (p := -β)).comp t
          (Real.hasDerivAt_log ht_pos.ne'))
      refine hmul.congr_deriv ?_
      have hpow_split : (Real.log t) ^ (-β) = (Real.log t) ^ (-β - 1) * Real.log t := by
        calc (Real.log t) ^ (-β)
            = (Real.log t) ^ ((-β - 1) + 1) := by ring_nf
          _ = (Real.log t) ^ (-β - 1) * (Real.log t) ^ (1 : ℝ) := Real.rpow_add hlogt_pos _ _
          _ = (Real.log t) ^ (-β - 1) * Real.log t := by rw [Real.rpow_one]
      dsimp only [Function.comp_apply]
      rw [hpow_split]; ring
    have hg_anti : AntitoneOn g (Set.Ici T₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici T₀) ?_ ?_ ?_
      · intro t ht
        have ht3 : (3 : ℝ) ≤ t := (le_max_left (3 : ℝ) _).trans ht
        have ht_ne : t ≠ 0 := by linarith
        have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
        exact ((continuousAt_inv₀ ht_ne).mul
          ((Real.continuousAt_rpow_const _ _ (Or.inl hlogt_ne)).comp
            (Real.continuousAt_log ht_ne))).continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hg_deriv t ht).deriv]
        have ht3 : (3 : ℝ) < t := (le_max_left (3 : ℝ) _).trans_lt ht
        have hexp_lt : Real.exp (-β) < t := (le_max_right _ _).trans_lt ht
        have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
        have hlogt_ge : -β ≤ Real.log t := by
          have h1 := Real.log_le_log (Real.exp_pos (-β)) hexp_lt.le
          rwa [Real.log_exp] at h1
        have hnonneg : 0 ≤ (t ^ 2)⁻¹ * (Real.log t) ^ (-β - 1) * (Real.log t + β) :=
          mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hlogt_pos.le _))
            (by linarith)
        linarith
    let U₀ : ℕ := max 3 (Nat.ceil (Real.exp (-β)) + 1)
    have h3_U₀ : 3 ≤ U₀ := le_max_left _ _
    have hT₀_le_U₀ : T₀ ≤ (U₀ : ℝ) := by
      refine max_le (by exact_mod_cast h3_U₀) ?_
      have hceil : Real.exp (-β) ≤ (Nat.ceil (Real.exp (-β)) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil (Real.exp (-β)) + 1 ≤ U₀ := le_max_right _ _
      exact hceil.trans (by exact_mod_cast (Nat.le_succ _).trans hnat)
    let C : ℝ := ∑ i ∈ Finset.Icc 3 U₀, g (i : ℝ)
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i hi ↦ by
      have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg (by
        exact_mod_cast (by omega : 1 ≤ i))) _)
    refine ⟨C, hC_nn, fun M ↦ ?_⟩
    have hrhs_nn : 0 ≤ (Real.log (max (M : ℝ) 3)) ^ (1 - β) / (1 - β) :=
      div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith [le_max_right (M : ℝ) 3])) _)
        h1mβ.le
    rcases le_or_gt M U₀ with hMU₀ | hU₀M
    · have hsub_sum : ∑ i ∈ Finset.Icc 3 M, g (i : ℝ) ≤ C :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMU₀) fun i hi _ ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg (by
            exact_mod_cast (by have := (Finset.mem_Icc.mp hi).1; omega : 1 ≤ i))) _)
      change ∑ i ∈ Finset.Icc 3 M, g (i : ℝ) ≤ C + (Real.log (max (M : ℝ) 3)) ^ (1 - β) / (1 - β)
      linarith
    · have hsplit : Finset.Icc 3 M = Finset.Icc 3 U₀ ∪ Finset.Icc (U₀ + 1) M := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 3 U₀) (Finset.Icc (U₀ + 1) M) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
      have hsum_tail := sum_Icc_le_of_hasDerivAt_ge (u := fun i : ℕ ↦ g (i : ℝ))
        (a := U₀ + 1) (b := M) (by omega) hU₀M
        (fun t ht ↦ hderiv_F t (by
          have : (3 : ℝ) ≤ ((U₀ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast h3_U₀
          linarith [ht.1]))
        (fun i hi ξ hξ ↦ by
          have hi_ge : U₀ + 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hU₀_le_im1 : (U₀ : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : U₀ ≤ i - 1)
          have hξ_mem : ξ ∈ Set.Ici T₀ := hT₀_le_U₀.trans (hU₀_le_im1.trans hξ.1.le)
          have hi_mem : (i : ℝ) ∈ Set.Ici T₀ := hξ_mem.trans hξ.2.le
          exact hg_anti hξ_mem hi_mem hξ.2.le)
      have hFU₀_nn : 0 ≤ (Real.log ((U₀ + 1 - 1 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) := by
        have h1 : (1 : ℝ) ≤ ((U₀ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ U₀ + 1 - 1)
        exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg h1) _) h1mβ.le
      have h3M : 3 ≤ M := h3_U₀.trans hU₀M.le
      rw [max_eq_left (by exact_mod_cast h3M : (3 : ℝ) ≤ (M : ℝ))]
      change ∑ i ∈ Finset.Icc 3 M, g (i : ℝ) ≤ C + (Real.log (M : ℝ)) ^ (1 - β) / (1 - β)
      rw [hsplit, Finset.sum_union hdisj]
      change C + ∑ i ∈ Finset.Icc (U₀ + 1) M, g (i : ℝ) ≤
        C + (Real.log (M : ℝ)) ^ (1 - β) / (1 - β)
      linarith

lemma sum_Icc_inv_mul_log2_rpow_neg_le_sharp {β : ℝ} (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      ∑ i ∈ Finset.Icc 3 M, (i : ℝ)⁻¹ * (log2 (i : ℝ)) ^ (-β) ≤
        C + Real.log 2 * (log2 (max (M : ℝ) 3)) ^ (1 - β) / (1 - β) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := sum_Icc_inv_mul_log_rpow_neg_le hβ1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow_pos : 0 < (Real.log 2) ^ β := Real.rpow_pos_of_pos hlog2_pos β
  refine ⟨(Real.log 2) ^ β * C₀, mul_nonneg hrpow_pos.le hC₀_nn, fun M ↦ ?_⟩
  have hsum_eq : ∑ i ∈ Finset.Icc 3 M, (i : ℝ)⁻¹ * (log2 (i : ℝ)) ^ (-β) =
      (Real.log 2) ^ β * ∑ i ∈ Finset.Icc 3 M, (i : ℝ)⁻¹ * (Real.log (i : ℝ)) ^ (-β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
    have hlogi_pos : 0 < Real.log (i : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < i))
    have hrpow_log2 : (log2 (i : ℝ)) ^ (-β) = (Real.log 2) ^ β * (Real.log (i : ℝ)) ^ (-β) := by
      rw [log2_def, Real.logb, Real.div_rpow hlogi_pos.le hlog2_pos.le,
        Real.rpow_neg hlog2_pos.le, div_inv_eq_mul, mul_comm]
    rw [hrpow_log2]; ring
  let u : ℝ := max (M : ℝ) 3
  have hu3 : 3 ≤ u := le_max_right _ _
  have hlog_u_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hlog2_u_pos : 0 < log2 u := by
    rw [log2_def, Real.logb]; exact div_pos hlog_u_pos hlog2_pos
  have hrhs_eq : (Real.log 2) ^ β * ((Real.log u) ^ (1 - β) / (1 - β)) =
      Real.log 2 * (log2 u) ^ (1 - β) / (1 - β) := by
    have h1 : Real.log u = Real.log 2 * log2 u := by
      rw [log2_def, Real.logb]; field_simp [hlog2_pos.ne']
    rw [h1, Real.mul_rpow hlog2_pos.le hlog2_u_pos.le]
    have hcomb : (Real.log 2) ^ β * (Real.log 2) ^ (1 - β) = Real.log 2 := by
      rw [← Real.rpow_add hlog2_pos, add_sub_cancel, Real.rpow_one]
    calc
      (Real.log 2) ^ β * (((Real.log 2) ^ (1 - β) * (log2 u) ^ (1 - β)) / (1 - β))
          = ((Real.log 2) ^ β * (Real.log 2) ^ (1 - β)) * (log2 u) ^ (1 - β) / (1 - β) := by ring
      _ = Real.log 2 * (log2 u) ^ (1 - β) / (1 - β) := by rw [hcomb]
  calc
    ∑ i ∈ Finset.Icc 3 M, (i : ℝ)⁻¹ * (log2 (i : ℝ)) ^ (-β)
        = (Real.log 2) ^ β * ∑ i ∈ Finset.Icc 3 M, (i : ℝ)⁻¹ * (Real.log (i : ℝ)) ^ (-β) :=
          hsum_eq
    _ ≤ (Real.log 2) ^ β * (C₀ + (Real.log u) ^ (1 - β) / (1 - β)) :=
          mul_le_mul_of_nonneg_left (hC₀ M) hrpow_pos.le
    _ = (Real.log 2) ^ β * C₀ + Real.log 2 * (log2 u) ^ (1 - β) / (1 - β) := by
          rw [mul_add, hrhs_eq]

end SumIntegralBounds

end Papers.arxiv_2609_04638
