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

public import Papers.arxiv_2609_04638.MomentBounds
public import PaperLib.Analysis.Asymptotics.RegularVariation
import Mathlib.MeasureTheory.Function.Floor

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Dyadic Iteration of $L^p$ Partial-Sum Moments (`arXiv:2609.04638`, Lemma 3.3 & Remark 3.4)

This module proves Lemma 3.3 and Remark 3.4 of Muneya Matsui,
*"Can we further improve the central limit theorem for stationary $\rho$-mixing sequences $?$"*,
`arXiv:2609.04638` (`v1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section DyadicFourthMoment

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le hs_le hs_nn (ha_nn.trans ha_le)

/-- Any slowly varying non-increasing weight $q_1 : \mathbb{N} \to (0, \infty)$ satisfies
$2^{i/p} q_1(2^i) \to \infty$ as $i \to \infty$. -/
lemma slowlyVarying_rpow_dyadic_tendsto_atTop {p : ℝ} (hp : 0 < p) {q₁ : ℕ → ℝ}
    (hq₁_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₁ ⌊x⌋₊)) :
    Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) atTop atTop := by
  have hmeas : Measurable (fun x : ℝ ↦ q₁ ⌊x⌋₊) :=
    measurable_from_nat.comp Nat.measurable_floor
  have hdom := hq₁_sv.tendsto_rpow_mul_atTop hmeas (by positivity : 0 < 1 / p)
  have h2i_top : Tendsto (fun i : ℕ ↦ ((2 ^ i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine (hdom.comp h2i_top).congr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.floor_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 2; ring

private lemma lpNorm_partialSum_rpow_eq_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {p : ℝ} (hp : 0 < p) (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (n : ℕ) :
    (∫ ω, |partialSum X n ω| ^ p ∂μ) ^ (1 / p) =
      (eLpNorm (partialSum X n) (ENNReal.ofReal p) μ).toReal := by
  have hmem : MemLp (partialSum X n) (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_memLp hX hXp 0 n
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le]
  congr 1
  have hmeas : Measurable (fun ω ↦ |partialSum X n ω| ^ p) :=
    (measurable_shiftedPartialSum hX.measurable 0 n).norm.pow_const p
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hmeas.aestronglyMeasurable]
  refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma lpNorm_partialSum_rpow_add_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {p : ℝ} (hp1 : 1 ≤ p) (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (m n : ℕ) :
    (∫ ω, |partialSum X (m + n) ω| ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, |partialSum X m ω| ^ p ∂μ) ^ (1 / p) +
        (∫ ω, |partialSum X n ω| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [lpNorm_partialSum_rpow_eq_eLpNorm hX hp_pos hXp (m + n),
    lpNorm_partialSum_rpow_eq_eLpNorm hX hp_pos hXp m,
    lpNorm_partialSum_rpow_eq_eLpNorm hX hp_pos hXp n]
  exact lpNorm_partialSum_add_le hX hp1 hXp m n

private lemma lpNorm_partialSum_le_sum_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {p : ℝ} (hp1 : 1 ≤ p) (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) (r : ℕ) :
    ∀ n : ℕ, n < 2 ^ (r + 1) →
      (∫ ω, |partialSum X n ω| ^ p ∂μ) ^ (1 / p) ≤
        ∑ j ∈ Finset.range (r + 1), (∫ ω, |partialSum X (2 ^ j) ω| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hnn : ∀ m : ℕ, 0 ≤ (∫ ω, |partialSum X m ω| ^ p ∂μ) ^ (1 / p) := fun m ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  induction r with
  | zero =>
    intro n hn
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · have h0 : (∫ ω, |partialSum X 0 ω| ^ p ∂μ) ^ (1 / p) = 0 := by
        rw [partialSum_zero]
        simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne', integral_zero,
          one_div, Real.zero_rpow (inv_ne_zero hp_pos.ne')]
      rw [h0, Finset.sum_range_one, pow_zero]
      exact hnn 1
    · simp
  | succ r ihr =>
    intro n hn
    by_cases hlt : n < 2 ^ (r + 1)
    · rw [Finset.sum_range_succ]
      exact (ihr n hlt).trans (le_add_of_nonneg_right (hnn (2 ^ (r + 1))))
    · have hsub_lt : n - 2 ^ (r + 1) < 2 ^ (r + 1) := by rw [pow_succ'] at hn; omega
      have hdecomp : 2 ^ (r + 1) + (n - 2 ^ (r + 1)) = n := by omega
      have hadd := lpNorm_partialSum_rpow_add_le hX hp1 hXp (2 ^ (r + 1)) (n - 2 ^ (r + 1))
      rw [hdecomp] at hadd; rw [Finset.sum_range_succ]
      linarith [ihr (n - 2 ^ (r + 1)) hsub_lt]

private lemma sigma_one_le_lpNorm_one {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {p : ℝ} (hp2 : 2 < p)
    (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) :
    sigma X μ 1 ≤ (∫ ω, |partialSum X 1 ω| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hS1_mem2 : MemLp (partialSum X 1) 2 μ :=
    memLp_shiftedPartialSum hX.measurable hX.stationary hX.memLp_two 0 1
  have hS1_memp : MemLp (partialSum X 1) (ENNReal.ofReal p) μ :=
    memLp_shiftedPartialSum_of_memLp hX hXp 0 1
  have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2.le
  have hnorm_le := eLpNorm_le_eLpNorm_of_exponent_le (f := partialSum X 1) (μ := μ) h2_le_p
  have hLHS : (eLpNorm (partialSum X 1) 2 μ).toReal = sigma X μ 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hS1_mem2.aestronglyMeasurable,
      ← ENNReal.toReal_rpow]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, ← Real.sqrt_eq_rpow]
    have hsq : (∫⁻ ω, ‖partialSum X 1 ω‖ₑ ^ (2 : ℝ) ∂μ).toReal = sigma X μ 1 ^ 2 := by
      have hmean0 : ∫ ω, partialSum X 1 ω ∂μ = 0 := by
        simpa [partialSum_apply] using
          integral_shiftedPartialSum_eq_zero hX.measurable hX.stationary hX.memLp_two
            hX.mean_zero 0 1
      rw [sq_sigma, variance_eq_sub hS1_mem2, hmean0, zero_pow (by norm_num), sub_zero]
      simp only [Pi.pow_apply]
      have hmeas2 : Measurable (fun ω ↦ partialSum X 1 ω ^ 2) :=
        (measurable_shiftedPartialSum hX.measurable 0 1).pow_const 2
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hmeas2.aestronglyMeasurable]
      refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    rw [hsq, Real.sqrt_sq (sigma_nonneg X μ 1)]
  rw [← hLHS, lpNorm_partialSum_rpow_eq_eLpNorm hX hp_pos hXp 1]
  exact ENNReal.toReal_mono hS1_memp.eLpNorm_ne_top hnorm_le

private lemma lem_inq_4th_moment_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {p : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4)
    (hXp : MemLp (X 0) (ENNReal.ofReal p) μ)
    {q₁ : ℕ → ℝ} (hq₁_pos : ∀ n : ℕ, 1 ≤ n → 0 < q₁ n)
    (hq₁_growth : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) atTop atTop)
    (hq₁_sum : Summable (fun i : ℕ ↦ q₁ (2 ^ (i + 1)))) :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ r : ℕ, 1 ≤ r →
      (∫ ω, |partialSum X (2 ^ r) ω| ^ p ∂μ) ^ (1 / p) ≤
        C_dyad * ((2 : ℝ) ^ ((r : ℝ) / p) *
          (∏ i ∈ Finset.Icc 1 r,
            (1 + p * (2 : ℝ) ^ (p - 2) *
              rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)) *
          (∫ ω, |partialSum X 1 ω| ^ p ∂μ) ^ (1 / p) + sigma X μ (2 ^ r)) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let a : ℕ → ℝ := fun m ↦ (∫ ω, |partialSum X m ω| ^ p ∂μ) ^ (1 / p)
  have ha_nn : ∀ m : ℕ, 0 ≤ a m := fun m ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have ha_lin : ∀ m : ℕ, a m ≤ (m : ℝ) * a 1 := by
    intro m
    induction m with
    | zero =>
      have h0 : a 0 = 0 := by
        dsimp only [a]
        rw [partialSum_zero]
        simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne', integral_zero,
          one_div, Real.zero_rpow (inv_ne_zero hp_pos.ne')]
      rw [h0]; simp
    | succ m ihm =>
      have h1 := lpNorm_partialSum_rpow_add_le hX hp1 hXp m 1
      change a (m + 1) ≤ a m + a 1 at h1
      push_cast; linarith
  have hsig1_le_a1 : sigma X μ 1 ≤ a 1 := sigma_one_le_lpNorm_one hX hp2 hXp
  let w : ℕ → ℝ := fun i ↦
    (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
  have hw_ge1 : ∀ i : ℕ, 1 ≤ w i := fun i ↦ by
    dsimp only [w]
    refine Real.one_le_rpow ?_ (by positivity)
    exact le_add_of_nonneg_right (by have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity)
  let P_w : ℕ → ℕ → ℝ := fun k r ↦ ∏ i ∈ Finset.Ico k r, w i
  have hPw_ge1 : ∀ k r : ℕ, 1 ≤ P_w k r := fun k r ↦
    finset_one_le_prod (Finset.Ico k r) fun i _ ↦ hw_ge1 i
  have hPw_mono : ∀ k₁ k₂ r₁ r₂ : ℕ, k₂ ≤ k₁ → r₁ ≤ r₂ → P_w k₁ r₁ ≤ P_w k₂ r₂ := by
    intro k₁ k₂ r₁ r₂ hk hr
    by_cases hkr : k₁ ≤ r₁
    · have hsub : Finset.Ico k₁ r₁ ⊆ Finset.Ico k₂ r₂ := Finset.Ico_subset_Ico hk hr
      dsimp only [P_w]
      rw [← Finset.prod_sdiff hsub]
      exact le_mul_of_one_le_left
        (Finset.prod_nonneg fun i _ ↦ le_trans zero_le_one (hw_ge1 i))
        (finset_one_le_prod _ fun i _ ↦ hw_ge1 i)
    · have hemp : Finset.Ico k₁ r₁ = ∅ := Finset.Ico_eq_empty (by omega)
      dsimp only [P_w]; rw [hemp, Finset.prod_empty]; exact hPw_ge1 k₂ r₂
  let ε : ℝ := (p - 2) / (4 * p)
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε < 1 := by dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨c_sig, hc_sig_pos, hsig_back⟩ := peligrad_backward_dyadic_ineq hX hε0 hε1
  have hlim_w : Tendsto w atTop (𝓝 1) := by
    have hgap_top : Tendsto (fun i : ℕ ↦ twoDDagger q₁ p i) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hq₁_growth.eventually_ge_atTop (b : ℝ))
      refine ⟨N, fun i hi ↦ ?_⟩
      have h1 : (b : ℝ) < (intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) : ℝ) + 1 :=
        (hN i hi).trans_lt (Nat.lt_floor_add_one _)
      have h2 : b < intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) + 1 := by exact_mod_cast h1
      exact Nat.lt_succ_iff.mp h2
    have hrho_0 := hX.rho_tendsto_zero.comp hgap_top
    have hrpow_0 :
        Tendsto (fun i : ℕ ↦ rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by positivity : (2 / p) ≠ 0)] using
        (Real.continuous_rpow_const (by positivity : 0 ≤ 2 / p)).continuousAt.tendsto.comp hrho_0
    have hbase_1 : Tendsto (fun i : ℕ ↦
        1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hrpow_0.const_mul (p * (2 : ℝ) ^ (p - 2)))
    simpa [Function.comp_def, w] using
      (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).continuousAt.tendsto.comp hbase_1
  have h2eps_gt1 : 1 < (2 : ℝ) ^ (ε / 2) := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨k_w0, hk_w0⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlim_w).2 ((2 : ℝ) ^ (ε / 2)) h2eps_gt1)
  let k_w : ℕ := max k_w0 1
  have hk_w_pos : 1 ≤ k_w := le_max_right _ _
  have hw_le : ∀ i : ℕ, k_w ≤ i → w i ≤ (2 : ℝ) ^ (ε / 2) :=
    fun i hi ↦ (hk_w0 i ((le_max_left _ _).trans hi)).le
  have hPw_tail : ∀ i r : ℕ, k_w ≤ i → i ≤ r →
      P_w (i + 1) r ≤ (2 : ℝ) ^ (((r - i : ℕ) : ℝ) * (ε / 2)) := by
    intro i r hi hir
    by_cases hir1 : i + 1 ≤ r
    · calc
        P_w (i + 1) r ≤ ∏ _j ∈ Finset.Ico (i + 1) r, (2 : ℝ) ^ (ε / 2) :=
              finset_prod_le_prod (Finset.Ico (i + 1) r)
                (fun j _ ↦ le_trans zero_le_one (hw_ge1 j))
                fun j hj ↦ hw_le j (hi.trans (by have := (Finset.mem_Ico.mp hj).1; omega))
        _ = ((2 : ℝ) ^ (ε / 2)) ^ (r - (i + 1)) := by simp
        _ = (2 : ℝ) ^ (((r - (i + 1) : ℕ) : ℝ) * (ε / 2)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (((r - i : ℕ) : ℝ) * (ε / 2)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have : ((r - (i + 1) : ℕ) : ℝ) ≤ ((r - i : ℕ) : ℝ) := by
                exact_mod_cast (by omega : r - (i + 1) ≤ r - i)
              gcongr
    · have hemp : Finset.Ico (i + 1) r = ∅ := Finset.Ico_eq_empty (by omega)
      dsimp only [P_w]; rw [hemp, Finset.prod_empty]
      exact Real.one_le_rpow (by norm_num) (by positivity)
  have hdyad_rec : ∀ d : ℕ,
      a (2 ^ (k_w + d)) ≤
        (2 : ℝ) ^ ((d : ℝ) / p) * P_w k_w (k_w + d) * a (2 ^ k_w) +
        ∑ i ∈ Finset.Ico k_w (k_w + d),
          (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
            ((2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ i) +
              2 * (twoDDagger q₁ p i : ℝ) * a 1) := by
    intro d
    induction d with
    | zero => simp [P_w]
    | succ d ihd =>
      have hstep := pth_moment_two_mul_step hX hp2 hp4 hXp
        (2 ^ (k_w + d)) (twoDDagger q₁ p (k_w + d))
      rw [← pow_succ'] at hstep
      change a (2 ^ (k_w + (d + 1))) ≤
        (2 : ℝ) ^ (1 / p) * w (k_w + d) * a (2 ^ (k_w + d)) +
          (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ (k_w + d)) +
          2 * (twoDDagger q₁ p (k_w + d) : ℝ) * a 1 at hstep
      have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (1 / p) * w (k_w + d) :=
        mul_nonneg (by positivity) (le_trans zero_le_one (hw_ge1 (k_w + d)))
      have h1 := mul_le_mul_of_nonneg_left ihd hcoeff_nn
      have hlead : (2 : ℝ) ^ (1 / p) * w (k_w + d) *
          ((2 : ℝ) ^ ((d : ℝ) / p) * P_w k_w (k_w + d) * a (2 ^ k_w)) =
          (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / p) * P_w k_w (k_w + (d + 1)) * a (2 ^ k_w) := by
        have hPw_s : P_w k_w (k_w + (d + 1)) = P_w k_w (k_w + d) * w (k_w + d) := by
          dsimp only [P_w]
          rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right k_w d)]
        have hpow_s : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ ((d : ℝ) / p) =
            (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / p) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        rw [hPw_s, ← hpow_s]; ring
      have hsum_s : Finset.Ico k_w (k_w + (d + 1)) =
          insert (k_w + d) (Finset.Ico k_w (k_w + d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsum_s, Finset.sum_insert (by simp)]
      have hlast :
          (2 : ℝ) ^ (((k_w + (d + 1) - (k_w + d) - 1 : ℕ) : ℝ) / p) *
            P_w (k_w + d + 1) (k_w + (d + 1)) *
            ((2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ (k_w + d)) +
              2 * (twoDDagger q₁ p (k_w + d) : ℝ) * a 1) =
          (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ (k_w + d)) +
            2 * (twoDDagger q₁ p (k_w + d) : ℝ) * a 1 := by
        have h0 : k_w + (d + 1) - (k_w + d) - 1 = 0 := by omega
        have hemp : Finset.Ico (k_w + d + 1) (k_w + (d + 1)) = ∅ := Finset.Ico_eq_empty (by omega)
        dsimp only [P_w]; rw [h0, hemp, Finset.prod_empty]; simp
      have hprev : (2 : ℝ) ^ (1 / p) * w (k_w + d) *
          ∑ i ∈ Finset.Ico k_w (k_w + d),
            (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
              ((2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ i) +
                2 * (twoDDagger q₁ p i : ℝ) * a 1) =
          ∑ i ∈ Finset.Ico k_w (k_w + d),
            (2 : ℝ) ^ (((k_w + (d + 1) - i - 1 : ℕ) : ℝ) / p) *
              P_w (i + 1) (k_w + (d + 1)) *
              ((2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ i) +
                2 * (twoDDagger q₁ p i : ℝ) * a 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < k_w + d := (Finset.mem_Ico.mp hi).2
        have hPw_i : P_w (i + 1) (k_w + (d + 1)) = P_w (i + 1) (k_w + d) * w (k_w + d) := by
          dsimp only [P_w]
          rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega)]
        have hpow_i : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) =
            (2 : ℝ) ^ (((k_w + (d + 1) - i - 1 : ℕ) : ℝ) / p) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          have hsub : ((k_w + (d + 1) - i - 1 : ℕ) : ℝ) = ((k_w + d - i - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : k_w + (d + 1) - i - 1 = k_w + d - i - 1 + 1)
          rw [hsub]; ring
        rw [hPw_i, ← hpow_i]; ring
      rw [hlast, ← hprev]
      linarith
  let r_eps : ℝ := (2 : ℝ) ^ (-ε)
  have hr_eps_pos : 0 < r_eps := Real.rpow_pos_of_pos (by norm_num) _
  have hr_eps_lt1 : r_eps < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let r_invp : ℝ := (2 : ℝ) ^ (-(1 / p))
  have hr_invp_pos : 0 < r_invp := Real.rpow_pos_of_pos (by norm_num) _
  have hr_invp_lt1 : r_invp < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  have hsum_q1_bound : ∀ r : ℕ, ∑ i ∈ Finset.Ico k_w r, q₁ (2 ^ i) ≤
      q₁ 1 + ∑' j : ℕ, q₁ (2 ^ (j + 1)) := by
    intro r
    have hnonneg : ∀ j : ℕ, 0 ≤ q₁ (2 ^ (j + 1)) := fun j ↦
      (hq₁_pos (2 ^ (j + 1)) (Nat.one_le_pow _ 2 (by norm_num))).le
    calc
      ∑ i ∈ Finset.Ico k_w r, q₁ (2 ^ i)
          ≤ ∑ i ∈ Finset.range (r + 1), q₁ (2 ^ i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_range.mpr (by
              have := (Finset.mem_Ico.mp hi).2; omega))
              fun i _ _ ↦ (hq₁_pos (2 ^ i) (Nat.one_le_pow i 2 (by norm_num))).le
      _ = q₁ (2 ^ 0) + ∑ j ∈ Finset.range r, q₁ (2 ^ (j + 1)) := by
            rw [Finset.sum_range_succ']; ring
      _ ≤ q₁ 1 + ∑' j : ℕ, q₁ (2 ^ (j + 1)) := by
            rw [pow_zero]; gcongr
            exact hq₁_sum.sum_le_tsum (Finset.range r) fun j _ ↦ hnonneg j
  let C_q1 : ℝ := q₁ 1 + ∑' j : ℕ, q₁ (2 ^ (j + 1))
  have hC_q1_nn : 0 ≤ C_q1 := by
    have hq1_1 : 0 ≤ q₁ 1 := (hq₁_pos 1 le_rfl).le
    have hts : 0 ≤ ∑' j : ℕ, q₁ (2 ^ (j + 1)) :=
      tsum_nonneg fun j ↦ (hq₁_pos (2 ^ (j + 1)) (Nat.one_le_pow _ 2 (by norm_num))).le
    dsimp only [C_q1]; linarith
  let C_tail_dyad : ℝ :=
    (2 : ℝ) ^ ((p + 1) / 2) * (1 / (1 - r_eps)) +
      (2 : ℝ) ^ ((p + 1) / 2) * c_sig * (1 / (1 - r_invp)) +
      2 * C_q1 + (2 ^ k_w : ℝ)
  have hC_tail_pos : 0 < C_tail_dyad := by
    have : 0 < 1 - r_eps := by linarith
    have : 0 < 1 - r_invp := by linarith
    dsimp only [C_tail_dyad]; positivity
  have hge_kw : ∀ r : ℕ, k_w ≤ r →
      a (2 ^ r) ≤ C_tail_dyad *
        ((2 : ℝ) ^ ((r : ℝ) / p) * P_w 1 (r + 1) * a 1 + sigma X μ (2 ^ r)) := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hrec := hdyad_rec d
    have hPw_sub : P_w k_w (k_w + d) ≤ P_w 1 (k_w + d + 1) :=
      hPw_mono k_w 1 (k_w + d) (k_w + d + 1) hk_w_pos (Nat.le_succ _)
    have hpow_d_le : (2 : ℝ) ^ ((d : ℝ) / p) ≤ (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (d : ℝ) ≤ ((k_w + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left d k_w
      gcongr
    have hakw_le : a (2 ^ k_w) ≤ (2 ^ k_w : ℝ) * a 1 := by
      simpa [Nat.cast_pow, Nat.cast_ofNat] using ha_lin (2 ^ k_w)
    have hterm1 : (2 : ℝ) ^ ((d : ℝ) / p) * P_w k_w (k_w + d) * a (2 ^ k_w) ≤
        (2 ^ k_w : ℝ) * ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
      have hnn1 : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / p) := by positivity
      have hnn2 : 0 ≤ P_w k_w (k_w + d) := le_trans zero_le_one (hPw_ge1 _ _)
      have hnn3 : 0 ≤ a (2 ^ k_w) := ha_nn _
      have hnn4 : 0 ≤ P_w 1 (k_w + d + 1) := le_trans zero_le_one (hPw_ge1 _ _)
      calc
        (2 : ℝ) ^ ((d : ℝ) / p) * P_w k_w (k_w + d) * a (2 ^ k_w)
            ≤ (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) *
                ((2 ^ k_w : ℝ) * a 1) := by gcongr
        _ = (2 ^ k_w : ℝ) *
              ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by ring
    have hsum_sig : ∑ i ∈ Finset.Ico k_w (k_w + d),
        (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
          ((2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ i)) ≤
        ((2 : ℝ) ^ ((p + 1) / 2) * (1 / (1 - r_eps))) * sigma X μ (2 ^ (k_w + d)) +
          ((2 : ℝ) ^ ((p + 1) / 2) * c_sig * (1 / (1 - r_invp))) *
            ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
      have hpoint : ∀ i ∈ Finset.Ico k_w (k_w + d),
          (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
            ((2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ i)) ≤
          (2 : ℝ) ^ ((p + 1) / 2) * r_eps ^ (k_w + d - i) * sigma X μ (2 ^ (k_w + d)) +
            (2 : ℝ) ^ ((p + 1) / 2) * c_sig * r_invp ^ i *
              ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
        intro i hi
        have hi_ge : k_w ≤ i := (Finset.mem_Ico.mp hi).1
        have hi_lt : i < k_w + d := (Finset.mem_Ico.mp hi).2
        have hback := hsig_back i (k_w + d) hi_lt.le
        have hPw_t := hPw_tail i (k_w + d) hi_ge hi_lt.le
        have hPw_all : P_w (i + 1) (k_w + d) ≤ P_w 1 (k_w + d + 1) :=
          hPw_mono (i + 1) 1 (k_w + d) (k_w + d + 1) (by omega) (Nat.le_succ _)
        have hpow_sig : (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) *
            (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε / 2)) *
            (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2) ≤ r_eps ^ (k_w + d - i) := by
          dsimp only [r_eps]
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hsub1 : ((k_w + d - i - 1 : ℕ) : ℝ) ≤ ((k_w + d - i : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k_w + d - i - 1 ≤ k_w + d - i)
          have hdiv : ((k_w + d - i - 1 : ℕ) : ℝ) / p ≤ ((k_w + d - i : ℕ) : ℝ) / p :=
            div_le_div_of_nonneg_right hsub1 hp_pos.le
          have hε_id : 1 / p + ε - 1 / 2 = -ε := by
            dsimp only [ε]; field_simp [hp_pos.ne']; ring
          have hmul_id : ((k_w + d - i : ℕ) : ℝ) * (1 / p + ε - 1 / 2) =
              ((k_w + d - i : ℕ) : ℝ) * (-ε) := by rw [hε_id]
          calc
            ((k_w + d - i - 1 : ℕ) : ℝ) / p + ((k_w + d - i : ℕ) : ℝ) * (ε / 2) +
                ((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2
                ≤ ((k_w + d - i : ℕ) : ℝ) / p + ((k_w + d - i : ℕ) : ℝ) * (ε / 2) +
                    ((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2 := by gcongr
            _ = ((k_w + d - i : ℕ) : ℝ) * (1 / p + ε - 1 / 2) := by ring
            _ = (-ε) * ((k_w + d - i : ℕ) : ℝ) := by rw [hmul_id]; ring
        have hpow_const : (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) ≤
            r_invp ^ i * (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) := by
          dsimp only [r_invp]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hsub : ((k_w + d - i - 1 : ℕ) : ℝ) + (i : ℝ) ≤ ((k_w + d : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k_w + d - i - 1 + i ≤ k_w + d)
          have h1 : (((k_w + d - i - 1 : ℕ) : ℝ) + (i : ℝ)) / p ≤ ((k_w + d : ℕ) : ℝ) / p :=
            div_le_div_of_nonneg_right hsub hp_pos.le
          have hL : ((k_w + d - i - 1 : ℕ) : ℝ) / p =
              (((k_w + d - i - 1 : ℕ) : ℝ) + (i : ℝ)) / p - (i : ℝ) / p := by ring
          have hR : -(1 / p) * (i : ℝ) + ((k_w + d : ℕ) : ℝ) / p =
              ((k_w + d : ℕ) : ℝ) / p - (i : ℝ) / p := by ring
          linarith
        have hnn_p1 : 0 ≤ (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) := by positivity
        have hnn_Pw : 0 ≤ P_w (i + 1) (k_w + d) := le_trans zero_le_one (hPw_ge1 _ _)
        have hnn_2p : 0 ≤ (2 : ℝ) ^ ((p + 1) / 2) := by positivity
        have hnn_s : 0 ≤ sigma X μ (2 ^ i) := sigma_nonneg X μ (2 ^ i)
        calc
          (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
              ((2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ i))
              ≤ (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
                  ((2 : ℝ) ^ ((p + 1) / 2) *
                    ((2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2) *
                      sigma X μ (2 ^ (k_w + d)) + c_sig * sigma X μ 1)) := by gcongr
          _ = (2 : ℝ) ^ ((p + 1) / 2) *
                ((2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
                  (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2)) *
                sigma X μ (2 ^ (k_w + d)) +
              (2 : ℝ) ^ ((p + 1) / 2) * c_sig *
                ((2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
                  sigma X μ 1) := by ring
          _ ≤ (2 : ℝ) ^ ((p + 1) / 2) * r_eps ^ (k_w + d - i) * sigma X μ (2 ^ (k_w + d)) +
              (2 : ℝ) ^ ((p + 1) / 2) * c_sig * r_invp ^ i *
                ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
                have hpartA : (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) *
                    P_w (i + 1) (k_w + d) *
                    (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2) ≤
                    r_eps ^ (k_w + d - i) := by
                  have : 0 ≤ (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2) := by positivity
                  exact (by gcongr :
                    (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
                      (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2) ≤
                    (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) *
                      (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε / 2)) *
                      (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2)).trans hpow_sig
                have hpartB : (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) *
                    P_w (i + 1) (k_w + d) * sigma X μ 1 ≤
                    r_invp ^ i *
                      ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
                  have hnn_s1 : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
                  have hnn_P1 : 0 ≤ P_w 1 (k_w + d + 1) := le_trans zero_le_one (hPw_ge1 _ _)
                  have hnn_a1 : 0 ≤ a 1 := ha_nn 1
                  calc
                    (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) *
                        P_w (i + 1) (k_w + d) * sigma X μ 1
                        ≤ (r_invp ^ i * (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p)) *
                            P_w 1 (k_w + d + 1) * a 1 := by gcongr
                    _ = r_invp ^ i *
                          ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) *
                            P_w 1 (k_w + d + 1) * a 1) := by ring
                have hnn_sr : 0 ≤ sigma X μ (2 ^ (k_w + d)) := sigma_nonneg X μ (2 ^ (k_w + d))
                have hA := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hpartA hnn_sr) hnn_2p
                have hB := mul_le_mul_of_nonneg_left hpartB
                  (mul_nonneg hnn_2p hc_sig_pos.le)
                have hA_lhs : (2 : ℝ) ^ ((p + 1) / 2) *
                    ((2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
                      (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2) *
                      sigma X μ (2 ^ (k_w + d))) =
                    (2 : ℝ) ^ ((p + 1) / 2) *
                      ((2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
                        (2 : ℝ) ^ (((k_w + d - i : ℕ) : ℝ) * (ε - 1) / 2)) *
                      sigma X μ (2 ^ (k_w + d)) := by ring
                have hA_rhs : (2 : ℝ) ^ ((p + 1) / 2) *
                    (r_eps ^ (k_w + d - i) * sigma X μ (2 ^ (k_w + d))) =
                    (2 : ℝ) ^ ((p + 1) / 2) * r_eps ^ (k_w + d - i) *
                      sigma X μ (2 ^ (k_w + d)) := by ring
                have hB_rhs : (2 : ℝ) ^ ((p + 1) / 2) * c_sig *
                    (r_invp ^ i * ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) *
                      P_w 1 (k_w + d + 1) * a 1)) =
                    (2 : ℝ) ^ ((p + 1) / 2) * c_sig * r_invp ^ i *
                      ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) *
                        P_w 1 (k_w + d + 1) * a 1) := by ring
                rw [hA_lhs, hA_rhs] at hA
                rw [hB_rhs] at hB
                exact add_le_add hA hB
      have hgeom_ico :
          ∑ i ∈ Finset.Ico k_w (k_w + d), r_eps ^ (k_w + d - i) ≤ 1 / (1 - r_eps) := by
        have h1mr_pos : 0 < 1 - r_eps := by linarith
        have hinj : ∀ i₁ ∈ Finset.Ico k_w (k_w + d), ∀ i₂ ∈ Finset.Ico k_w (k_w + d),
            k_w + d - i₁ = k_w + d - i₂ → i₁ = i₂ := by
          intro i₁ hi₁ i₂ hi₂ heq
          have := (Finset.mem_Ico.mp hi₁).2; have := (Finset.mem_Ico.mp hi₂).2; omega
        have hmap : ∑ i ∈ Finset.Ico k_w (k_w + d), r_eps ^ (k_w + d - i) ≤
            ∑ m ∈ Finset.range (d + 1), r_eps ^ m := by
          refine Finset.sum_le_sum_of_injOn (fun i ↦ k_w + d - i) hinj
            (Finset.image_subset_iff.mpr fun i hi ↦ Finset.mem_range.mpr (by
              have := (Finset.mem_Ico.mp hi).1; have := (Finset.mem_Ico.mp hi).2; omega))
            (fun _ _ ↦ le_rfl)
            (fun m _ _ ↦ pow_nonneg hr_eps_pos.le m)
        rw [geom_sum_eq hr_eps_lt1.ne] at hmap
        have hle1 : (r_eps ^ (d + 1) - 1) / (r_eps - 1) ≤ 1 / (1 - r_eps) := by
          have hrew : (r_eps ^ (d + 1) - 1) / (r_eps - 1) =
              (1 - r_eps ^ (d + 1)) / (1 - r_eps) := by
            rw [← neg_div_neg_eq]; ring_nf
          rw [hrew]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg hr_eps_pos.le (d + 1)]) h1mr_pos.le
        exact hmap.trans hle1
      have hgeom_invp : ∑ i ∈ Finset.Ico k_w (k_w + d), r_invp ^ i ≤ 1 / (1 - r_invp) := by
        have h1mr_pos : 0 < 1 - r_invp := by linarith
        have hmap : ∑ i ∈ Finset.Ico k_w (k_w + d), r_invp ^ i ≤
            ∑ m ∈ Finset.range (k_w + d), r_invp ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
            fun m _ _ ↦ pow_nonneg hr_invp_pos.le m
        rw [geom_sum_eq hr_invp_lt1.ne] at hmap
        have hrew : (r_invp ^ (k_w + d) - 1) / (r_invp - 1) =
            (1 - r_invp ^ (k_w + d)) / (1 - r_invp) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [hrew] at hmap
        exact hmap.trans
          (div_le_div_of_nonneg_right
            (by linarith [pow_nonneg hr_invp_pos.le (k_w + d)]) h1mr_pos.le)
      calc
        ∑ i ∈ Finset.Ico k_w (k_w + d),
            (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
              ((2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ i))
            ≤ ∑ i ∈ Finset.Ico k_w (k_w + d),
                ((2 : ℝ) ^ ((p + 1) / 2) * r_eps ^ (k_w + d - i) * sigma X μ (2 ^ (k_w + d)) +
                  (2 : ℝ) ^ ((p + 1) / 2) * c_sig * r_invp ^ i *
                    ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1)) :=
              Finset.sum_le_sum hpoint
        _ = (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ (k_w + d)) *
              (∑ i ∈ Finset.Ico k_w (k_w + d), r_eps ^ (k_w + d - i)) +
            (2 : ℝ) ^ ((p + 1) / 2) * c_sig *
              ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) *
              (∑ i ∈ Finset.Ico k_w (k_w + d), r_invp ^ i) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> (refine Finset.sum_congr rfl fun i _ ↦ ?_; ring)
        _ ≤ ((2 : ℝ) ^ ((p + 1) / 2) * (1 / (1 - r_eps))) * sigma X μ (2 ^ (k_w + d)) +
              ((2 : ℝ) ^ ((p + 1) / 2) * c_sig * (1 / (1 - r_invp))) *
                ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
              have hnnA : 0 ≤ (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ (k_w + d)) :=
                mul_nonneg (by positivity) (sigma_nonneg X μ (2 ^ (k_w + d)))
              have hnnB : 0 ≤ (2 : ℝ) ^ ((p + 1) / 2) * c_sig *
                  ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
                have hP_nn := le_trans zero_le_one (hPw_ge1 1 (k_w + d + 1))
                have ha1_nn := ha_nn 1
                positivity
              have hA := mul_le_mul_of_nonneg_left hgeom_ico hnnA
              have hB := mul_le_mul_of_nonneg_left hgeom_invp hnnB
              linarith [show (2 : ℝ) ^ ((p + 1) / 2) * sigma X μ (2 ^ (k_w + d)) *
                  (1 / (1 - r_eps)) =
                ((2 : ℝ) ^ ((p + 1) / 2) * (1 / (1 - r_eps))) * sigma X μ (2 ^ (k_w + d)) by ring,
                show (2 : ℝ) ^ ((p + 1) / 2) * c_sig *
                  ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) *
                  (1 / (1 - r_invp)) =
                ((2 : ℝ) ^ ((p + 1) / 2) * c_sig * (1 / (1 - r_invp))) *
                  ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) by ring]
    have hsum_dd : ∑ i ∈ Finset.Ico k_w (k_w + d),
        (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
          (2 * (twoDDagger q₁ p i : ℝ) * a 1) ≤
        (2 * C_q1) * ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
      have hpoint : ∀ i ∈ Finset.Ico k_w (k_w + d),
          (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
            (2 * (twoDDagger q₁ p i : ℝ) * a 1) ≤
          2 * q₁ (2 ^ i) *
            ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
        intro i hi
        have hi_lt : i < k_w + d := (Finset.mem_Ico.mp hi).2
        have hdd_le : (twoDDagger q₁ p i : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i) :=
          Nat.floor_le (by
            have := (hq₁_pos (2 ^ i) (Nat.one_le_pow i 2 (by norm_num))).le; positivity)
        have hPw_all : P_w (i + 1) (k_w + d) ≤ P_w 1 (k_w + d + 1) :=
          hPw_mono (i + 1) 1 (k_w + d) (k_w + d + 1) (by omega) (Nat.le_succ _)
        have hpow_comb : (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) *
            (2 : ℝ) ^ ((i : ℝ) / p) ≤ (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) := by
          rw [← Real.rpow_add (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hsub : ((k_w + d - i - 1 : ℕ) : ℝ) + (i : ℝ) ≤ ((k_w + d : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k_w + d - i - 1 + i ≤ k_w + d)
          linarith [show ((k_w + d - i - 1 : ℕ) : ℝ) / p + (i : ℝ) / p =
            (((k_w + d - i - 1 : ℕ) : ℝ) + (i : ℝ)) / p by ring,
            div_le_div_of_nonneg_right hsub hp_pos.le]
        have hnn_p1 : 0 ≤ (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) := by positivity
        have hnn_Pw : 0 ≤ P_w (i + 1) (k_w + d) := le_trans zero_le_one (hPw_ge1 _ _)
        have hnn_P1 : 0 ≤ P_w 1 (k_w + d + 1) := le_trans zero_le_one (hPw_ge1 _ _)
        have hnn_a1 : 0 ≤ a 1 := ha_nn 1
        have hnn_q : 0 ≤ q₁ (2 ^ i) := (hq₁_pos (2 ^ i) (Nat.one_le_pow i 2 (by norm_num))).le
        calc
          (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
              (2 * (twoDDagger q₁ p i : ℝ) * a 1)
              ≤ (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) *
                  (2 * ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) * a 1) := by gcongr
          _ = 2 * q₁ (2 ^ i) *
                (((2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * (2 : ℝ) ^ ((i : ℝ) / p)) *
                  P_w 1 (k_w + d + 1) * a 1) := by ring
          _ ≤ 2 * q₁ (2 ^ i) *
                ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
                gcongr
      calc
        ∑ i ∈ Finset.Ico k_w (k_w + d),
            (2 : ℝ) ^ (((k_w + d - i - 1 : ℕ) : ℝ) / p) * P_w (i + 1) (k_w + d) *
              (2 * (twoDDagger q₁ p i : ℝ) * a 1)
            ≤ ∑ i ∈ Finset.Ico k_w (k_w + d),
                2 * q₁ (2 ^ i) *
                  ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) :=
              Finset.sum_le_sum hpoint
        _ = 2 * ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) *
              ∑ i ∈ Finset.Ico k_w (k_w + d), q₁ (2 ^ i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ ≤ (2 * C_q1) * ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by
              have hnnB : 0 ≤ (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) *
                  P_w 1 (k_w + d + 1) * a 1 := by
                have hP_nn := le_trans zero_le_one (hPw_ge1 1 (k_w + d + 1))
                have ha1_nn := ha_nn 1
                positivity
              have hs := hsum_q1_bound (k_w + d)
              calc
                2 * ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) *
                    ∑ i ∈ Finset.Ico k_w (k_w + d), q₁ (2 ^ i)
                    ≤ 2 * ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) *
                        P_w 1 (k_w + d + 1) * a 1) * C_q1 := by gcongr
                _ = (2 * C_q1) *
                      ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) := by ring
    simp_rw [mul_add] at hrec
    rw [Finset.sum_add_distrib] at hrec
    have hnn_B : 0 ≤ (2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1 := by
      have hP_nn := le_trans zero_le_one (hPw_ge1 1 (k_w + d + 1))
      have ha1_nn := ha_nn 1
      positivity
    have hnn_S : 0 ≤ sigma X μ (2 ^ (k_w + d)) := sigma_nonneg X μ (2 ^ (k_w + d))
    have h1mr_eps : 0 < 1 - r_eps := by linarith
    have h1mr_invp : 0 < 1 - r_invp := by linarith
    have hcomb_le : ((2 : ℝ) ^ ((p + 1) / 2) * (1 / (1 - r_eps))) * sigma X μ (2 ^ (k_w + d)) +
        ((2 : ℝ) ^ ((p + 1) / 2) * c_sig * (1 / (1 - r_invp)) + 2 * C_q1 + (2 ^ k_w : ℝ)) *
          ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1) ≤
        C_tail_dyad *
          ((2 : ℝ) ^ (((k_w + d : ℕ) : ℝ) / p) * P_w 1 (k_w + d + 1) * a 1 +
            sigma X μ (2 ^ (k_w + d))) := by
      have hc1_le : (2 : ℝ) ^ ((p + 1) / 2) * (1 / (1 - r_eps)) ≤ C_tail_dyad := by
        dsimp only [C_tail_dyad]
        linarith [show 0 ≤ (2 : ℝ) ^ ((p + 1) / 2) * c_sig * (1 / (1 - r_invp)) +
          2 * C_q1 + (2 ^ k_w : ℝ) by positivity]
      have hc2_le : (2 : ℝ) ^ ((p + 1) / 2) * c_sig * (1 / (1 - r_invp)) +
          2 * C_q1 + (2 ^ k_w : ℝ) ≤ C_tail_dyad := by
        dsimp only [C_tail_dyad]
        linarith [show 0 ≤ (2 : ℝ) ^ ((p + 1) / 2) * (1 / (1 - r_eps)) by positivity]
      have h1 := mul_le_mul_of_nonneg_right hc1_le hnn_S
      have h2 := mul_le_mul_of_nonneg_right hc2_le hnn_B
      linarith
    linarith
  let c_init : ℝ := (Finset.Icc 1 k_w).sup' ⟨1, Finset.left_mem_Icc.mpr hk_w_pos⟩
    fun l ↦ (2 ^ l : ℝ) * (2 : ℝ) ^ (-((l : ℝ) / p))
  let C_dyad : ℝ := max C_tail_dyad c_init
  have hC_dyad_pos : 0 < C_dyad := lt_of_lt_of_le hC_tail_pos (le_max_left _ _)
  refine ⟨C_dyad, hC_dyad_pos, fun r hr ↦ ?_⟩
  have hIco_r : Finset.Ico 1 (r + 1) = Finset.Icc 1 r := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  by_cases hr_ge : k_w ≤ r
  · have hnn_rhs : 0 ≤ (2 : ℝ) ^ ((r : ℝ) / p) * P_w 1 (r + 1) * a 1 + sigma X μ (2 ^ r) := by
      have hP_nn := le_trans zero_le_one (hPw_ge1 1 (r + 1))
      have ha1_nn := ha_nn 1
      have hsig_nn := sigma_nonneg X μ (2 ^ r)
      positivity
    have hkw := (hge_kw r hr_ge).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_tail_dyad c_init) hnn_rhs)
    dsimp only [P_w, a, w] at hkw; rwa [hIco_r] at hkw
  · rw [not_le] at hr_ge
    have hmem : r ∈ Finset.Icc 1 k_w := Finset.mem_Icc.mpr ⟨hr, hr_ge.le⟩
    have hsup := Finset.le_sup'
      (fun (l : ℕ) ↦ (2 ^ l : ℝ) * (2 : ℝ) ^ (-((l : ℝ) / p))) hmem
    have har_le : a (2 ^ r) ≤ (2 ^ r : ℝ) * a 1 := by
      simpa [Nat.cast_pow, Nat.cast_ofNat] using ha_lin (2 ^ r)
    have hcancel : ((2 ^ r : ℝ) * (2 : ℝ) ^ (-((r : ℝ) / p))) * (2 : ℝ) ^ ((r : ℝ) / p) =
        (2 ^ r : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, mul_one]
    have hPw_1 : 1 ≤ ∏ i ∈ Finset.Icc 1 r,
        (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p) := by
      have h := hPw_ge1 1 (r + 1); dsimp only [P_w] at h; rwa [hIco_r] at h
    have hnn_a1 : 0 ≤ a 1 := ha_nn 1
    have hnn_2r : 0 ≤ (2 : ℝ) ^ ((r : ℝ) / p) := by positivity
    have hnn_sig : 0 ≤ sigma X μ (2 ^ r) := sigma_nonneg X μ (2 ^ r)
    calc
      a (2 ^ r) ≤ (2 ^ r : ℝ) * a 1 := har_le
      _ = ((2 ^ r : ℝ) * (2 : ℝ) ^ (-((r : ℝ) / p))) * ((2 : ℝ) ^ ((r : ℝ) / p) * 1 * a 1) := by
            rw [mul_one, ← mul_assoc, hcancel]
      _ ≤ C_dyad * ((2 : ℝ) ^ ((r : ℝ) / p) *
            (∏ i ∈ Finset.Icc 1 r,
              (1 + p * (2 : ℝ) ^ (p - 2) *
                rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)) *
            a 1 + sigma X μ (2 ^ r)) := by
            have hc_le : (2 ^ r : ℝ) * (2 : ℝ) ^ (-((r : ℝ) / p)) ≤ C_dyad :=
              hsup.trans (le_max_right _ _)
            have hprod_le : (2 : ℝ) ^ ((r : ℝ) / p) * 1 * a 1 ≤
                (2 : ℝ) ^ ((r : ℝ) / p) *
                  (∏ i ∈ Finset.Icc 1 r,
                    (1 + p * (2 : ℝ) ^ (p - 2) *
                      rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)) *
                  a 1 + sigma X μ (2 ^ r) := by
              have hle1 : (2 : ℝ) ^ ((r : ℝ) / p) * 1 * a 1 ≤
                  (2 : ℝ) ^ ((r : ℝ) / p) *
                    (∏ i ∈ Finset.Icc 1 r,
                      (1 + p * (2 : ℝ) ^ (p - 2) *
                        rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)) * a 1 := by
                gcongr
              exact hle1.trans (le_add_of_nonneg_right hnn_sig)
            have hnn_left : 0 ≤ (2 : ℝ) ^ ((r : ℝ) / p) * 1 * a 1 := by positivity
            exact mul_le_mul hc_le hprod_le hnn_left hC_dyad_pos.le

/-- Lemma 3.3 (`\label{lem:inq:4th:moment}` in `arXiv:2609.04638`):
For $p \in (2, 4]$ and a non-increasing function $q_1 : \mathbb{N} \to (0, \infty)$ with
$2^{i/p} q_1(2^i) \to \infty$ (in particular, any slowly varying $q_1$ by
`slowlyVarying_rpow_dyadic_tendsto_atTop`) and $\sum_{i=1}^\infty q_1(2^i) < \infty$, if $(X_t)$
satisfies `(1.1)` and $\mathbb{E}|X_0|^p < \infty$, then there exists $\widetilde{c}_3 > 0$ such
that for all $n \ge 1$,
$\mathbb{E}|S_n|^p \le \widetilde{c}_3 \bigl(n \exp(p 2^{p-2} \sum_{i=1}^{[\log_2 n]}
\rho^{2/p}(2_\ddagger^{i/p})) \mathbb{E}|X_0|^p + \sigma_n^p\bigr)$. -/
theorem lem_inq_4th_moment {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {p : ℝ} (hp2 : 2 < p) (hp4 : p ≤ 4)
    (hXp : MemLp (X 0) (ENNReal.ofReal p) μ)
    {q₁ : ℕ → ℝ} (hq₁_pos : ∀ n : ℕ, 1 ≤ n → 0 < q₁ n)
    (hq₁_growth : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) atTop atTop)
    (hq₁_sum : Summable (fun i : ℕ ↦ q₁ (2 ^ (i + 1)))) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, |partialSum X n ω| ^ p ∂μ ≤
        c₃ * ((n : ℝ) * Real.exp (p * (2 : ℝ) ^ (p - 2) *
          ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
            rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) * (∫ ω, |X 0 ω| ^ p ∂μ) +
          sigma X μ n ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨C_dyad, hC_dyad_pos, hdyad⟩ :=
    lem_inq_4th_moment_dyadic hX hp2 hp4 hXp hq₁_pos hq₁_growth hq₁_sum
  obtain ⟨c_back, hc_back_pos, hsig_back⟩ :=
    peligrad_backward_dyadic_ineq hX
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N_mono, hN_mono⟩ := ibragimov_variance_almost_mono hX.measurable hX.stationary
    hX.memLp_two hX.isRhoMixing hX.variance_tendsto_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  let N_cut : ℕ := max (2 * N_mono + 2) 2
  have hN_cut_pos : 1 ≤ N_cut := by dsimp only [N_cut]; omega
  let c_rad_fin : ℝ := (Finset.Icc 1 N_cut).sup' ⟨1, Finset.left_mem_Icc.mpr hN_cut_pos⟩
    fun m ↦ sigma X μ (2 ^ intPart (log2 (m : ℝ))) / sigma X μ m
  let C_rad : ℝ := max (Real.sqrt 2) c_rad_fin
  have hC_rad_pos : 0 < C_rad :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (le_max_left _ _)
  have hrad_le : ∀ n : ℕ, 1 ≤ n →
      sigma X μ (2 ^ intPart (log2 (n : ℝ))) ≤ C_rad * sigma X μ n := by
    intro n hn
    by_cases hn_le : n ≤ N_cut
    · have hmem : n ∈ Finset.Icc 1 N_cut := Finset.mem_Icc.mpr ⟨hn, hn_le⟩
      have hsup := Finset.le_sup'
        (fun (m : ℕ) ↦ sigma X μ (2 ^ intPart (log2 (m : ℝ))) / sigma X μ m) hmem
      have h1 : sigma X μ (2 ^ intPart (log2 (n : ℝ))) / sigma X μ n ≤ C_rad :=
        hsup.trans (le_max_right _ _)
      rw [div_le_iff₀ (hX.sigma_pos hn)] at h1
      exact h1
    · rw [not_le] at hn_le
      set r : ℕ := intPart (log2 (n : ℝ))
      have h2r_le : 2 ^ r ≤ n := two_pow_intPart_log2_le hn
      have hn_lt : n < 2 ^ (r + 1) := lt_two_pow_intPart_log2_succ hn
      have h2r_ge_N : N_mono ≤ 2 ^ r := by
        have : 2 * N_mono + 2 < 2 * 2 ^ r := by
          have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
          dsimp only [N_cut] at hn_le; omega
        omega
      have hmono := hN_mono (2 ^ r) n h2r_ge_N h2r_le
      rw [← sq_sigma, ← sq_sigma] at hmono
      have hsq : sigma X μ (2 ^ r) ^ 2 ≤ (Real.sqrt 2 * sigma X μ n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
      have h1 := (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sigma_nonneg X μ n)))
      rw [Real.sqrt_sq (sigma_nonneg X μ (2 ^ r))] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sigma_nonneg X μ n))
  let q_p : ℝ := (2 : ℝ) ^ (1 / p)
  have hq_p_gt1 : 1 < q_p := Real.one_lt_rpow (by norm_num) (by positivity)
  let C_geom_p : ℝ := q_p / (q_p - 1)
  have hC_geom_p_pos : 0 < C_geom_p := div_pos (by linarith) (by linarith)
  let q_s : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hq_s_pos : 0 < q_s := Real.rpow_pos_of_pos (by norm_num) _
  have hq_s_lt1 : q_s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C_geom_s : ℝ := 1 / (1 - q_s)
  have hC_geom_s_pos : 0 < C_geom_s := div_pos zero_lt_one (by linarith)
  let C_lin : ℝ := 1 + C_dyad * C_geom_p + C_dyad * c_back * (p / Real.log 2)
  let C_sig : ℝ := C_dyad * C_geom_s * C_rad
  let c₃ : ℝ := (2 : ℝ) ^ p * max (C_lin ^ p) (C_sig ^ p)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₃_pos : 0 < c₃ := by
    have : 0 < C_lin := by positivity
    positivity
  have ha1_pow : ((∫ ω, |partialSum X 1 ω| ^ p ∂μ) ^ (1 / p)) ^ p = ∫ ω, |X 0 ω| ^ p ∂μ := by
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hid : IdentDistrib (partialSum X 1) (X 0) μ μ := by
      refine ⟨(measurable_shiftedPartialSum hX.measurable 0 1).aemeasurable,
        (hX.measurable 0).aemeasurable, ?_⟩
      have hshift := hX.stationary.map_intShift 1
      have hp0 : Measurable (fun f : ℤ → ℝ ↦ f 0) := measurable_pi_apply 0
      have hmap0 : (μ.map fun ω t ↦ X t ω).map (fun f : ℤ → ℝ ↦ f 0) = μ.map (X 0) := by
        rw [Measure.map_map hp0 (Measurable.of_eval hX.measurable)]; rfl
      have hmap1 : ((μ.map fun ω t ↦ X t ω).map (intCoordShift 1)).map
          (fun f : ℤ → ℝ ↦ f 0) = μ.map (partialSum X 1) := by
        rw [Measure.map_map hp0 (measurable_intCoordShift 1),
          Measure.map_map (hp0.comp (measurable_intCoordShift 1))
            (Measurable.of_eval hX.measurable)]
        congr 1; ext ω; simp [partialSum_apply, shiftedPartialSum_apply, intCoordShift_apply]
      rw [← hmap1, ← hmap0, hshift]
    exact (hid.comp (u := fun x : ℝ ↦ |x| ^ p)
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable).integral_eq
  refine ⟨c₃, hc₃_pos, fun n hn ↦ ?_⟩
  set r : ℕ := intPart (log2 (n : ℝ))
  have hn_lt : n < 2 ^ (r + 1) := lt_two_pow_intPart_log2_succ hn
  have h2r_le : (2 : ℝ) ^ ((r : ℝ) / p) ≤ (n : ℝ) ^ (1 / p) := by
    have h2r_nat : ((2 ^ r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_pow_intPart_log2_le hn
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h2r_nat
    calc
      (2 : ℝ) ^ ((r : ℝ) / p) = ((2 : ℝ) ^ (r : ℝ)) ^ (1 / p) := by
            rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (n : ℝ) ^ (1 / p) := Real.rpow_le_rpow (by positivity) h2r_nat (by positivity)
  let a1 : ℝ := (∫ ω, |partialSum X 1 ω| ^ p ∂μ) ^ (1 / p)
  have ha1_nn : 0 ≤ a1 :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  let P_tot : ℝ := ∏ i ∈ Finset.Icc 1 r,
    (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
  have hP_ge1 : 1 ≤ P_tot := finset_one_le_prod (Finset.Icc 1 r) fun i _ ↦ Real.one_le_rpow
    (le_add_of_nonneg_right (by have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity))
    (by positivity)
  have hP_exp : P_tot ≤ Real.exp ((2 : ℝ) ^ (p - 2) *
      ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) := by
    dsimp only [P_tot]
    calc
      ∏ i ∈ Finset.Icc 1 r,
          (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
          ≤ ∏ i ∈ Finset.Icc 1 r,
              Real.exp ((2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) := by
            refine finset_prod_le_prod (Finset.Icc 1 r)
              (fun i _ ↦ Real.rpow_nonneg
                (by have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity) _)
              fun i _ ↦ ?_
            have h1 : 1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
                Real.exp (p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) :=
              (Real.add_one_le_exp _).trans_eq' (add_comm _ _)
            calc
              (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)
                  ≤ Real.exp (p * (2 : ℝ) ^ (p - 2) *
                      rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p) :=
                    Real.rpow_le_rpow
                      (by have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity)
                      h1 (by positivity)
              _ = Real.exp ((2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) := by
                    rw [← Real.exp_mul]; congr 1; field_simp [hp_pos.ne']
      _ = Real.exp ((2 : ℝ) ^ (p - 2) *
            ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) := by
            rw [← Real.exp_sum, Finset.mul_sum]
  have hbin := lpNorm_partialSum_le_sum_dyadic hX hp1 hXp r n hn_lt
  rw [Finset.sum_range_succ'] at hbin
  have htail_dyad : ∑ j ∈ Finset.range r,
      (∫ ω, |partialSum X (2 ^ (j + 1)) ω| ^ p ∂μ) ^ (1 / p) ≤
      (C_dyad * C_geom_p + C_dyad * c_back * (p / Real.log 2)) *
          ((n : ℝ) ^ (1 / p) * P_tot * a1) +
        C_sig * sigma X μ n := by
    have hpoint : ∀ j ∈ Finset.range r,
        (∫ ω, |partialSum X (2 ^ (j + 1)) ω| ^ p ∂μ) ^ (1 / p) ≤
        C_dyad * P_tot * a1 * q_p ^ (j + 1) +
          C_dyad * sigma X μ (2 ^ r) * q_s ^ (r - (j + 1)) +
          C_dyad * c_back * a1 := by
      intro j hj
      have hj1_le : j + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hd := hdyad (j + 1) (Nat.succ_pos j)
      have hP_sub : ∏ i ∈ Finset.Icc 1 (j + 1),
          (1 + p * (2 : ℝ) ^ (p - 2) * rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p) ≤
          P_tot := by
        dsimp only [P_tot]
        rw [← Finset.prod_sdiff (Finset.Icc_subset_Icc_right hj1_le)]
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg
            (by have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity) _)
          (finset_one_le_prod _ fun i _ ↦ Real.one_le_rpow
            (le_add_of_nonneg_right
              (by have := rhoCoeff_nonneg X μ (twoDDagger q₁ p i); positivity))
            (by positivity))
      have hqp_eq : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) = q_p ^ (j + 1) := by
        dsimp only [q_p]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hback := hsig_back (j + 1) r hj1_le
      have hqs_eq : (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (1 / 2 - 1) / 2) =
          q_s ^ (r - (j + 1)) := by
        dsimp only [q_s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hsig1 := sigma_one_le_lpNorm_one hX hp2 hXp
      change sigma X μ 1 ≤ a1 at hsig1
      have hback' : sigma X μ (2 ^ (j + 1)) ≤
          (2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (1 / 2 - 1) / 2) * sigma X μ (2 ^ r) +
            c_back * a1 :=
        by linarith [hback, mul_le_mul_of_nonneg_left hsig1 hc_back_pos.le]
      have hnn_qp : 0 ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) := by positivity
      calc
        (∫ ω, |partialSum X (2 ^ (j + 1)) ω| ^ p ∂μ) ^ (1 / p)
            ≤ C_dyad * ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) *
                (∏ i ∈ Finset.Icc 1 (j + 1),
                  (1 + p * (2 : ℝ) ^ (p - 2) *
                    rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ^ (1 / p)) *
                a1 + sigma X μ (2 ^ (j + 1))) := hd
        _ ≤ C_dyad * ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / p) * P_tot * a1 +
              ((2 : ℝ) ^ (((r - (j + 1) : ℕ) : ℝ) * (1 / 2 - 1) / 2) * sigma X μ (2 ^ r) +
                c_back * a1)) := by
              have hC_nn : 0 ≤ C_dyad := hC_dyad_pos.le
              gcongr
        _ = C_dyad * P_tot * a1 * q_p ^ (j + 1) +
              C_dyad * sigma X μ (2 ^ r) * q_s ^ (r - (j + 1)) +
              C_dyad * c_back * a1 := by rw [hqp_eq, hqs_eq]; ring
    have hsum_qp : ∑ j ∈ Finset.range r, q_p ^ (j + 1) ≤ C_geom_p * (2 : ℝ) ^ ((r : ℝ) / p) := by
      have hfac : ∀ j : ℕ, q_p ^ (j + 1) = q_p * q_p ^ j := fun j ↦ pow_succ' q_p j
      simp_rw [hfac, ← Finset.mul_sum]
      rw [geom_sum_eq hq_p_gt1.ne']
      have hden_pos : 0 < q_p - 1 := by linarith
      have hqpr : q_p ^ r = (2 : ℝ) ^ ((r : ℝ) / p) := by
        dsimp only [q_p]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [hqpr]
      have h1 : ((2 : ℝ) ^ ((r : ℝ) / p) - 1) / (q_p - 1) ≤
          (2 : ℝ) ^ ((r : ℝ) / p) / (q_p - 1) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
      calc
        q_p * (((2 : ℝ) ^ ((r : ℝ) / p) - 1) / (q_p - 1))
            ≤ q_p * ((2 : ℝ) ^ ((r : ℝ) / p) / (q_p - 1)) := by gcongr
        _ = C_geom_p * (2 : ℝ) ^ ((r : ℝ) / p) := by dsimp only [C_geom_p]; ring
    have hsum_qs : ∑ j ∈ Finset.range r, q_s ^ (r - (j + 1)) ≤ C_geom_s := by
      have hinj : ∀ j₁ ∈ Finset.range r, ∀ j₂ ∈ Finset.range r,
          r - (j₁ + 1) = r - (j₂ + 1) → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
      have hmap : ∑ j ∈ Finset.range r, q_s ^ (r - (j + 1)) ≤
          ∑ m ∈ Finset.range r, q_s ^ m :=
        Finset.sum_le_sum_of_injOn (fun j ↦ r - (j + 1)) hinj
          (Finset.image_subset_iff.mpr fun j hj ↦
            Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun _ _ ↦ le_rfl)
          (fun m _ _ ↦ pow_nonneg hq_s_pos.le m)
      rw [geom_sum_eq hq_s_lt1.ne] at hmap
      have h1ms_pos : 0 < 1 - q_s := by linarith
      have hrew : (q_s ^ r - 1) / (q_s - 1) = (1 - q_s ^ r) / (1 - q_s) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [hrew] at hmap
      exact hmap.trans
        (div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_s_pos.le r]) h1ms_pos.le)
    have hr_le_n : (r : ℝ) ≤ (p / Real.log 2) * (n : ℝ) ^ (1 / p) := by
      have hexp := Real.add_one_le_exp (((r : ℝ) / p) * Real.log 2)
      have h2eq : Real.exp (((r : ℝ) / p) * Real.log 2) = (2 : ℝ) ^ ((r : ℝ) / p) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
      rw [h2eq] at hexp
      have h1 : (r : ℝ) ≤ (p / Real.log 2) * (2 : ℝ) ^ ((r : ℝ) / p) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        nlinarith [div_mul_cancel₀ (r : ℝ) hp_pos.ne']
      exact h1.trans (mul_le_mul_of_nonneg_left h2r_le (by positivity))
    have hrad := hrad_le n hn
    change sigma X μ (2 ^ r) ≤ C_rad * sigma X μ n at hrad
    have hnn_P : 0 ≤ P_tot := le_trans zero_le_one hP_ge1
    have hnn_n1p : 0 ≤ (n : ℝ) ^ (1 / p) := by positivity
    calc
      ∑ j ∈ Finset.range r, (∫ ω, |partialSum X (2 ^ (j + 1)) ω| ^ p ∂μ) ^ (1 / p)
          ≤ ∑ j ∈ Finset.range r,
              (C_dyad * P_tot * a1 * q_p ^ (j + 1) +
                C_dyad * sigma X μ (2 ^ r) * q_s ^ (r - (j + 1)) +
                C_dyad * c_back * a1) := Finset.sum_le_sum hpoint
      _ = C_dyad * P_tot * a1 * (∑ j ∈ Finset.range r, q_p ^ (j + 1)) +
            C_dyad * sigma X μ (2 ^ r) * (∑ j ∈ Finset.range r, q_s ^ (r - (j + 1))) +
            (r : ℝ) * (C_dyad * c_back * a1) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            ring
      _ ≤ C_dyad * P_tot * a1 * (C_geom_p * (n : ℝ) ^ (1 / p)) +
            C_dyad * (C_rad * sigma X μ n) * C_geom_s +
            ((p / Real.log 2) * (n : ℝ) ^ (1 / p)) * (C_dyad * c_back * (P_tot * a1)) := by
            have hqp_n : ∑ j ∈ Finset.range r, q_p ^ (j + 1) ≤ C_geom_p * (n : ℝ) ^ (1 / p) :=
              hsum_qp.trans (mul_le_mul_of_nonneg_left h2r_le hC_geom_p_pos.le)
            have hPa1 : a1 ≤ P_tot * a1 := le_mul_of_one_le_left ha1_nn hP_ge1
            have hnn_sig : 0 ≤ sigma X μ (2 ^ r) := sigma_nonneg X μ (2 ^ r)
            have hnn_sign : 0 ≤ sigma X μ n := sigma_nonneg X μ n
            gcongr
      _ = (C_dyad * C_geom_p + C_dyad * c_back * (p / Real.log 2)) *
            ((n : ℝ) ^ (1 / p) * P_tot * a1) + C_sig * sigma X μ n := by
            dsimp only [C_sig]; ring
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / p) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)
  have h1_term : a1 ≤ 1 * ((n : ℝ) ^ (1 / p) * P_tot * a1) := by
    have hnn_P : 0 ≤ P_tot := le_trans zero_le_one hP_ge1
    nlinarith [mul_le_mul_of_nonneg_right h1_le ha1_nn,
      mul_le_mul_of_nonneg_left hP_ge1 (mul_nonneg (zero_le_one.trans h1_le) ha1_nn)]
  have han_le : (∫ ω, |partialSum X n ω| ^ p ∂μ) ^ (1 / p) ≤
      C_lin * ((n : ℝ) ^ (1 / p) * P_tot * a1) + C_sig * sigma X μ n := by
    rw [pow_zero, add_comm] at hbin
    change (∫ ω, |partialSum X n ω| ^ p ∂μ) ^ (1 / p) ≤
      a1 + ∑ j ∈ Finset.range r, (∫ ω, |partialSum X (2 ^ (j + 1)) ω| ^ p ∂μ) ^ (1 / p) at hbin
    dsimp only [C_lin]
    linarith
  let A_lin : ℝ := (n : ℝ) ^ (1 / p) * P_tot * a1
  let B_sig : ℝ := sigma X μ n
  have hA_nn : 0 ≤ A_lin := by
    have := le_trans zero_le_one hP_ge1; dsimp only [A_lin]; positivity
  have hB_nn : 0 ≤ B_sig := sigma_nonneg X μ n
  have hC_lin_pos : 0 < C_lin := by dsimp only [C_lin]; positivity
  have hC_sig_pos : 0 < C_sig := by dsimp only [C_sig]; positivity
  have han_p : ∫ ω, |partialSum X n ω| ^ p ∂μ ≤
      (C_lin * A_lin + C_sig * B_sig) ^ p := by
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      han_le hp_pos.le
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    exact h1
  have hsum_pow : (C_lin * A_lin + C_sig * B_sig) ^ p ≤
      (2 : ℝ) ^ p * ((C_lin * A_lin) ^ p + (C_sig * B_sig) ^ p) := by
    have hmax : C_lin * A_lin + C_sig * B_sig ≤ 2 * max (C_lin * A_lin) (C_sig * B_sig) := by
      linarith [le_max_left (C_lin * A_lin) (C_sig * B_sig),
        le_max_right (C_lin * A_lin) (C_sig * B_sig)]
    calc
      (C_lin * A_lin + C_sig * B_sig) ^ p
          ≤ (2 * max (C_lin * A_lin) (C_sig * B_sig)) ^ p :=
            Real.rpow_le_rpow (by positivity) hmax hp_pos.le
      _ = (2 : ℝ) ^ p * (max (C_lin * A_lin) (C_sig * B_sig)) ^ p :=
            Real.mul_rpow (by norm_num) (le_max_of_le_left (by positivity))
      _ ≤ (2 : ℝ) ^ p * ((C_lin * A_lin) ^ p + (C_sig * B_sig) ^ p) := by
            gcongr
            rcases le_total (C_lin * A_lin) (C_sig * B_sig) with hle | hge
            · rw [max_eq_right hle]
              exact le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
            · rw [max_eq_left hge]
              exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  have hAp : (C_lin * A_lin) ^ p ≤
      max (C_lin ^ p) (C_sig ^ p) *
        ((n : ℝ) * Real.exp (p * (2 : ℝ) ^ (p - 2) *
          ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) *
          (∫ ω, |X 0 ω| ^ p ∂μ)) := by
    rw [Real.mul_rpow hC_lin_pos.le hA_nn]
    have hA_pow : A_lin ^ p ≤
        (n : ℝ) * Real.exp (p * (2 : ℝ) ^ (p - 2) *
          ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) *
          (∫ ω, |X 0 ω| ^ p ∂μ) := by
      dsimp only [A_lin]
      rw [Real.mul_rpow (by positivity) ha1_nn,
        Real.mul_rpow (by positivity) (le_trans zero_le_one hP_ge1),
        ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        ha1_pow]
      have hP_pow : P_tot ^ p ≤ Real.exp (p * (2 : ℝ) ^ (p - 2) *
          ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) := by
        calc
          P_tot ^ p ≤ (Real.exp ((2 : ℝ) ^ (p - 2) *
              ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p))) ^ p :=
                Real.rpow_le_rpow (le_trans zero_le_one hP_ge1) hP_exp hp_pos.le
          _ = Real.exp (p * (2 : ℝ) ^ (p - 2) *
              ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) := by
                rw [← Real.exp_mul]; congr 1; ring
      have hnn_int : 0 ≤ ∫ ω, |X 0 ω| ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hnn_n : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      gcongr
    have hnn_Ap : 0 ≤ A_lin ^ p := Real.rpow_nonneg hA_nn _
    exact (mul_le_mul_of_nonneg_left hA_pow (Real.rpow_nonneg hC_lin_pos.le _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn_Ap.trans hA_pow))
  have hBp : (C_sig * B_sig) ^ p ≤ max (C_lin ^ p) (C_sig ^ p) * sigma X μ n ^ p := by
    rw [Real.mul_rpow hC_sig_pos.le hB_nn]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hB_nn _)
  dsimp only [c₃]
  calc
    ∫ ω, |partialSum X n ω| ^ p ∂μ
        ≤ (C_lin * A_lin + C_sig * B_sig) ^ p := han_p
    _ ≤ (2 : ℝ) ^ p * ((C_lin * A_lin) ^ p + (C_sig * B_sig) ^ p) := hsum_pow
    _ ≤ (2 : ℝ) ^ p *
          (max (C_lin ^ p) (C_sig ^ p) *
            ((n : ℝ) * Real.exp (p * (2 : ℝ) ^ (p - 2) *
              ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) *
              (∫ ω, |X 0 ω| ^ p ∂μ)) +
            max (C_lin ^ p) (C_sig ^ p) * sigma X μ n ^ p) := by gcongr
    _ = (2 : ℝ) ^ p * max (C_lin ^ p) (C_sig ^ p) *
          ((n : ℝ) * Real.exp (p * (2 : ℝ) ^ (p - 2) *
            ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) *
            (∫ ω, |X 0 ω| ^ p ∂μ) + sigma X μ n ^ p) := by ring

private lemma abel_floor_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℕ → ℝ} (hf_nn : ∀ m : ℕ, 0 ≤ f m) (hf_anti : AntitoneOn f {m : ℕ | 1 ≤ m})
    (i₀ r : ℕ) (hi₀ : ∀ i : ℕ, i₀ ≤ i → 1 ≤ intPart (α * (i : ℝ)) - 1)
    (hr_up : ∀ i ∈ Finset.Icc i₀ r, intPart (α * (i : ℝ)) - 1 ≤ r) :
    α * ∑ i ∈ Finset.Icc i₀ r, f (intPart (α * (i : ℝ)) - 1) ≤
      2 * f 1 + ∑ s ∈ Finset.Icc 1 r, f s := by
  have hi₀_pos : 1 ≤ i₀ := by
    by_contra h0
    have h := hi₀ 0 (by omega)
    rw [intPart_def] at h; simp at h
  let k : ℕ → ℕ := fun i ↦ intPart (α * (i : ℝ)) - 1
  have hrep : ∀ m ∈ Finset.Icc 1 r,
      f m = f (r + 1) + ∑ s ∈ Finset.Ico m (r + 1), (f s - f (s + 1)) := by
    intro m hm
    have hmr : m ≤ r + 1 := Nat.le_succ_of_le (Finset.mem_Icc.mp hm).2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmr
    have htele_co : ∀ n : ℕ,
        f m = f (m + n) + ∑ s ∈ Finset.Ico m (m + n), (f s - f (s + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m n)]
        linarith
    rw [hd]; exact htele_co d
  have hcard_le : ∀ s ∈ Finset.Icc 1 r,
      α * (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ) ≤ (s : ℝ) + 2 := by
    intro s _
    set S := (Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)
    rcases S.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
    · let M := S.max' hne
      have hM_mem : M ∈ S := Finset.max'_mem S hne
      have hM_le_s : k M ≤ s := (Finset.mem_filter.mp hM_mem).2
      have hS_sub : S ⊆ Finset.Icc 1 M := fun i hi ↦
        Finset.mem_Icc.mpr ⟨by
          have hi_ge : i₀ ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
          omega,
          Finset.le_max' S i hi⟩
      have hcard : S.card ≤ M := (Finset.card_le_card hS_sub).trans (by rw [Nat.card_Icc]; omega)
      have hαM : α * (M : ℝ) < (s : ℝ) + 2 := by
        have h1 : intPart (α * (M : ℝ)) ≤ s + 1 := by dsimp only [k] at hM_le_s; omega
        have h2 : (intPart (α * (M : ℝ)) : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast h1
        have h3 : α * (M : ℝ) < (intPart (α * (M : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      have hcard_r : (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
      nlinarith
  have hcard_tot : α * ((Finset.Icc i₀ r).card : ℝ) ≤ (r : ℝ) + 2 := by
    by_cases hle : i₀ ≤ r
    · have h1 : (Finset.Icc i₀ r).card ≤ r := by rw [Nat.card_Icc]; omega
      have h1r : ((Finset.Icc i₀ r).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
      nlinarith
    · have hemp : Finset.Icc i₀ r = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
  have hsum_swap : ∑ i ∈ Finset.Icc i₀ r, f (k i) =
      f (r + 1) * ((Finset.Icc i₀ r).card : ℝ) +
        ∑ s ∈ Finset.Icc 1 r, (f s - f (s + 1)) *
          (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ) := by
    have h1 : ∑ i ∈ Finset.Icc i₀ r, f (k i) =
        ∑ i ∈ Finset.Icc i₀ r,
          (f (r + 1) + ∑ s ∈ Finset.Ico (k i) (r + 1), (f s - f (s + 1))) :=
      Finset.sum_congr rfl fun i hi ↦
        hrep (k i) (Finset.mem_Icc.mpr ⟨hi₀ i (Finset.mem_Icc.mp hi).1, hr_up i hi⟩)
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (f (r + 1))]
    congr 1
    have h2 : ∑ i ∈ Finset.Icc i₀ r, ∑ s ∈ Finset.Ico (k i) (r + 1), (f s - f (s + 1)) =
        ∑ i ∈ Finset.Icc i₀ r, ∑ s ∈ Finset.Icc 1 r,
          (if k i ≤ s then f s - f (s + 1) else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hki1 : 1 ≤ k i := hi₀ i (Finset.mem_Icc.mp hi).1
      rw [← Finset.sum_filter]
      congr 1; ext s; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htele_id : ∀ m : ℕ, f (m + 1) * ((m : ℝ) + 2) +
      ∑ s ∈ Finset.Icc 1 m, (f s - f (s + 1)) * ((s : ℝ) + 2) =
      2 * f 1 + ∑ s ∈ Finset.Icc 1 m, f s := by
    intro m
    induction m with
    | zero => simp; ring
    | succ m ihm =>
      simp only [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]; push_cast at ihm ⊢; linarith
  rw [hsum_swap, mul_add, Finset.mul_sum]
  have hterm1 : α * (f (r + 1) * ((Finset.Icc i₀ r).card : ℝ)) ≤ f (r + 1) * ((r : ℝ) + 2) := by
    have hnn := hf_nn (r + 1)
    calc
      α * (f (r + 1) * ((Finset.Icc i₀ r).card : ℝ))
          = f (r + 1) * (α * ((Finset.Icc i₀ r).card : ℝ)) := by ring
      _ ≤ f (r + 1) * ((r : ℝ) + 2) := mul_le_mul_of_nonneg_left hcard_tot hnn
  have hterm2 : ∑ s ∈ Finset.Icc 1 r,
      α * ((f s - f (s + 1)) * (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ)) ≤
      ∑ s ∈ Finset.Icc 1 r, (f s - f (s + 1)) * ((s : ℝ) + 2) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hdiff_nn : 0 ≤ f s - f (s + 1) :=
      sub_nonneg.mpr (hf_anti hs1 (by omega : 1 ≤ s + 1) (Nat.le_succ s))
    calc
      α * ((f s - f (s + 1)) * (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ))
          = (f s - f (s + 1)) *
              (α * (((Finset.Icc i₀ r).filter (fun i ↦ k i ≤ s)).card : ℝ)) := by ring
      _ ≤ (f s - f (s + 1)) * ((s : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left (hcard_le s hs) hdiff_nn
  linarith [htele_id r]

/-- Remark 3.4 (`\label{rem:for:lem:inq:4th:moment}` in `arXiv:2609.04638`):
For sufficiently small $\delta \in (0, 1)$ (specifically $\delta \in (0, 1/16]$, ensuring
$(2+\delta)^2 2^\delta < 5$), choosing $q_1(m) = m^{-\varepsilon / (2 + \delta)}$ with
$\varepsilon = 1/20$ in Lemma 3.3 yields a constant $c > 0$ such that for all $n \ge 1$,
$\mathbb{E}|S_n|^{2+\delta} \le c \bigl(n h_\delta(n) \mathbb{E}|X_0|^{2+\delta} +
\sigma_n^{2+\delta}\bigr)$. -/
theorem rem_for_lem_inq_4th_moment {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ_small : δ ≤ 1 / 16)
    (hXp : MemLp (X 0) (ENNReal.ofReal (2 + δ)) μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, |partialSum X n ω| ^ (2 + δ) ∂μ ≤
        c * ((n : ℝ) * hDelta X μ δ n * (∫ ω, |X 0 ω| ^ (2 + δ) ∂μ) +
          sigma X μ n ^ (2 + δ)) := by
  let p : ℝ := 2 + δ
  have hp2 : 2 < p := by dsimp only [p]; linarith
  have hp4 : p ≤ 4 := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  let ε : ℝ := 1 / 20
  have hε0 : 0 < ε := by norm_num
  have hε1 : ε < 1 := by norm_num
  let q₁ : ℕ → ℝ := fun m ↦ ((max m 1 : ℕ) : ℝ) ^ (-(ε / p))
  have hq₁_pos : ∀ m : ℕ, 1 ≤ m → 0 < q₁ m := fun _ _ ↦ by dsimp only [q₁]; positivity
  have hq₁_2i : ∀ i : ℕ, q₁ (2 ^ i) = (2 : ℝ) ^ (-((i : ℝ) * ε / p)) := by
    intro i
    dsimp only [q₁]
    rw [max_eq_left (Nat.one_le_pow i 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hq₁_growth : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) atTop atTop := by
    have hrew : (fun i : ℕ ↦ (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) =
        fun i : ℕ ↦ ((2 : ℝ) ^ ((1 - ε) / p)) ^ i := by
      ext i
      rw [hq₁_2i, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hrew]
    exact tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow (by norm_num) (by dsimp only [ε]; positivity))
  have hq₁_sum : Summable (fun i : ℕ ↦ q₁ (2 ^ (i + 1))) := by
    let r_q : ℝ := (2 : ℝ) ^ (-(ε / p))
    have hrq_pos : 0 < r_q := Real.rpow_pos_of_pos (by norm_num) _
    have hrq_lt1 : r_q < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
    have hrew : (fun i : ℕ ↦ q₁ (2 ^ (i + 1))) = fun i : ℕ ↦ r_q * r_q ^ i := by
      ext i
      rw [hq₁_2i]
      dsimp only [r_q]
      rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one hrq_pos.le hrq_lt1).mul_left r_q
  obtain ⟨c₃, hc₃_pos, hlem⟩ := lem_inq_4th_moment hX hp2 hp4 hXp hq₁_pos hq₁_growth hq₁_sum
  have hcoeff_le5 : p ^ 2 * (2 : ℝ) ^ (p - 2) / (1 - ε) ≤ 5 := by
    have h2δ : (2 : ℝ) ^ (p - 2) ≤ 17 / 16 := by
      rw [show p - 2 = δ by dsimp only [p]; ring]
      have h1 : (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_small
      have h2 : (2 : ℝ) ≤ (17 / 16 : ℝ) ^ (16 : ℕ) := by
        have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 16) 16
        linarith [show (1 : ℝ) + 1 / 16 = 17 / 16 by norm_num,
          show (1 : ℝ) + (16 : ℕ) * (1 / 16 : ℝ) = 2 by norm_num]
      have h3 : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 17 / 16 := by
        have hpow := Real.rpow_le_rpow (by norm_num) h2 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
        norm_num at hpow; exact hpow
      exact h1.trans h3
    have hp_sq : p ^ 2 ≤ (33 / 16 : ℝ) ^ 2 := by
      have : p ≤ 33 / 16 := by dsimp only [p]; linarith
      nlinarith
    have hmul : p ^ 2 * (2 : ℝ) ^ (p - 2) ≤ (33 / 16 : ℝ) ^ 2 * (17 / 16) :=
      mul_le_mul hp_sq h2δ (by positivity) (by positivity)
    have h1me : 1 - ε = 19 / 20 := by dsimp only [ε]; norm_num
    rw [h1me, div_le_iff₀ (by norm_num)]; linarith
  let α : ℝ := (1 - ε) / p
  have hα0 : 0 < α := by dsimp only [α, ε]; positivity
  have hα1 : α < 1 := by dsimp only [α, ε, p]; rw [div_lt_one (by linarith)]; linarith
  let i₀ : ℕ := Nat.ceil (2 / α) + 2
  have hi₀_bound : ∀ i : ℕ, i₀ ≤ i → 2 ≤ α * (i : ℝ) := by
    intro i hi
    have h1 : 2 / α ≤ (i : ℝ) :=
      (Nat.le_ceil (2 / α)).trans
        (by exact_mod_cast (by dsimp only [i₀] at hi; omega : Nat.ceil (2 / α) ≤ i))
    exact ((div_le_iff₀ hα0).mp h1).trans_eq (mul_comm _ _)
  have hgap_bound : ∀ i : ℕ, i₀ ≤ i → 2 ^ (intPart (α * (i : ℝ)) - 1) ≤ twoDDagger q₁ p i := by
    intro i hi
    have hαi : 2 ≤ α * (i : ℝ) := hi₀_bound i hi
    have hk_ge2 : 2 ≤ intPart (α * (i : ℝ)) := by
      have h1 : (2 : ℝ) < (intPart (α * (i : ℝ)) : ℝ) + 1 :=
        hαi.trans_lt (Nat.lt_floor_add_one _)
      have h2 : 2 < intPart (α * (i : ℝ)) + 1 := by exact_mod_cast h1
      omega
    have hprod_eq : (2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i) = (2 : ℝ) ^ (α * (i : ℝ)) := by
      rw [hq₁_2i, ← Real.rpow_add (by norm_num)]; congr 1; dsimp only [α]; ring
    have h2k_le : ((2 ^ intPart (α * (i : ℝ)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (α * (i : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
    have h2k_split : 2 ^ (intPart (α * (i : ℝ)) - 1) + 1 ≤ 2 ^ intPart (α * (i : ℝ)) := by
      have heq : intPart (α * (i : ℝ)) = (intPart (α * (i : ℝ)) - 1) + 1 :=
        (Nat.sub_add_cancel (by omega)).symm
      calc
        2 ^ (intPart (α * (i : ℝ)) - 1) + 1
            ≤ 2 ^ (intPart (α * (i : ℝ)) - 1) + 2 ^ (intPart (α * (i : ℝ)) - 1) :=
              Nat.add_le_add_left (Nat.one_le_pow _ 2 (by norm_num)) _
        _ = 2 ^ ((intPart (α * (i : ℝ)) - 1) + 1) := by rw [pow_succ', two_mul]
        _ = 2 ^ intPart (α * (i : ℝ)) := by rw [← heq]
    have h1 : ((2 ^ (intPart (α * (i : ℝ)) - 1) : ℕ) : ℝ) + 1 ≤
        (intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) : ℝ) + 1 := by
      rw [hprod_eq]
      have hcast : ((2 ^ (intPart (α * (i : ℝ)) - 1) : ℕ) : ℝ) + 1 ≤
          ((2 ^ intPart (α * (i : ℝ)) : ℕ) : ℝ) := by exact_mod_cast h2k_split
      exact hcast.trans (h2k_le.trans (Nat.lt_floor_add_one _).le)
    have h2 : 2 ^ (intPart (α * (i : ℝ)) - 1) < twoDDagger q₁ p i + 1 := by
      rw [twoDDagger_def]
      exact_mod_cast (by linarith : ((2 ^ (intPart (α * (i : ℝ)) - 1) : ℕ) : ℝ) <
        (intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) : ℝ) + 1)
    exact Nat.lt_succ_iff.mp h2
  let f : ℕ → ℝ := fun m ↦ rhoCoeff X μ (2 ^ m) ^ (2 / p)
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ Real.rpow_nonneg (rhoCoeff_nonneg X μ (2 ^ m)) _
  have hf_le1 : ∀ m : ℕ, f m ≤ 1 := fun m ↦
    Real.rpow_le_one (rhoCoeff_nonneg X μ (2 ^ m)) (rhoCoeff_le_one X μ (2 ^ m)) (by positivity)
  have hf_anti : AntitoneOn f {m : ℕ | 1 ≤ m} := fun m₁ _ m₂ _ hmn ↦
    Real.rpow_le_rpow (rhoCoeff_nonneg X μ (2 ^ m₂))
      (rhoCoeff_anti X μ (Nat.pow_le_pow_right (by norm_num) hmn)) (by positivity)
  let C_exp : ℝ := Real.exp (p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + 2 / α))
  have hC_exp_ge1 : 1 ≤ C_exp := by
    dsimp only [C_exp]; rw [Real.one_le_exp_iff]; positivity
  let c : ℝ := c₃ * C_exp
  have hc_pos : 0 < c := mul_pos hc₃_pos (lt_of_lt_of_le zero_lt_one hC_exp_ge1)
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  set r : ℕ := intPart (log2 (n : ℝ))
  have hsum_bound : p * (2 : ℝ) ^ (p - 2) *
      ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
      p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + 2 / α) +
        5 * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / p) := by
    have hsplit_sum : ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
        (i₀ : ℝ) + ∑ i ∈ Finset.Icc i₀ r, f (intPart (α * (i : ℝ)) - 1) := by
      have hsub : Finset.Icc 1 r ⊆ Finset.Ico 1 i₀ ∪ Finset.Icc i₀ r := by
        intro i hi; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hi ⊢; omega
      have hdisj : Disjoint (Finset.Ico 1 i₀) (Finset.Icc i₀ r) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
      have h1 : ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
          ∑ i ∈ Finset.Ico 1 i₀, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) +
            ∑ i ∈ Finset.Icc i₀ r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
          Real.rpow_nonneg (rhoCoeff_nonneg X μ _) _).trans_eq (Finset.sum_union hdisj)
      have hhead :
          ∑ i ∈ Finset.Ico 1 i₀, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤ (i₀ : ℝ) := by
        have hle : ∑ i ∈ Finset.Ico 1 i₀, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
            ∑ _i ∈ Finset.Ico 1 i₀, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Real.rpow_le_one
            (rhoCoeff_nonneg X μ _) (rhoCoeff_le_one X μ _) (by positivity)
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hle
        have hcard : ((i₀ - 1 : ℕ) : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast (by omega : i₀ - 1 ≤ i₀)
        linarith
      have htail : ∑ i ∈ Finset.Icc i₀ r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
          ∑ i ∈ Finset.Icc i₀ r, f (intPart (α * (i : ℝ)) - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact Real.rpow_le_rpow (rhoCoeff_nonneg X μ _)
          (rhoCoeff_anti X μ (hgap_bound i (Finset.mem_Icc.mp hi).1)) (by positivity)
      linarith
    have habel := abel_floor_sum_le hα0 hα1 hf_nn hf_anti i₀ r
      (fun i hi ↦ by
        have hαi := hi₀_bound i hi
        have hk2 : 2 ≤ intPart (α * (i : ℝ)) := by
          have h1 : (2 : ℝ) < (intPart (α * (i : ℝ)) : ℝ) + 1 :=
            hαi.trans_lt (Nat.lt_floor_add_one _)
          have h2 : 2 < intPart (α * (i : ℝ)) + 1 := by exact_mod_cast h1
          omega
        omega)
      (fun i hi ↦ by
        have hir : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        have hfl : (intPart (α * (i : ℝ)) : ℝ) ≤ α * (i : ℝ) := Nat.floor_le (by positivity)
        have hlt : (intPart (α * (i : ℝ)) : ℝ) < (r : ℝ) + 1 := by nlinarith
        have hnat : intPart (α * (i : ℝ)) < r + 1 := by exact_mod_cast hlt
        omega)
    have habel' : ∑ i ∈ Finset.Icc i₀ r, f (intPart (α * (i : ℝ)) - 1) ≤
        2 / α + α⁻¹ * ∑ s ∈ Finset.Icc 1 r, f s := by
      have hf1 : f 1 ≤ 1 := hf_le1 1
      have h1 : ∑ i ∈ Finset.Icc i₀ r, f (intPart (α * (i : ℝ)) - 1) ≤
          (2 * f 1 + ∑ s ∈ Finset.Icc 1 r, f s) / α := (le_div_iff₀' hα0).mpr habel
      calc
        ∑ i ∈ Finset.Icc i₀ r, f (intPart (α * (i : ℝ)) - 1)
            ≤ (2 * 1 + ∑ s ∈ Finset.Icc 1 r, f s) / α :=
              h1.trans (div_le_div_of_nonneg_right (by linarith) hα0.le)
        _ = 2 / α + α⁻¹ * ∑ s ∈ Finset.Icc 1 r, f s := by ring
    have hcoeff_eq : p * (2 : ℝ) ^ (p - 2) * α⁻¹ = p ^ 2 * (2 : ℝ) ^ (p - 2) / (1 - ε) := by
      dsimp only [α]; field_simp [(by linarith : 1 - ε ≠ 0), hp_pos.ne']
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 r, f s := Finset.sum_nonneg fun s _ ↦ hf_nn s
    have hpre_nn : 0 ≤ p * (2 : ℝ) ^ (p - 2) := by positivity
    have hcomb : ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p) ≤
        (i₀ : ℝ) + (2 / α + α⁻¹ * ∑ s ∈ Finset.Icc 1 r, f s) := by linarith
    calc
      p * (2 : ℝ) ^ (p - 2) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)
          ≤ p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + (2 / α + α⁻¹ * ∑ s ∈ Finset.Icc 1 r, f s)) :=
              mul_le_mul_of_nonneg_left hcomb hpre_nn
      _ = p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + 2 / α) +
            (p * (2 : ℝ) ^ (p - 2) * α⁻¹) * ∑ s ∈ Finset.Icc 1 r, f s := by ring
      _ ≤ p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + 2 / α) + 5 * ∑ s ∈ Finset.Icc 1 r, f s := by
            rw [hcoeff_eq]; gcongr
  have hexp_le : Real.exp (p * (2 : ℝ) ^ (p - 2) *
      ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p)) ≤
      C_exp * hDelta X μ δ n := by
    calc
      Real.exp (p * (2 : ℝ) ^ (p - 2) *
          ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDDagger q₁ p i) ^ (2 / p))
          ≤ Real.exp (p * (2 : ℝ) ^ (p - 2) * ((i₀ : ℝ) + 2 / α) +
              5 * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ (2 / p)) :=
            Real.exp_le_exp.mpr hsum_bound
      _ = C_exp * hDelta X μ δ n := by rw [Real.exp_add, hDelta_def]
  have h1 := hlem n hn
  have hnn_int : 0 ≤ ∫ ω, |X 0 ω| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hnn_n : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn_sig : 0 ≤ sigma X μ n ^ p := Real.rpow_nonneg (sigma_nonneg X μ n) _
  dsimp only [c, p] at h1 hexp_le ⊢
  calc
    ∫ ω, |partialSum X n ω| ^ (2 + δ) ∂μ
        ≤ c₃ * ((n : ℝ) * Real.exp ((2 + δ) * (2 : ℝ) ^ (2 + δ - 2) *
            ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
              rhoCoeff X μ (twoDDagger q₁ (2 + δ) i) ^ (2 / (2 + δ))) *
            (∫ ω, |X 0 ω| ^ (2 + δ) ∂μ) + sigma X μ n ^ (2 + δ)) := h1
    _ ≤ c₃ * ((n : ℝ) * (C_exp * hDelta X μ δ n) * (∫ ω, |X 0 ω| ^ (2 + δ) ∂μ) +
          C_exp * sigma X μ n ^ (2 + δ)) := by
          have : sigma X μ n ^ (2 + δ) ≤ C_exp * sigma X μ n ^ (2 + δ) :=
            le_mul_of_one_le_left hnn_sig hC_exp_ge1
          gcongr
    _ = c₃ * C_exp * ((n : ℝ) * hDelta X μ δ n * (∫ ω, |X 0 ω| ^ (2 + δ) ∂μ) +
          sigma X μ n ^ (2 + δ)) := by ring

end DyadicFourthMoment

end Papers.arxiv_2609_04638
