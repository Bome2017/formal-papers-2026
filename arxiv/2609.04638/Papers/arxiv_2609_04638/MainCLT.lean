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

public import Papers.arxiv_2609_04638.TruncationUpperBound
public import Papers.arxiv_2609_04638.TruncationMoments
public import Papers.arxiv_2609_04638.SummableRhoCLT
public import Papers.arxiv_2609_04638.VarianceBounds
public import Papers.arxiv_2609_04638.LogBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Main Central Limit Theorem under $\rho$-Mixing (`arXiv:2609.04638`)

This module proves the main central limit theorem (`thm_main1`) and
establishes the asymptotic growth bounds for the truncation threshold `truncArg` used in the
corollaries of Muneya Matsui, *"Can we further improve the central limit theorem for stationary
$\rho$-mixing sequences $?$"*, `arXiv:2609.04638v1`, under the standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section MainCLTHelpers

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    rw [inv_inv] at h
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at hlog

private lemma std_add_le_main {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt Var[fun ω ↦ f ω + g ω; μ] ≤ Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ] := by
  change Real.sqrt Var[f + g; μ] ≤ _
  have hcov : cov[f, g; μ] ≤ Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by
    have h1 := (le_abs_self _).trans (abs_cov_le_rhoMixing_mul_sqrt_var (mA := ⊤) (mB := ⊤)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hf hg)
    have hrho := rhoMixing_le_one (⊤ : MeasurableSpace Ω) ⊤ μ
    calc
      cov[f, g; μ] ≤ rhoMixing (⊤ : MeasurableSpace Ω) ⊤ μ *
          Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := h1
      _ ≤ 1 * Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by gcongr
      _ = Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by rw [one_mul]
  have hsq : Var[f + g; μ] ≤ (Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ]) ^ 2 := by
    rw [variance_add hf hg, add_sq, Real.sq_sqrt (variance_nonneg _ μ),
      Real.sq_sqrt (variance_nonneg _ μ)]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma sigma_one_le_two_rpow_norm_of_truncRight_half {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {B δ' : ℝ} (hB : 0 ≤ B) (hδ' : 0 < δ')
    (hR1 : sigma (truncProcRight X μ B) μ 1 ≤ (1 / 2) * sigma X μ 1) :
    sigma X μ 1 ≤
      2 * (∫ ω, |truncProcLeft X μ B 0 ω| ^ (2 + δ') ∂μ) ^ (1 / (2 + δ')) := by
  let Y : ℤ → Ω → ℝ := truncProcLeft X μ B
  let Z : ℤ → Ω → ℝ := truncProcRight X μ B
  have hY_meas := truncProcLeft_measurable hX B
  have hY_stat := truncProcLeft_stationary hX B
  have hY_mean := truncProcLeft_mean_zero hX B
  have hZ_meas := truncProcRight_measurable hX B
  have hZ_stat := truncProcRight_stationary hX B
  have hZ_mem2 := truncProcRight_memLp_two hX B
  have hY_mem2 : MemLp (Y 0) 2 μ := truncProcLeft_memLp hX hB 2
  have hYm := memLp_shiftedPartialSum hY_meas hY_stat hY_mem2 0 1
  have hZm := memLp_shiftedPartialSum hZ_meas hZ_stat hZ_mem2 0 1
  have hsplit1 : partialSum X 1 = fun ω ↦ partialSum Y 1 ω + partialSum Z 1 ω := by
    ext ω; exact (partialSum_trunc_add hX B 1 ω).symm
  have htri1 : sigma X μ 1 ≤ sigma Y μ 1 + sigma Z μ 1 := by
    simp only [sigma_def, partialSumStd_def, hsplit1]
    exact std_add_le_main hYm hZm
  have hsigY_ge : (1 / 2) * sigma X μ 1 ≤ sigma Y μ 1 := by linarith
  have hsigY_eq : sigma Y μ 1 = (∫ ω, |Y 0 ω| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have hsq := (expect_sq_eq_sq_sigma_one_of_stat hY_meas hY_stat hY_mean hY_mem2).symm
    have hpow : (fun ω ↦ Y 0 ω ^ 2) = fun ω ↦ |Y 0 ω| ^ (2 : ℝ) := by
      ext ω; rw [Real.rpow_two, sq_abs]
    rw [hpow] at hsq
    rw [← Real.sqrt_sq (sigma_nonneg Y μ 1), ← hsq, Real.sqrt_eq_rpow]
  have hp_pos : 0 < 2 + δ' := by linarith
  have hY_memp : MemLp (Y 0) (ENNReal.ofReal (2 + δ')) μ := truncProcLeft_memLp hX hB _
  have h2_to_lp : (∫ ω, |Y 0 ω| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (eLpNorm (Y 0) 2 μ).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hY_mem2.aestronglyMeasurable,
      ← ENNReal.toReal_rpow, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    congr 1
    have hmeas : Measurable (fun ω ↦ |Y 0 ω| ^ (2 : ℝ)) := (hY_meas 0).norm.pow_const 2
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hmeas.aestronglyMeasurable]
    refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  have hp_to_lp : (∫ ω, |Y 0 ω| ^ (2 + δ') ∂μ) ^ (1 / (2 + δ')) =
      (eLpNorm (Y 0) (ENNReal.ofReal (2 + δ')) μ).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hY_memp.aestronglyMeasurable,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp_pos.le]
    congr 1
    have hmeas : Measurable (fun ω ↦ |Y 0 ω| ^ (2 + δ')) := (hY_meas 0).norm.pow_const _
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hmeas.aestronglyMeasurable]
    refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hle_exp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ') := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hnorm_le : (∫ ω, |Y 0 ω| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫ ω, |Y 0 ω| ^ (2 + δ') ∂μ) ^ (1 / (2 + δ')) := by
    rw [h2_to_lp, hp_to_lp]
    exact ENNReal.toReal_mono hY_memp.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hle_exp)
  linarith [hsigY_ge, hsigY_eq, hnorm_le]

private lemma small_M_init_truncRight_half {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (N₁ : ℕ) :
    ∃ M_init : ℝ, 1 ≤ M_init ∧ ∀ m : ℕ, 1 ≤ m → m ≤ max N₁ 1 →
      sigma (truncProcRight X μ M_init) μ m ≤ (1 / 2) * sigma X μ m := by
  let K_m : ℕ := max N₁ 1
  have hK_pos : 1 ≤ K_m := le_max_right N₁ 1
  let c_min : ℝ := (Finset.Icc 1 K_m).inf' (Finset.nonempty_Icc.mpr hK_pos)
    fun m ↦ sigma X μ m / (m : ℝ)
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    exact div_pos (hX.sigma_pos hm1) (Nat.cast_pos.mpr hm1)
  have hc_min_le : ∀ m : ℕ, 1 ≤ m → m ≤ K_m → (m : ℝ) * c_min ≤ sigma X μ m := by
    intro m hm1 hmK
    have hinf := Finset.inf'_le (fun k ↦ sigma X μ k / (k : ℝ)) (Finset.mem_Icc.mpr ⟨hm1, hmK⟩)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    exact (mul_le_mul_of_nonneg_left hinf hm_pos.le).trans_eq (mul_div_cancel₀ _ hm_pos.ne')
  have hX2_int : Integrable (fun ω ↦ X 0 ω ^ 2 * (1 : ℝ)) μ := by
    simpa using (memLp_two_iff_integrable_sq (hX.measurable 0).aestronglyMeasurable).mp hX.memLp_two
  have htend := tendsto_tail_weighted_integral_zero hX (g := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) hX2_int
  let η : ℝ := (c_min / 2) ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos (by positivity)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 η hη_pos)
  let M_init : ℝ := max M₀ 1
  have hM_ge1 : 1 ≤ M_init := le_max_right M₀ 1
  have hR_sq : ∫ ω, truncProcRight X μ M_init 0 ω ^ 2 ∂μ ≤ η := by
    have hsq := truncProcRight_sq_integral_le hX (g := fun _ ↦ (1 : ℝ))
      (fun _ _ _ _ _ ↦ le_rfl) hX2_int (by linarith) one_pos
    have hlt : ∫ ω, X 0 ω ^ 2 * 1 * (if M_init < |X 0 ω| then (1 : ℝ) else 0) ∂μ ≤ η :=
      (hM₀ M_init (le_max_left M₀ 1)).le
    rw [inv_one, one_mul] at hsq
    exact hsq.trans hlt
  let Z : ℤ → Ω → ℝ := truncProcRight X μ M_init
  have hZ_meas := truncProcRight_measurable hX M_init
  have hZ_stat := truncProcRight_stationary hX M_init
  have hZ_mean := truncProcRight_mean_zero hX M_init
  have hZ_mem2 := truncProcRight_memLp_two hX M_init
  have hZ1_le : sigma Z μ 1 ≤ c_min / 2 := by
    have h1 := expect_sq_eq_sq_sigma_one_of_stat hZ_meas hZ_stat hZ_mean hZ_mem2
    have hsq : sigma Z μ 1 ^ 2 ≤ (c_min / 2) ^ 2 := h1.symm.trans_le hR_sq
    exact (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (sigma_nonneg Z μ 1)) |>.trans_eq
      (Real.sqrt_sq (by positivity))
  have hZ_lin : ∀ m : ℕ, sigma Z μ m ≤ (m : ℝ) * sigma Z μ 1 := by
    intro m
    induction m with
    | zero => simp [sigma_zero]
    | succ s ihs =>
      have hadd := partialSumStd_add_le hZ_meas hZ_stat hZ_mem2 s 1
      simp only [sigma_def] at ihs ⊢
      push_cast; linarith
  refine ⟨M_init, hM_ge1, fun m hm1 hmK ↦ ?_⟩
  calc
    sigma Z μ m ≤ (m : ℝ) * sigma Z μ 1 := hZ_lin m
    _ ≤ (m : ℝ) * (c_min / 2) := mul_le_mul_of_nonneg_left hZ1_le (Nat.cast_nonneg m)
    _ = (1 / 2) * ((m : ℝ) * c_min) := by ring
    _ ≤ (1 / 2) * sigma X μ m := mul_le_mul_of_nonneg_left (hc_min_le m hm1 hmK) (by norm_num)

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1mx_pos : 0 < 1 - x := by linarith
  have hpoly : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := (Real.add_one_le_exp _).trans_eq' (add_comm _ _)
  have hmul : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp h1mx_pos.le)
  have hexp_neg : Real.exp (-(2 * x)) ≤ 1 - x := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_neg
  rw [Real.log_exp] at hlog
  linarith

private lemma neg_log_one_sub_ge_self {x : ℝ} (hx1 : x < 1) : x ≤ -Real.log (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := (Real.add_one_le_exp (-x)).trans_eq' (by ring)
  have hlog := Real.log_le_log (by linarith) h1
  rw [Real.log_exp] at hlog
  linarith

private lemma hD_rpow_neg_half_eq {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ellUnder : ℕ → ℝ) (k₀ n : ℕ) :
    Real.exp (∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
      Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) =
      hD X μ ellUnder k₀ n ^ (-(1 / 2 : ℝ)) := by
  rw [hD_def, ← Real.exp_mul]
  congr 1; ring

private lemma qZero_pos_of_anti_sv {q₀ : ℕ → ℝ} (hq₀_anti : AntitoneOn q₀ {n : ℕ | 1 ≤ n})
    (hq₀_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₀ ⌊x⌋₊)) :
    ∀ n : ℕ, 1 ≤ n → 0 < q₀ n := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hq₀_sv.eventually_pos
  intro n hn
  let m : ℕ := max n (Nat.ceil (max X₀ 1) + 1)
  have hm_ge1 : 1 ≤ m := le_trans hn (le_max_left _ _)
  have hm_ge_X₀ : X₀ ≤ (m : ℝ) := by
    have h1 : X₀ ≤ max X₀ 1 := le_max_left _ _
    have h2 : max X₀ 1 ≤ (Nat.ceil (max X₀ 1) + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (max X₀ 1)]
    exact h1.trans (h2.trans (by exact_mod_cast le_max_right n _))
  have hqm_pos : 0 < q₀ m := by
    simpa only [Nat.floor_natCast] using hX₀ (m : ℝ) hm_ge_X₀
  exact hqm_pos.trans_le (hq₀_anti hn hm_ge1 (le_max_left _ _))

/-- Sub-polynomial Cesàro exponential bound: if $a_i \ge 0$ and $a_i \to 0$, then for every
$C \ge 0$ and $\eta > 0$, $\exp\bigl(C \sum_{i=1}^{[\log_2 n]} a_i\bigr) \le n^\eta$ for all
sufficiently large $n$. -/
lemma cesaro_exp_eventually_le_rpow {a : ℕ → ℝ} (ha_nn : ∀ i : ℕ, 0 ≤ a i)
    (ha_lim : Tendsto a atTop (𝓝 0)) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (C * ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), a i) ≤ (n : ℝ) ^ η := by
  have htend := tendsto_cesaro_zero ha_nn ha_lim
  let eps_c : ℝ := η / (2 * (C + 1))
  have heps_pos : 0 < eps_c := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 eps_c heps_pos)
  let C₀ : ℝ := ∑ i ∈ Finset.Icc 1 R₀, a i
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦ ha_nn i
  have hsum_all : ∀ r : ℕ, ∑ i ∈ Finset.Icc 1 r, a i ≤ C₀ + eps_c * (r : ℝ) := by
    intro r
    rcases le_or_gt r R₀ with hle | hgt
    · have h1 : ∑ i ∈ Finset.Icc 1 r, a i ≤ C₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle) fun _ _ _ ↦ ha_nn _
      have h2 : 0 ≤ eps_c * (r : ℝ) := by positivity
      linarith
    · have h1 := hR₀ r hgt.le
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : ∑ i ∈ Finset.Icc 1 r, a i ≤ eps_c * (r : ℝ) := (div_le_iff₀ hr_pos).mp h1.le
      linarith
  have h2Ceps : 2 * C * eps_c < η := by
    dsimp only [eps_c]
    have hC1 : 0 < C + 1 := by linarith
    have heq : 2 * C * (η / (2 * (C + 1))) = η * (C / (C + 1)) := by
      field_simp [hC1.ne']
    rw [heq]
    have hlt1 : C / (C + 1) < 1 := (div_lt_one hC1).mpr (by linarith)
    nlinarith
  let η_slack : ℝ := η - 2 * C * eps_c
  have hslack_pos : 0 < η_slack := by dsimp only [η_slack]; linarith
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop (C * C₀ / η_slack)]
    with n hn2 hlog_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr_le : (intPart (log2 (n : ℝ)) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hfl : (intPart (log2 (n : ℝ)) : ℝ) ≤ log2 (n : ℝ) :=
      Nat.floor_le (log2_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    have hlog2_le : log2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      rw [log2_eq_log_div, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [half_le_log_two]
    exact hfl.trans hlog2_le
  have hslack_mul : C * C₀ ≤ η_slack * Real.log (n : ℝ) :=
    (div_le_iff₀' hslack_pos).mp hlog_ge
  have hexp_le : C * ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), a i ≤ η * Real.log (n : ℝ) := by
    have h1 := hsum_all (intPart (log2 (n : ℝ)))
    have h2 : ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), a i ≤
        C₀ + 2 * eps_c * Real.log (n : ℝ) := by
      nlinarith
    have h3 : C * ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), a i ≤
        C * C₀ + (2 * C * eps_c) * Real.log (n : ℝ) := by
      nlinarith
    dsimp only [η_slack] at hslack_mul
    linarith
  calc
    Real.exp (C * ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), a i)
        ≤ Real.exp (η * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
    _ = (n : ℝ) ^ η := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

private lemma hD_log_le_const_add_eight_sum {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IbragimovCondition X μ) {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    {q₀ : ℕ → ℝ} (hq₀_pos : ∀ n : ℕ, 1 ≤ n → 0 < q₀ n)
    (hq₀_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₀ ⌊x⌋₊))
    {k₀ : ℕ}
    (hrho_lt1 : ∀ k : ℕ, k₀ ≤ k →
      rhoCoeff X μ (twoStar (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k) < 1) :
    ∃ C_hD : ℝ, 0 ≤ C_hD ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (hD X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ n) ≤
        C_hD + 8 * ∑ s ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (2 ^ s) := by
  let ellUnder : ℕ → ℝ := underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)
  have hstar_half := twoStar_eventually_ge_rpow_one_sub hX hc₂ hε₁1 hε₂1 hq₀_pos hq₀_sv
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have hstar_top : Tendsto (fun i : ℕ ↦ twoStar ellUnder i) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := eventually_atTop.mp hstar_half
    refine ⟨max K (2 * b + 2), fun i hi ↦ ?_⟩
    have hiK : K ≤ i := (le_max_left _ _).trans hi
    have hib : b ≤ intPart ((1 - 1 / 2 : ℝ) * (i : ℝ)) := by
      rw [intPart_def, Nat.le_floor_iff (by positivity)]
      have : (2 * b + 2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_max_right K _).trans hi
      linarith
    exact (hib.trans Nat.lt_two_pow_self.le).trans (hK i hiK)
  have hrho_half : ∀ᶠ i : ℕ in atTop, rhoCoeff X μ (twoStar ellUnder i) ≤ 1 / 2 := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_order.mp hX.rho_tendsto_zero).2 (1 / 2) (by norm_num))
    filter_upwards [hstar_top.eventually_ge_atTop K] with i hi
    exact (hK _ hi).le
  obtain ⟨k_star, hk_star⟩ := eventually_atTop.mp hstar_half
  obtain ⟨k_rho, hk_rho⟩ := eventually_atTop.mp hrho_half
  let k₁ : ℕ := max (max k₀ k_star) (max k_rho 2)
  have hk₀_k₁ : k₀ ≤ k₁ := (le_max_left _ _).trans (le_max_left _ _)
  let C_head : ℝ := 2 * ∑ i ∈ Finset.Icc k₀ (k₁ - 1),
    (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))
  have hC_head_nn : 0 ≤ C_head := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi ↦ by
    have hlt := hrho_lt1 i (Finset.mem_Icc.mp hi).1
    have hnn := rhoCoeff_nonneg X μ (twoStar ellUnder i)
    linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - rhoCoeff X μ (twoStar ellUnder i))
      (by linarith)])
  refine ⟨C_head + 8, by positivity, fun n _hn ↦ ?_⟩
  set r : ℕ := intPart (log2 (n : ℝ))
  have hlog_eq : Real.log (hD X μ ellUnder k₀ n) =
      2 * ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := by
    rw [hD_def, Real.log_exp, Finset.sum_neg_distrib]; ring
  have hsub : Finset.Icc k₀ r ⊆ Finset.Icc k₀ (k₁ - 1) ∪ Finset.Icc k₁ r := fun i hi ↦ by
    simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢; omega
  have hdisj : Disjoint (Finset.Icc k₀ (k₁ - 1)) (Finset.Icc k₁ r) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsplit : ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) ≤
      ∑ i ∈ Finset.Icc k₀ (k₁ - 1), (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) +
        ∑ i ∈ Finset.Icc k₁ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i ↦ -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) hsub fun i _ _ ↦ by
      have hk : k₀ ≤ i := by
        by_contra hlt
        simp only [Finset.mem_union, Finset.mem_Icc] at *
        omega
      have hlt1 : rhoCoeff X μ (twoStar ellUnder i) < 1 := hrho_lt1 i hk
      have hnn := rhoCoeff_nonneg X μ (twoStar ellUnder i)
      exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
    exact h1.trans_eq (Finset.sum_union hdisj)
  have htail_log : ∑ i ∈ Finset.Icc k₁ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) ≤
      2 * ∑ i ∈ Finset.Icc k₁ r, rhoCoeff X μ (2 ^ intPart ((1 / 2 : ℝ) * (i : ℝ))) := by
    calc
      ∑ i ∈ Finset.Icc k₁ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))
          ≤ ∑ i ∈ Finset.Icc k₁ r, (2 * rhoCoeff X μ (twoStar ellUnder i)) := by
            refine Finset.sum_le_sum fun i hi ↦ neg_log_one_sub_le_two_mul
              (rhoCoeff_nonneg X μ _) (hk_rho i ((le_max_left k_rho 2).trans
                ((le_max_right _ _).trans (Finset.mem_Icc.mp hi).1)))
      _ = 2 * ∑ i ∈ Finset.Icc k₁ r, rhoCoeff X μ (twoStar ellUnder i) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ i ∈ Finset.Icc k₁ r, rhoCoeff X μ (2 ^ intPart ((1 / 2 : ℝ) * (i : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by norm_num)
            have hik : k_star ≤ i :=
              (le_max_right k₀ k_star).trans ((le_max_left _ _).trans (Finset.mem_Icc.mp hi).1)
            have hpow_le := hk_star i hik
            rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hpow_le
            exact rhoCoeff_anti X μ hpow_le
  have habel := abel_floor_sum_le_simple (α := 1 / 2) (by norm_num) (by norm_num)
    (f := fun s ↦ rhoCoeff X μ (2 ^ s)) (fun s ↦ rhoCoeff_nonneg X μ (2 ^ s))
    (fun _ _ _ _ hij ↦ rhoCoeff_anti X μ (Nat.pow_le_pow_right (by norm_num) hij)) k₁ r
    (fun i hi ↦ by
      rw [intPart_def, Nat.le_floor_iff (by positivity)]
      have hi2 : (2 : ℝ) ≤ (i : ℝ) := by
        exact_mod_cast (le_max_right k_rho 2).trans
          ((le_max_right _ _).trans (Finset.mem_Icc.mp hi).1)
      linarith)
    (fun i hi ↦ by
      rw [intPart_def]
      exact Nat.floor_le_of_le (by
        have hir : (i : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2
        linarith))
  have hrho1 : rhoCoeff X μ (2 ^ 1) ≤ 1 := rhoCoeff_le_one X μ (2 ^ 1)
  have habel4 : 4 * ∑ i ∈ Finset.Icc k₁ r, rhoCoeff X μ (2 ^ intPart ((1 / 2 : ℝ) * (i : ℝ))) ≤
      8 + 8 * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) := by
    calc
      4 * ∑ i ∈ Finset.Icc k₁ r, rhoCoeff X μ (2 ^ intPart ((1 / 2 : ℝ) * (i : ℝ)))
          = 8 * ((1 / 2 : ℝ) *
              ∑ i ∈ Finset.Icc k₁ r, rhoCoeff X μ (2 ^ intPart ((1 / 2 : ℝ) * (i : ℝ)))) := by
            ring
      _ ≤ 8 * (rhoCoeff X μ (2 ^ 1) + ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s)) :=
            mul_le_mul_of_nonneg_left habel (by norm_num)
      _ ≤ 8 * (1 + ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s)) := by gcongr
      _ = 8 + 8 * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) := by ring
  rw [hlog_eq]
  dsimp only [C_head] at hsplit ⊢
  linarith [hsplit, htail_log, habel4]

private lemma not_summable_tendsto_sum_Icc {a : ℕ → ℝ} (ha_nn : ∀ i : ℕ, 0 ≤ a i)
    (hnsum : ¬ Summable a) :
    Tendsto (fun r : ℕ ↦ ∑ s ∈ Finset.Icc 1 r, a s) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  by_contra hnot
  push Not at hnot
  have hbd : ∀ n : ℕ, ∑ s ∈ Finset.range n, a s ≤ a 0 + max B 0 := by
    intro n
    have hsplit : ∑ s ∈ Finset.range n, a s ≤ a 0 + ∑ s ∈ Finset.Icc 1 n, a s := by
      have hsub : Finset.range n ⊆ insert 0 (Finset.Icc 1 n) := fun s hs ↦ by
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hs ⊢; omega
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := a) hsub fun _ _ _ ↦ ha_nn _
      rwa [Finset.sum_insert (by simp)] at h1
    rcases le_or_gt n 0 with hn0 | hn_pos
    · have : n = 0 := by omega
      subst this; simp; linarith [ha_nn 0, le_max_right B 0]
    · obtain ⟨m, hm, hlt⟩ := hnot n
      have hmono : ∑ s ∈ Finset.Icc 1 n, a s ≤ ∑ s ∈ Finset.Icc 1 m, a s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm) fun _ _ _ ↦ ha_nn _
      linarith [le_max_left B 0]
  exact hnsum (summable_of_sum_range_le ha_nn hbd)

/-- Truncation threshold $n^{1/2}(h_\delta(n) h_d^{(2+\delta)/4}(n))^{-1/\delta}$ appearing in
`\label{thm:main1}`. -/
@[expose] noncomputable def truncArg {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ellUnder : ℕ → ℝ) (k₀ : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / 2 : ℝ) *
    (hDelta X μ δ n * hD X μ ellUnder k₀ n ^ ((2 + δ) / 4)) ^ (-(1 / δ))

/-- Definitional equality for `truncArg`. -/
lemma truncArg_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ellUnder : ℕ → ℝ) (k₀ : ℕ) (δ : ℝ) (n : ℕ) :
    truncArg X μ ellUnder k₀ δ n =
      (n : ℝ) ^ (1 / 2 : ℝ) *
        (hDelta X μ δ n * hD X μ ellUnder k₀ n ^ ((2 + δ) / 4)) ^ (-(1 / δ)) := rfl

/-- Positivity of `truncArg` for all $n \ge 1$. -/
lemma truncArg_pos {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ellUnder : ℕ → ℝ) (k₀ : ℕ) (δ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < truncArg X μ ellUnder k₀ δ n := by
  dsimp only [truncArg]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 0 < hDelta X μ δ n := by rw [hDelta_def]; exact Real.exp_pos _
  have h2 : 0 < hD X μ ellUnder k₀ n := by rw [hD_def]; exact Real.exp_pos _
  positivity

/-- Logarithmic decomposition of `truncArg` for $n \ge 1$. -/
lemma log_truncArg_eq {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ellUnder : ℕ → ℝ) (k₀ : ℕ) (δ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (truncArg X μ ellUnder k₀ δ n) =
      (1 / 2 : ℝ) * Real.log (n : ℝ) -
        (1 / δ) * Real.log (hDelta X μ δ n) -
        ((2 + δ) / (4 * δ)) * Real.log (hD X μ ellUnder k₀ n) := by
  dsimp only [truncArg]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : 0 < hDelta X μ δ n := by rw [hDelta_def]; exact Real.exp_pos _
  have hD_pos : 0 < hD X μ ellUnder k₀ n := by rw [hD_def]; exact Real.exp_pos _
  have hprod_pos : 0 < hDelta X μ δ n * hD X μ ellUnder k₀ n ^ ((2 + δ) / 4) := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn_pos,
    Real.log_rpow hprod_pos, Real.log_mul hd_pos.ne' (Real.rpow_pos_of_pos hD_pos _).ne',
    Real.log_rpow hD_pos]
  ring

/-- Polynomial lower growth bound for `truncArg`: for $\delta > 0$ and any $\theta \in (0, 1/2)$,
eventually `n ^ (1/2 - θ) ≤ truncArg X μ ellUnder k₀ δ n`, and `truncArg` diverges to $+\infty$. -/
lemma truncArg_ge_rpow_half_sub {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IbragimovCondition X μ) {δ : ℝ} (hδ0 : 0 < δ)
    {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    {q₀ : ℕ → ℝ} (hq₀_pos : ∀ n : ℕ, 1 ≤ n → 0 < q₀ n)
    (hq₀_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₀ ⌊x⌋₊))
    {k₀ : ℕ}
    (hrho_lt1 : ∀ k : ℕ, k₀ ≤ k →
      rhoCoeff X μ (twoStar (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k) < 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 2 - θ) ≤
        truncArg X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ δ n) ∧
      Tendsto (fun n : ℕ ↦
        truncArg X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ δ n) atTop atTop := by
  let ellUnder : ℕ → ℝ := underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)
  have h2_top : Tendsto (fun i : ℕ ↦ 2 ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hrho_2_0 : Tendsto (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i)) atTop (𝓝 0) :=
    hX.rho_tendsto_zero.comp h2_top
  have hexp_pos : 0 < 2 / (2 + δ) := by positivity
  have ha1_lim : Tendsto (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (2 / (2 + δ)) = 0 := Real.zero_rpow hexp_pos.ne'
    rw [← h0]
    exact (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp hrho_2_0
  have hbound1 := cesaro_exp_eventually_le_rpow
    (a := fun i ↦ rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)))
    (fun i ↦ Real.rpow_nonneg (rhoCoeff_nonneg X μ (2 ^ i)) _) ha1_lim
    (C := 5 / δ) (by positivity) (η := θ / 2) (by positivity)
  have hstar_half := twoStar_eventually_ge_rpow_one_sub hX hc₂ hε₁1 hε₂1 hq₀_pos hq₀_sv
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have hstar_top : Tendsto (fun i : ℕ ↦ twoStar ellUnder i) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := eventually_atTop.mp hstar_half
    refine ⟨max K (2 * b + 2), fun i hi ↦ ?_⟩
    have hiK : K ≤ i := (le_max_left _ _).trans hi
    have hib : b ≤ intPart ((1 - 1 / 2 : ℝ) * (i : ℝ)) := by
      rw [intPart_def, Nat.le_floor_iff (by positivity)]
      have : (2 * b + 2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_max_right K _).trans hi
      linarith
    exact (hib.trans Nat.lt_two_pow_self.le).trans (hK i hiK)
  let a₂ : ℕ → ℝ := fun i ↦ if k₀ ≤ i then -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) else 0
  have ha₂_nn : ∀ i : ℕ, 0 ≤ a₂ i := fun i ↦ by
    dsimp only [a₂]; split_ifs with h
    · have := hrho_lt1 i h; have := rhoCoeff_nonneg X μ (twoStar ellUnder i)
      linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - rhoCoeff X μ (twoStar ellUnder i))
        (by linarith)]
    · exact le_rfl
  have ha₂_lim : Tendsto a₂ atTop (𝓝 0) := by
    have hrho_star_0 : Tendsto (fun i ↦ rhoCoeff X μ (twoStar ellUnder i)) atTop (𝓝 0) :=
      hX.rho_tendsto_zero.comp hstar_top
    have hlog_star : Tendsto (fun i ↦ -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun i ↦ 1 - rhoCoeff X μ (twoStar ellUnder i)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hrho_star_0
      rw [sub_zero] at hsub
      have hneg := ((Real.continuousAt_log one_ne_zero).tendsto.comp hsub).neg
      simpa using hneg
    refine hlog_star.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with i hi
    simp [a₂, hi]
  have hbound2 := cesaro_exp_eventually_le_rpow ha₂_nn ha₂_lim
    (C := (2 + δ) / (2 * δ)) (by positivity) (η := θ / 4) (by positivity)
  let C_zero : ℝ := if k₀ = 0 then -Real.log (1 - rhoCoeff X μ (twoStar ellUnder 0)) else 0
  have hCzero_nn : 0 ≤ C_zero := by
    dsimp only [C_zero]; split_ifs with hk0
    · subst hk0
      have := hrho_lt1 0 le_rfl; have := rhoCoeff_nonneg X μ (twoStar ellUnder 0)
      linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - rhoCoeff X μ (twoStar ellUnder 0))
        (by linarith)]
    · exact le_rfl
  let K_zero : ℝ := Real.exp (((2 + δ) / (2 * δ)) * C_zero)
  have hKzero_tend : ∀ᶠ n : ℕ in atTop, K_zero ≤ (n : ℝ) ^ (θ / 4) := by
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (θ / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    exact htend.eventually_ge_atTop K_zero
  have hmain : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 - θ) ≤ truncArg X μ ellUnder k₀ δ n := by
    filter_upwards [eventually_ge_atTop 1, hbound1, hbound2, hKzero_tend]
      with n hn hb1 hb2 hb0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set r : ℕ := intPart (log2 (n : ℝ))
    have hsum_d : ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) ≤
        C_zero + ∑ i ∈ Finset.Icc 1 r, a₂ i := by
      have hsub : Finset.Icc k₀ r ⊆ (if k₀ = 0 then ({0} : Finset ℕ) else ∅) ∪ Finset.Icc 1 r := by
        intro i hi; simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢
        rcases eq_or_ne k₀ 0 with hk0 | hk0
        · simp only [hk0, ↓reduceIte, Finset.mem_singleton]; omega
        · simp only [hk0, ↓reduceIte, Finset.notMem_empty, false_or]; omega
      have hdisj : Disjoint (if k₀ = 0 then ({0} : Finset ℕ) else ∅) (Finset.Icc 1 r) := by
        split_ifs <;> simp
      have hnonneg : ∀ i ∈ (if k₀ = 0 then ({0} : Finset ℕ) else ∅) ∪ Finset.Icc 1 r,
          0 ≤ if k₀ ≤ i then -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) else 0 := by
        intro i _; split_ifs with hk
        · have := hrho_lt1 i hk; have := rhoCoeff_nonneg X μ (twoStar ellUnder i)
          linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - rhoCoeff X μ (twoStar ellUnder i))
            (by linarith)]
        · exact le_rfl
      have hle1 : ∑ i ∈ Finset.Icc k₀ r,
            (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) =
          ∑ i ∈ Finset.Icc k₀ r,
            (if k₀ ≤ i then -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) else 0) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_Icc.mp hi).1]
      have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hnonneg i hi
      rw [hle1]; refine hle2.trans ?_
      rw [Finset.sum_union hdisj]
      have hhead : ∑ i ∈ (if k₀ = 0 then ({0} : Finset ℕ) else ∅),
            (if k₀ ≤ i then -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) else 0) =
          C_zero := by
        dsimp only [C_zero]; split_ifs with hk0 <;> simp [hk0]
      have htail : ∑ i ∈ Finset.Icc 1 r,
            (if k₀ ≤ i then -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) else 0) =
          ∑ i ∈ Finset.Icc 1 r, a₂ i := rfl
      rw [hhead, htail]
    have hDelta_pow_le : hDelta X μ δ n ^ (1 / δ) ≤ (n : ℝ) ^ (θ / 2) := by
      rw [hDelta_def, ← Real.exp_mul]
      refine hb1.trans_eq' (congr_arg Real.exp ?_)
      ring
    have hD_pow_le : hD X μ ellUnder k₀ n ^ ((2 + δ) / (4 * δ)) ≤ (n : ℝ) ^ (θ / 2) := by
      rw [hD_def, ← Real.exp_mul]
      have harg : -2 * (∑ i ∈ Finset.Icc k₀ r,
          Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) * ((2 + δ) / (4 * δ)) ≤
          ((2 + δ) / (2 * δ)) * C_zero + ((2 + δ) / (2 * δ)) * ∑ i ∈ Finset.Icc 1 r, a₂ i := by
        have hpos : (0 : ℝ) ≤ (2 + δ) / (2 * δ) := by positivity
        have h1 : -2 * (∑ i ∈ Finset.Icc k₀ r,
            Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) * ((2 + δ) / (4 * δ)) =
            ((2 + δ) / (2 * δ)) * ∑ i ∈ Finset.Icc k₀ r,
              (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := by
          rw [Finset.sum_neg_distrib]; ring
        rw [h1]
        nlinarith [mul_le_mul_of_nonneg_left hsum_d hpos]
      have hexp := (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_add _ _)
      calc
        Real.exp (-2 * (∑ i ∈ Finset.Icc k₀ r,
            Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) * ((2 + δ) / (4 * δ)))
            ≤ K_zero * Real.exp (((2 + δ) / (2 * δ)) * ∑ i ∈ Finset.Icc 1 r, a₂ i) := hexp
        _ ≤ (n : ℝ) ^ (θ / 4) * (n : ℝ) ^ (θ / 4) := by
              exact mul_le_mul hb0 hb2 (Real.exp_pos _).le (by positivity)
        _ = (n : ℝ) ^ (θ / 2) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hD_pos : 0 < hD X μ ellUnder k₀ n := by rw [hD_def]; exact Real.exp_pos _
    have hd_pos : 0 < hDelta X μ δ n := by rw [hDelta_def]; exact Real.exp_pos _
    have hdenom_pos : 0 < hDelta X μ δ n ^ (1 / δ) * hD X μ ellUnder k₀ n ^ ((2 + δ) / (4 * δ)) :=
      by positivity
    have hdenom_le : hDelta X μ δ n ^ (1 / δ) * hD X μ ellUnder k₀ n ^ ((2 + δ) / (4 * δ)) ≤
        (n : ℝ) ^ θ := by
      have h1 := mul_le_mul hDelta_pow_le hD_pow_le (by positivity) (by positivity)
      rwa [← Real.rpow_add hn_pos, show θ / 2 + θ / 2 = θ by ring] at h1
    have hrew : truncArg X μ ellUnder k₀ δ n =
        (n : ℝ) ^ (1 / 2 : ℝ) *
          (hDelta X μ δ n ^ (1 / δ) * hD X μ ellUnder k₀ n ^ ((2 + δ) / (4 * δ)))⁻¹ := by
      dsimp only [truncArg]
      congr 1
      rw [Real.rpow_neg (by positivity), Real.mul_rpow hd_pos.le (Real.rpow_pos_of_pos hD_pos _).le,
        ← Real.rpow_mul hD_pos.le]
      congr 1; ring_nf
    rw [hrew]
    have hinv_ge : ((n : ℝ) ^ θ)⁻¹ ≤
        (hDelta X μ δ n ^ (1 / δ) * hD X μ ellUnder k₀ n ^ ((2 + δ) / (4 * δ)))⁻¹ :=
      inv_anti₀ hdenom_pos hdenom_le
    calc
      (n : ℝ) ^ (1 / 2 - θ)
          = (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ θ)⁻¹ := by
            rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, sub_eq_add_neg]
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) *
            (hDelta X μ δ n ^ (1 / δ) * hD X μ ellUnder k₀ n ^ ((2 + δ) / (4 * δ)))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
  refine ⟨hmain, ?_⟩
  exact tendsto_atTop_mono' atTop hmain
    ((tendsto_rpow_atTop (by linarith : 0 < 1 / 2 - θ)).comp tendsto_natCast_atTop_atTop)

/-- Polynomial lower growth bound for `truncArg`: for $\delta > 0$, eventually
`n ^ (1/4) ≤ truncArg X μ ellUnder k₀ δ n`, and `truncArg` diverges to $+\infty$. -/
lemma truncArg_ge_rpow_quarter {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IbragimovCondition X μ) {δ : ℝ} (hδ0 : 0 < δ)
    {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    {q₀ : ℕ → ℝ} (hq₀_pos : ∀ n : ℕ, 1 ≤ n → 0 < q₀ n)
    (hq₀_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₀ ⌊x⌋₊))
    {k₀ : ℕ}
    (hrho_lt1 : ∀ k : ℕ, k₀ ≤ k →
      rhoCoeff X μ (twoStar (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k) < 1) :
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 4 : ℝ) ≤
        truncArg X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ δ n) ∧
      Tendsto (fun n : ℕ ↦
        truncArg X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ δ n) atTop atTop := by
  have h := truncArg_ge_rpow_half_sub hX hδ0 hc₂ hε₁1 hε₂1 hq₀_pos hq₀_sv hrho_lt1
    (θ := 1 / 4) (by norm_num) (by norm_num)
  rwa [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] at h

private lemma truncArg_le_of_lt_not_summable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IbragimovCondition X μ) {δ δ' : ℝ} (hδ'0 : 0 < δ') (hδ'δ : δ' < δ)
    {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    {q₀ : ℕ → ℝ} (hq₀_pos : ∀ n : ℕ, 1 ≤ n → 0 < q₀ n)
    (hq₀_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₀ ⌊x⌋₊))
    {k₀ : ℕ}
    (hrho_lt1 : ∀ k : ℕ, k₀ ≤ k →
      rhoCoeff X μ (twoStar (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k) < 1)
    (hnsum : ¬ Summable (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)))) :
    ∀ᶠ n : ℕ in atTop,
      truncArg X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ δ n ≤
        truncArg X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ δ' n := by
  let ellUnder : ℕ → ℝ := underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)
  have hδ0 : 0 < δ := hδ'0.trans hδ'δ
  obtain ⟨C_hD, _hChD_nn, hhD_log⟩ :=
    hD_log_le_const_add_eight_sum hX hc₂ hε₁1 hε₂1 hq₀_pos hq₀_sv hrho_lt1
  let p : ℝ := 2 / (2 + δ)
  let p' : ℝ := 2 / (2 + δ')
  have hp_pos : 0 < p := by positivity
  have hp_lt_p' : p < p' := by
    dsimp only [p, p']; exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have hp_lt_one : p < 1 := by dsimp only [p]; rw [div_lt_one (by positivity)]; linarith
  let c_mix : ℝ := 4 * (δ - δ') / (δ * δ')
  have hcmix_pos : 0 < c_mix := by dsimp only [c_mix]; positivity
  have hdiff_coeff : (2 + δ') / (4 * δ') - (2 + δ) / (4 * δ) = (δ - δ') / (2 * δ * δ') := by
    field_simp [hδ0.ne', hδ'0.ne']; ring
  have h8_eq : ((δ - δ') / (2 * δ * δ')) * 8 = c_mix := by
    dsimp only [c_mix]; field_simp [hδ0.ne', hδ'0.ne']; ring
  have htend1 : Tendsto (fun x : ℝ ↦ (5 / δ') * x ^ (p' - p)) (𝓝[≥] 0) (𝓝 0) := by
    have h0 : (5 / δ') * (0 : ℝ) ^ (p' - p) = 0 := by
      rw [Real.zero_rpow (by linarith), mul_zero]
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (p' - p)) 0 :=
      (Real.continuous_rpow_const (by linarith)).continuousAt
    have ht : Tendsto (fun x : ℝ ↦ (5 / δ') * x ^ (p' - p)) (𝓝 0) (𝓝 0) := by
      simpa [h0] using hcont.tendsto.const_mul (5 / δ')
    exact ht.mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto (fun x : ℝ ↦ c_mix * x ^ (1 - p)) (𝓝[≥] 0) (𝓝 0) := by
    have h0 : c_mix * (0 : ℝ) ^ (1 - p) = 0 := by
      rw [Real.zero_rpow (by linarith), mul_zero]
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 - p)) 0 :=
      (Real.continuous_rpow_const (by linarith)).continuousAt
    have ht : Tendsto (fun x : ℝ ↦ c_mix * x ^ (1 - p)) (𝓝 0) (𝓝 0) := by
      simpa [h0] using hcont.tendsto.const_mul c_mix
    exact ht.mono_left nhdsWithin_le_nhds
  have h2_top : Tendsto (fun i : ℕ ↦ 2 ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hrho_2_0 : Tendsto (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i)) atTop (𝓝 0) :=
    hX.rho_tendsto_zero.comp h2_top
  have hrho_within : Tendsto (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i)) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrho_2_0, Eventually.of_forall fun i ↦ rhoCoeff_nonneg X μ _⟩
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp (htend1.comp hrho_within)).2 (5 / (4 * δ)) (by positivity))
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp (htend2.comp hrho_within)).2 (5 / (4 * δ)) (by positivity))
  let S₀ : ℕ := max (max S₁ S₂) 1
  let f : ℝ → ℝ := fun x ↦ (5 / δ) * x ^ p - (5 / δ') * x ^ p' - c_mix * x
  have htail_pt : ∀ s : ℕ, S₀ ≤ s →
      (5 / (2 * δ)) * rhoCoeff X μ (2 ^ s) ^ p ≤ f (rhoCoeff X μ (2 ^ s)) := by
    intro s hs
    set x : ℝ := rhoCoeff X μ (2 ^ s)
    have hx_nn : 0 ≤ x := rhoCoeff_nonneg X μ (2 ^ s)
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · simp only [f, ← hx0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (hp_pos.trans hp_lt_p').ne',
        mul_zero, sub_zero, le_refl]
    · have h1 : (5 / δ') * x ^ (p' - p) ≤ 5 / (4 * δ) :=
        (hS₁ s ((le_max_left _ _).trans ((le_max_left _ _).trans hs))).le
      have h2 : c_mix * x ^ (1 - p) ≤ 5 / (4 * δ) :=
        (hS₂ s ((le_max_right _ _).trans ((le_max_left _ _).trans hs))).le
      have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx_nn p
      have hx_p' : x ^ p' = x ^ (p' - p) * x ^ p := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hx_1 : x = x ^ (1 - p) * x ^ p := by
        rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
      have ha : (5 / δ') * x ^ p' ≤ (5 / (4 * δ)) * x ^ p := by
        calc
          (5 / δ') * x ^ p' = ((5 / δ') * x ^ (p' - p)) * x ^ p := by rw [hx_p', mul_assoc]
          _ ≤ (5 / (4 * δ)) * x ^ p := mul_le_mul_of_nonneg_right h1 hxp
      have hb : c_mix * x ≤ (5 / (4 * δ)) * x ^ p := by
        calc
          c_mix * x = (c_mix * x ^ (1 - p)) * x ^ p := by
            conv_lhs => rw [hx_1, ← mul_assoc]
          _ ≤ (5 / (4 * δ)) * x ^ p := mul_le_mul_of_nonneg_right h2 hxp
      calc
        (5 / (2 * δ)) * x ^ p
            = (5 / δ) * x ^ p - (5 / (4 * δ)) * x ^ p - (5 / (4 * δ)) * x ^ p := by
              field_simp [hδ0.ne']; ring
        _ ≤ (5 / δ) * x ^ p - (5 / δ') * x ^ p' - c_mix * x := by linarith
  have hhead_pt : ∀ s : ℕ, -(5 / δ' + c_mix) ≤ f (rhoCoeff X μ (2 ^ s)) := by
    intro s
    set x : ℝ := rhoCoeff X μ (2 ^ s)
    have hx0 : 0 ≤ x := rhoCoeff_nonneg X μ _
    have hx1 : x ≤ 1 := rhoCoeff_le_one X μ _
    have h1 : 0 ≤ (5 / δ) * x ^ p := by positivity
    have h2 : (5 / δ') * x ^ p' ≤ 5 / δ' :=
      mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hx0 hx1 (by positivity))
    have h3 : c_mix * x ≤ c_mix := mul_le_of_le_one_right hcmix_pos.le hx1
    dsimp only [f]; linarith
  have hsum_div := not_summable_tendsto_sum_Icc
    (a := fun s ↦ rhoCoeff X μ (2 ^ s) ^ p) (fun _ ↦ Real.rpow_nonneg (rhoCoeff_nonneg X μ _) _)
    hnsum
  let C_const : ℝ := (S₀ : ℝ) * (5 / δ' + c_mix) +
    (5 / (2 * δ)) * ∑ s ∈ Finset.Icc 1 (S₀ - 1), rhoCoeff X μ (2 ^ s) ^ p +
    ((δ - δ') / (2 * δ * δ')) * C_hD
  have hr_top : Tendsto (fun n : ℕ ↦ intPart (log2 (n : ℝ))) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 ^ b, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (Nat.one_le_pow b 2 (by norm_num)).trans hn
    have hlog_ge : (b : ℝ) ≤ log2 (n : ℝ) := by
      have h1 : ((2 ^ b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 := log2_mono (by positivity) h1
      rwa [Nat.cast_pow, Nat.cast_ofNat, log2_two_pow] at h2
    exact Nat.le_floor hlog_ge
  have hlim_top : Tendsto (fun n : ℕ ↦
      (5 / (2 * δ)) * ∑ s ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (2 ^ s) ^ p)
      atTop atTop :=
    (hsum_div.comp hr_top).const_mul_atTop (by positivity)
  filter_upwards [eventually_ge_atTop 1, hr_top.eventually_ge_atTop S₀,
    hlim_top.eventually_ge_atTop C_const] with n hn hr_S₀ hpos_diff
  have hlog_sub : (5 / (2 * δ)) * ∑ s ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
        rhoCoeff X μ (2 ^ s) ^ p - C_const ≤
      Real.log (truncArg X μ ellUnder k₀ δ' n) - Real.log (truncArg X μ ellUnder k₀ δ n) := by
    set r : ℕ := intPart (log2 (n : ℝ))
    have hsplit_r : Finset.Icc 1 r = Finset.Icc 1 (S₀ - 1) ∪ Finset.Icc S₀ r := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_r : Disjoint (Finset.Icc 1 (S₀ - 1)) (Finset.Icc S₀ r) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hsum_f : ∑ s ∈ Finset.Icc 1 r, f (rhoCoeff X μ (2 ^ s)) ≥
        -((S₀ : ℝ) * (5 / δ' + c_mix)) + (5 / (2 * δ)) *
          (∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) ^ p -
            ∑ s ∈ Finset.Icc 1 (S₀ - 1), rhoCoeff X μ (2 ^ s) ^ p) := by
      rw [hsplit_r, Finset.sum_union hdisj_r, Finset.sum_union hdisj_r]
      have hhead_ge : -((S₀ : ℝ) * (5 / δ' + c_mix)) ≤
          ∑ s ∈ Finset.Icc 1 (S₀ - 1), f (rhoCoeff X μ (2 ^ s)) := by
        have h1 : ∑ _s ∈ Finset.Icc 1 (S₀ - 1), (-(5 / δ' + c_mix)) ≤
            ∑ s ∈ Finset.Icc 1 (S₀ - 1), f (rhoCoeff X μ (2 ^ s)) :=
          Finset.sum_le_sum fun s _ ↦ hhead_pt s
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
        have hcard : ((S₀ - 1 + 1 - 1 : ℕ) : ℝ) ≤ (S₀ : ℝ) := by
          exact_mod_cast (by omega : S₀ - 1 ≤ S₀)
        have h2 : -((S₀ : ℝ) * (5 / δ' + c_mix)) ≤
            (((S₀ - 1 + 1 - 1 : ℕ) : ℝ) * -(5 / δ' + c_mix)) := by
          have : 0 ≤ 5 / δ' + c_mix := by positivity
          nlinarith
        exact h2.trans h1
      have htail_ge : (5 / (2 * δ)) * ∑ s ∈ Finset.Icc S₀ r, rhoCoeff X μ (2 ^ s) ^ p ≤
          ∑ s ∈ Finset.Icc S₀ r, f (rhoCoeff X μ (2 ^ s)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s hs ↦ htail_pt s (Finset.mem_Icc.mp hs).1
      linarith
    have hD_bound : Real.log (hD X μ ellUnder k₀ n) ≤
        C_hD + 8 * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) := hhD_log n hn
    have hcoeff_pos : 0 < (δ - δ') / (2 * δ * δ') := by positivity
    have hhD_mul : ((δ - δ') / (2 * δ * δ')) * Real.log (hD X μ ellUnder k₀ n) ≤
        ((δ - δ') / (2 * δ * δ')) * C_hD +
          c_mix * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) := by
      calc
        ((δ - δ') / (2 * δ * δ')) * Real.log (hD X μ ellUnder k₀ n)
            ≤ ((δ - δ') / (2 * δ * δ')) *
                (C_hD + 8 * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s)) :=
              mul_le_mul_of_nonneg_left hD_bound hcoeff_pos.le
        _ = ((δ - δ') / (2 * δ * δ')) * C_hD +
              c_mix * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) := by
            rw [mul_add, ← mul_assoc, h8_eq]
    rw [log_truncArg_eq X μ ellUnder k₀ δ' hn, log_truncArg_eq X μ ellUnder k₀ δ hn,
      hDelta_def, hDelta_def, Real.log_exp, Real.log_exp]
    have hsum_diff : (1 / δ) * (5 * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ^ p) -
        (1 / δ') * (5 * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ^ p') -
        c_mix * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) =
        ∑ s ∈ Finset.Icc 1 r, f (rhoCoeff X μ (2 ^ s)) := by
      dsimp only [f, p, p']
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hsub_log : ((1 / 2 : ℝ) * Real.log (n : ℝ) -
          (1 / δ') * (5 * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ^ p') -
          ((2 + δ') / (4 * δ')) * Real.log (hD X μ ellUnder k₀ n)) -
        ((1 / 2 : ℝ) * Real.log (n : ℝ) -
          (1 / δ) * (5 * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ^ p) -
          ((2 + δ) / (4 * δ)) * Real.log (hD X μ ellUnder k₀ n)) =
        ((1 / δ) * (5 * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ^ p) -
          (1 / δ') * (5 * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ^ p')) -
          ((δ - δ') / (2 * δ * δ')) * Real.log (hD X μ ellUnder k₀ n) := by
      rw [← hdiff_coeff]; ring
    rw [hsub_log]
    dsimp only [C_const]
    linarith [hsum_f, hhD_mul, hsum_diff]
  have hlog_le : Real.log (truncArg X μ ellUnder k₀ δ n) ≤
      Real.log (truncArg X μ ellUnder k₀ δ' n) := by linarith
  exact (Real.log_le_log_iff (truncArg_pos X μ ellUnder k₀ δ hn)
    (truncArg_pos X μ ellUnder k₀ δ' hn)).mp hlog_le

end MainCLTHelpers

/-- Main central limit theorem (`\label{thm:main1}` in `arXiv:2609.04638v1`):
Let $\delta > 0$ (generalizing $\delta \in (0, 1)$), let $(X_t)_{t \in \mathbb{Z}}$ satisfy the
standing Ibragimov condition `\label{condition:Ibragimov}`, and let
$g : [0, \infty) \to [0, \infty)$ be non-decreasing with $\mathbb{E}[X_0^2 g(|X_0|)] < \infty$.
If $h_\delta$ and $h_d$ (built from Peligrad's lower slowly varying factor $\underline{h}$ and any
non-increasing slowly varying $q_0$ with $\sum_{i=1}^\infty q_0^{1/2}(2^i) < \infty$) satisfy
$g\bigl(n^{1/2}(h_\delta(n) h_d^{(2+\delta)/4}(n))^{-1/\delta}\bigr) \gg h_d(n)$, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$ as $n \to \infty$. -/
theorem thm_main1 {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {δ : ℝ} (hδ0 : 0 < δ)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x)
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_int : Integrable (fun ω ↦ X 0 ω ^ 2 * g |X 0 ω|) μ)
    {ε₁ ε₂ c₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂1 : ε₂ < 1) (hc₂ : 0 < c₂)
    (hunder : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * underlineH X μ c₂ ε₁ ε₂ n ≤ sigma X μ n ^ 2)
    {q₀ : ℕ → ℝ} (hq₀_anti : AntitoneOn q₀ {n : ℕ | 1 ≤ n})
    (hq₀_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ q₀ ⌊x⌋₊))
    (hq₀_sqrt_sum : Summable (fun i : ℕ ↦ Real.sqrt (q₀ (2 ^ (i + 1)))))
    {k₀ : ℕ}
    (hrho_lt1 : ∀ k : ℕ, k₀ ≤ k →
      rhoCoeff X μ (twoStar (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k) < 1)
    (hg_rate : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
      c₀ * hD X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ n ≤
        g ((n : ℝ) ^ (1 / 2 : ℝ) *
          (hDelta X μ δ n *
            hD X μ (underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)) k₀ n ^ ((2 + δ) / 4)) ^
            (-(1 / δ))))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  by_cases hsum_rho : Summable (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i))
  · exact tendstoInDistribution_of_summable_dyadic_rho hX hsum_rho hZ
  have hnsum_rpow : ¬ Summable (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ))) := by
    intro hsum_p
    apply hsum_rho
    refine Summable.of_nonneg_of_le (fun i ↦ rhoCoeff_nonneg X μ (2 ^ i)) (fun i ↦ ?_) hsum_p
    have hx0 : 0 ≤ rhoCoeff X μ (2 ^ i) := rhoCoeff_nonneg X μ (2 ^ i)
    have hx1 : rhoCoeff X μ (2 ^ i) ≤ 1 := rhoCoeff_le_one X μ (2 ^ i)
    have hp1 : 2 / (2 + δ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rcases eq_or_lt_of_le hx0 with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]
    · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hpos hx1 hp1)
  have hq₀_pos := qZero_pos_of_anti_sv hq₀_anti hq₀_sv
  let ellUnder : ℕ → ℝ := underlineEll q₀ (underlineH X μ c₂ ε₁ ε₂)
  obtain ⟨c₁, _c₂_pel, hc₁_pos, _hc₂_pel_pos, hpel⟩ :=
    peligrad_lemma1 hX hε₁0 hε₁₂ hε₂1
  have hover : ∀ n : ℕ, 1 ≤ n → sigma X μ n ^ 2 ≤ (n : ℝ) * overlineH X μ c₁ ε₁ n :=
    fun n hn ↦ (hpel n hn).1
  obtain ⟨c₂', hc₂'_pos, hlow_lem⟩ := lem_lower_bound hX hc₁_pos hc₂ hε₁0 hε₁₂ hε₂1
    hover hunder hq₀_pos hq₀_anti hq₀_sv hq₀_sqrt_sum hrho_lt1
  let C_q : ℝ := c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) * c₂ ^ 4
  have hCq_pos : 0 < C_q := mul_pos (mul_pos hc₁_pos hX.expect_sq_pos) (pow_pos hc₂ 4)
  let q : ℕ → ℝ := fun m ↦ C_q * q₀ m
  have hq_pos : ∀ n : ℕ, 1 ≤ n → 0 < q n := fun n hn ↦ mul_pos hCq_pos (hq₀_pos n hn)
  have hq_anti : AntitoneOn q {n : ℕ | 1 ≤ n} := fun m hm n hn hmn ↦
    mul_le_mul_of_nonneg_left (hq₀_anti hm hn hmn) hCq_pos.le
  have hq_sqrt_sum : Summable (fun i : ℕ ↦ Real.sqrt (q (2 ^ (i + 1)))) := by
    have hrew : (fun i : ℕ ↦ Real.sqrt (q (2 ^ (i + 1)))) =
        fun i : ℕ ↦ Real.sqrt C_q * Real.sqrt (q₀ (2 ^ (i + 1))) := by
      ext i; dsimp only [q]; exact Real.sqrt_mul hCq_pos.le _
    rw [hrew]; exact hq₀_sqrt_sum.mul_left _
  let ellOver : ℕ → ℝ := overlineEll q (overlineH X μ c₁ ε₁)
  have hell_le : ∀ m : ℕ, 1 ≤ m → ellUnder m ≤ ellOver m := by
    intro m _hm
    dsimp only [ellUnder, ellOver, q]
    rw [underlineEll_def, overlineEll_def, underlineH_def, overlineH_def]
    set S_m : ℝ := ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (m : ℝ))), rhoCoeff X μ (2 ^ i)
    have hSm_nn : 0 ≤ S_m := Finset.sum_nonneg fun i _ ↦ rhoCoeff_nonneg X μ _
    have h1m₁ : 0 < 1 - ε₁ := by linarith
    have h1m₂ : 0 < 1 - ε₂ := by linarith
    have hexp_le : Real.exp (-4 * (S_m / (1 - ε₂))) ≤ Real.exp (-(S_m / (1 - ε₁))) := by
      rw [Real.exp_le_exp]
      have hdiv : S_m / (1 - ε₁) ≤ S_m / (1 - ε₂) :=
        div_le_div_of_nonneg_left hSm_nn h1m₂ (by linarith)
      have hdiv_nn : 0 ≤ S_m / (1 - ε₂) := div_nonneg hSm_nn h1m₂.le
      linarith
    have hinv_eq : (c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) * Real.exp (S_m / (1 - ε₁)))⁻¹ =
        (c₁ * (∫ ω, X 0 ω ^ 2 ∂μ))⁻¹ * Real.exp (-(S_m / (1 - ε₁))) := by
      rw [mul_inv, Real.exp_neg]
    have hpow4 : (c₂ * Real.exp (-(S_m / (1 - ε₂)))) ^ 4 =
        c₂ ^ 4 * Real.exp (-4 * (S_m / (1 - ε₂))) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hC_cancel : C_q * (c₁ * (∫ ω, X 0 ω ^ 2 ∂μ))⁻¹ = c₂ ^ 4 := by
      dsimp only [C_q]
      field_simp [hc₁_pos.ne', hX.expect_sq_pos.ne']
    calc
      (c₂ * Real.exp (-(S_m / (1 - ε₂)))) ^ 4 * q₀ m
          = c₂ ^ 4 * Real.exp (-4 * (S_m / (1 - ε₂))) * q₀ m := by rw [hpow4]
      _ ≤ c₂ ^ 4 * Real.exp (-(S_m / (1 - ε₁))) * q₀ m := by
            have := (hq₀_pos m _hm).le; gcongr
      _ = C_q * q₀ m * ((c₁ * (∫ ω, X 0 ω ^ 2 ∂μ))⁻¹ * Real.exp (-(S_m / (1 - ε₁)))) := by
            rw [← hC_cancel]; ring
      _ = C_q * q₀ m * (c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) * Real.exp (S_m / (1 - ε₁)))⁻¹ := by
            rw [hinv_eq]
  have hstar_le_dag : ∀ i : ℕ, twoStar ellUnder i ≤ twoDagger ellOver i := fun i ↦ by
    rw [twoStar_def, twoDagger_def, intPart_def, intPart_def]
    exact Nat.floor_mono
      (mul_le_mul_of_nonneg_left (hell_le (2 ^ i) (Nat.one_le_pow i 2 (by norm_num)))
        (by positivity))
  obtain ⟨C_up, hCup_pos, hup⟩ :=
    uniform_upper_bound_of_rho_le hX hc₁_pos hε₁0 (hε₁₂.trans hε₂1) hq_pos hq_anti hq_sqrt_sum
  let c_fin : ℝ := (Finset.Icc 1 (2 ^ k₀)).inf'
    (Finset.nonempty_Icc.mpr (Nat.one_le_pow k₀ 2 (by norm_num)))
    fun m ↦ sigma X μ m ^ 2 / (m : ℝ)
  have hcfin_pos : 0 < c_fin := (Finset.lt_inf'_iff _).mpr fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    exact div_pos (sq_pos_of_pos (hX.sigma_pos hm1)) (Nat.cast_pos.mpr hm1)
  let c_low : ℝ := min c₂' c_fin
  have hclow_pos : 0 < c_low := lt_min hc₂'_pos hcfin_pos
  have hlow_all : ∀ m : ℕ, 1 ≤ m →
      c_low * (m : ℝ) * hD X μ ellUnder k₀ m ^ (-(1 / 2 : ℝ)) ≤ sigma X μ m ^ 2 := by
    intro m hm
    by_cases hm2k : 2 ^ k₀ ≤ m
    · have h1 := hlow_lem m hm2k
      rw [hD_rpow_neg_half_eq] at h1
      have hcl : c_low ≤ c₂' := min_le_left _ _
      have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hhD_pos : 0 ≤ hD X μ ellUnder k₀ m ^ (-(1 / 2 : ℝ)) := by
        rw [hD_def]; positivity
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcl hm_nn) hhD_pos).trans h1
    · rw [not_le] at hm2k
      have hr_lt : intPart (log2 (m : ℝ)) < k₀ := by
        by_contra hk_le
        rw [not_lt] at hk_le
        have h1 : 2 ^ k₀ ≤ 2 ^ intPart (log2 (m : ℝ)) := Nat.pow_le_pow_right (by norm_num) hk_le
        have h2 := two_pow_intPart_log2_le hm
        omega
      have hhD1 : hD X μ ellUnder k₀ m = 1 := by
        rw [hD_def, Finset.Icc_eq_empty hr_lt.not_ge, Finset.sum_empty, mul_zero, Real.exp_zero]
      rw [hhD1, Real.one_rpow, mul_one]
      have hmem : m ∈ Finset.Icc 1 (2 ^ k₀) := Finset.mem_Icc.mpr ⟨hm, hm2k.le⟩
      have hinf := Finset.inf'_le (fun k ↦ sigma X μ k ^ 2 / (k : ℝ)) hmem
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hcfin_le : c_low * (m : ℝ) ≤ sigma X μ m ^ 2 := by
        have h1 : c_low ≤ sigma X μ m ^ 2 / (m : ℝ) := (min_le_right _ _).trans hinf
        exact (le_div_iff₀ hm_pos).mp h1
      exact hcfin_le
  have hm_hD_bound : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * Real.exp (∑ i ∈ Finset.Icc 1 (intPart (log2 (m : ℝ))),
        rhoCoeff X μ (twoDagger ellOver i)) ≤
        Real.exp (k₀ : ℝ) * c_low⁻¹ * hD X μ ellUnder k₀ m * sigma X μ m ^ 2 := by
    intro m hm
    set r : ℕ := intPart (log2 (m : ℝ))
    have hsub : Finset.Icc 1 r ⊆ Finset.Ico 1 k₀ ∪ Finset.Icc k₀ r := fun i hi ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hi ⊢; omega
    have hdisj : Disjoint (Finset.Ico 1 k₀) (Finset.Icc k₀ r) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have hsum_le : ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i) ≤
        (k₀ : ℝ) + ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i ↦ rhoCoeff X μ (twoDagger ellOver i)) hsub fun _ _ _ ↦
          rhoCoeff_nonneg X μ _).trans_eq (Finset.sum_union hdisj)
      have hhead : ∑ i ∈ Finset.Ico 1 k₀, rhoCoeff X μ (twoDagger ellOver i) ≤ (k₀ : ℝ) := by
        calc
          ∑ i ∈ Finset.Ico 1 k₀, rhoCoeff X μ (twoDagger ellOver i)
              ≤ ∑ _i ∈ Finset.Ico 1 k₀, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ rhoCoeff_le_one X μ (twoDagger ellOver i)
          _ = ((k₀ - 1 : ℕ) : ℝ) := by simp
          _ ≤ (k₀ : ℝ) := by exact_mod_cast Nat.sub_le k₀ 1
      have htail : ∑ i ∈ Finset.Icc k₀ r, rhoCoeff X μ (twoDagger ellOver i) ≤
          ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hanti : rhoCoeff X μ (twoDagger ellOver i) ≤ rhoCoeff X μ (twoStar ellUnder i) :=
          rhoCoeff_anti X μ (hstar_le_dag i)
        exact hanti.trans (neg_log_one_sub_ge_self (hrho_lt1 i (Finset.mem_Icc.mp hi).1))
      linarith
    have hexp_le : Real.exp (∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i)) ≤
        Real.exp (k₀ : ℝ) * hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ) := by
      refine (Real.exp_le_exp.mpr hsum_le).trans_eq ?_
      rw [Real.exp_add, hD_def, ← Real.exp_mul]
      congr 2
      rw [Finset.sum_neg_distrib]; ring
    have hhD_pos : 0 < hD X μ ellUnder k₀ m := by rw [hD_def]; exact Real.exp_pos _
    have hlow_mul : (m : ℝ) * hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ) ≤
        c_low⁻¹ * hD X μ ellUnder k₀ m * sigma X μ m ^ 2 := by
      have h1 := hlow_all m hm
      have hpow_eq : hD X μ ellUnder k₀ m ^ (-(1 / 2 : ℝ)) * hD X μ ellUnder k₀ m =
          hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ) := by
        have h1' : hD X μ ellUnder k₀ m = hD X μ ellUnder k₀ m ^ (1 : ℝ) := (Real.rpow_one _).symm
        conv_lhs => rhs; rw [h1']
        rw [← Real.rpow_add hhD_pos]; congr 1; norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 hhD_pos.le
      have h3 : c_low * ((m : ℝ) * hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ)) ≤
          hD X μ ellUnder k₀ m * sigma X μ m ^ 2 := by
        calc
          c_low * ((m : ℝ) * hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ))
              = c_low * (m : ℝ) *
                  (hD X μ ellUnder k₀ m ^ (-(1 / 2 : ℝ)) * hD X μ ellUnder k₀ m) := by
                rw [hpow_eq]; ring
          _ = c_low * (m : ℝ) * hD X μ ellUnder k₀ m ^ (-(1 / 2 : ℝ)) *
                  hD X μ ellUnder k₀ m := by ring
          _ ≤ sigma X μ m ^ 2 * hD X μ ellUnder k₀ m := h2
          _ = hD X μ ellUnder k₀ m * sigma X μ m ^ 2 := by ring
      calc
        (m : ℝ) * hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ)
            = c_low⁻¹ * (c_low * ((m : ℝ) * hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hclow_pos.ne', one_mul]
        _ ≤ c_low⁻¹ * (hD X μ ellUnder k₀ m * sigma X μ m ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hclow_pos.le)
        _ = c_low⁻¹ * hD X μ ellUnder k₀ m * sigma X μ m ^ 2 := by ring
    calc
      (m : ℝ) * Real.exp (∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (twoDagger ellOver i))
          ≤ (m : ℝ) * (Real.exp (k₀ : ℝ) * hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg m)
      _ = Real.exp (k₀ : ℝ) * ((m : ℝ) * hD X μ ellUnder k₀ m ^ (1 / 2 : ℝ)) := by ring
      _ ≤ Real.exp (k₀ : ℝ) * (c_low⁻¹ * hD X μ ellUnder k₀ m * sigma X μ m ^ 2) :=
            mul_le_mul_of_nonneg_left hlow_mul (Real.exp_pos _).le
      _ = Real.exp (k₀ : ℝ) * c_low⁻¹ * hD X μ ellUnder k₀ m * sigma X μ m ^ 2 := by ring
  let δ' : ℝ := min δ (1 / 16)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'_small : δ' ≤ 1 / 16 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hArg_le_δ' : ∀ᶠ n : ℕ in atTop,
      truncArg X μ ellUnder k₀ δ n ≤ truncArg X μ ellUnder k₀ δ' n := by
    rcases eq_or_lt_of_le hδ'_le_δ with hEq | hLt
    · exact Eventually.of_forall fun n ↦ by rw [hEq]
    · exact truncArg_le_of_lt_not_summable hX hδ'0 hLt hc₂ (hε₁₂.trans hε₂1) hε₂1
        hq₀_pos hq₀_sv hrho_lt1 hnsum_rpow
  obtain ⟨hArg_quarter, hArg_top⟩ :=
    truncArg_ge_rpow_quarter hX hδ0 hc₂ (hε₁₂.trans hε₂1) hε₂1 hq₀_pos hq₀_sv hrho_lt1
  obtain ⟨c₀, hc₀_pos, hrate⟩ := hg_rate
  change ∀ᶠ n : ℕ in atTop,
    c₀ * hD X μ ellUnder k₀ n ≤ g (truncArg X μ ellUnder k₀ δ n) at hrate
  let tailInt : ℝ → ℝ := fun B ↦
    ∫ ω, X 0 ω ^ 2 * g |X 0 ω| * (if B < |X 0 ω| then (1 : ℝ) else 0) ∂μ
  have htail_lim : Tendsto tailInt atTop (𝓝 0) :=
    tendsto_tail_weighted_integral_zero hX hg_nonneg hg_int
  have htail_nn : ∀ B : ℝ, 0 ≤ tailInt B := fun B ↦
    integral_nonneg fun ω ↦ by
      have h1 : 0 ≤ X 0 ω ^ 2 * g |X 0 ω| :=
        mul_nonneg (sq_nonneg _) (hg_nonneg _ (abs_nonneg _))
      dsimp only; split_ifs <;> positivity
  let C_tr : ℝ := C_up * Real.exp (k₀ : ℝ) * c_low⁻¹ * c₀⁻¹
  have hCtr_pos : 0 < C_tr := by dsimp only [C_tr]; positivity
  refine tendstoInDistribution_div_partialSumStd_of_uniformIntegrable_sq hX.measurable
    hX.stationary hX.memLp_two hX.mean_zero hX.isRhoMixing hX.variance_tendsto_atTop ?_ hZ
  refine uniformIntegrable_sq_of_trunc_split hX hδ'0 fun ε hε ↦ ?_
  let η_var : ℝ := min ε (1 / 4)
  have hη_var_pos : 0 < η_var := lt_min hε (by norm_num)
  have htail_arg := (tendsto_order.mp (htail_lim.comp hArg_top)).2 (η_var / C_tr) (by positivity)
  have hEv : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      truncArg X μ ellUnder k₀ δ n ≤ truncArg X μ ellUnder k₀ δ' n ∧
      c₀ * hD X μ ellUnder k₀ n ≤ g (truncArg X μ ellUnder k₀ δ n) ∧
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ truncArg X μ ellUnder k₀ δ n ∧
      tailInt (truncArg X μ ellUnder k₀ δ n) ≤ η_var / C_tr := by
    filter_upwards [eventually_ge_atTop 1, hArg_le_δ', hrate, hArg_quarter, htail_arg] with
      n hn1 hle hg hq ht
    exact ⟨hn1, hle, hg, hq, ht.le⟩
  obtain ⟨N_cut, hN_cut⟩ := eventually_atTop.mp hEv
  let N₁ : ℕ := max N_cut 1
  have hN₁_pos : 1 ≤ N₁ := le_max_right _ _
  obtain ⟨M_init, hM_init_ge1, hM_init⟩ := small_M_init_truncRight_half hX N₁
  let B : ℕ → ℝ := fun n ↦ if N₁ ≤ n then truncArg X μ ellUnder k₀ δ n else M_init
  have hB_nn : ∀ n : ℕ, 0 ≤ B n := fun n ↦ by
    dsimp only [B]; split_ifs with hn
    · exact (truncArg_pos X μ ellUnder k₀ δ (hN₁_pos.trans hn)).le
    · linarith
  have hR_large : ∀ n m : ℕ, N₁ ≤ n → 1 ≤ m → m ≤ n →
      sigma (truncProcRight X μ (B n)) μ m ^ 2 ≤ η_var * sigma X μ m ^ 2 := by
    intro n m hn hm hmn
    have hn_cut : N_cut ≤ n := (le_max_left _ _).trans hn
    obtain ⟨hn1, _, hg_bn, _, htail_bn⟩ := hN_cut n hn_cut
    set bn : ℝ := truncArg X μ ellUnder k₀ δ n
    have hBn_eq : B n = bn := by simp only [B, hn, ↓reduceIte]; rfl
    rw [hBn_eq]
    have hbn_nn : 0 ≤ bn := (truncArg_pos X μ ellUnder k₀ δ hn1).le
    have hhD_n_ge1 : 1 ≤ hD X μ ellUnder k₀ n :=
      hD_ge_one X μ ellUnder k₀ n fun i hi ↦ hrho_lt1 i (Finset.mem_Icc.mp hi).1
    have hg_bn_pos : 0 < g bn := by
      calc
        (0 : ℝ) < c₀ * 1 := by linarith
        _ ≤ c₀ * hD X μ ellUnder k₀ n := mul_le_mul_of_nonneg_left hhD_n_ge1 hc₀_pos.le
        _ ≤ g bn := hg_bn
    have hR0_le : ∫ ω, truncProcRight X μ bn 0 ω ^ 2 ∂μ ≤ (g bn)⁻¹ * tailInt bn :=
      truncProcRight_sq_integral_le hX hg_mono hg_int hbn_nn hg_bn_pos
    have hup_m := hup (truncProcRight X μ bn) (truncProcRight_measurable hX bn)
      (truncProcRight_stationary hX bn) (truncProcRight_mean_zero hX bn)
      (truncProcRight_memLp_two hX bn) (truncProcRight_rhoCoeff_le μ bn) m hm
    have hm_exp := hm_hD_bound m hm
    have hhD_mn : hD X μ ellUnder k₀ m ≤ hD X μ ellUnder k₀ n :=
      hD_mono X μ ellUnder k₀ hmn fun i hi ↦ hrho_lt1 i (Finset.mem_Icc.mp hi).1
    have hhD_inv : hD X μ ellUnder k₀ n * (g bn)⁻¹ ≤ c₀⁻¹ := by
      have h1 : hD X μ ellUnder k₀ n ≤ c₀⁻¹ * g bn := by
        rw [inv_mul_eq_div, le_div_iff₀' hc₀_pos]
        exact hg_bn
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hg_bn_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hg_bn_pos.ne', mul_one] at h2
    have hm_exp_nn : 0 ≤ (m : ℝ) * Real.exp
        (∑ i ∈ Finset.Icc 1 (intPart (log2 (m : ℝ))), rhoCoeff X μ (twoDagger ellOver i)) := by
      have := Real.exp_pos (∑ i ∈ Finset.Icc 1 (intPart (log2 (m : ℝ))),
        rhoCoeff X μ (twoDagger ellOver i))
      positivity
    have hR0_nn : 0 ≤ ∫ ω, truncProcRight X μ bn 0 ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hhD_m_nn : 0 ≤ hD X μ ellUnder k₀ m := by rw [hD_def]; exact (Real.exp_pos _).le
    have hCtr_tail : C_tr * tailInt bn ≤ η_var := by
      have h1 := mul_le_mul_of_nonneg_left htail_bn hCtr_pos.le
      rwa [mul_div_cancel₀ _ hCtr_pos.ne'] at h1
    calc
      sigma (truncProcRight X μ bn) μ m ^ 2
          ≤ C_up * (m : ℝ) * (∫ ω, truncProcRight X μ bn 0 ω ^ 2 ∂μ) *
              Real.exp (∑ i ∈ Finset.Icc 1 (intPart (log2 (m : ℝ))),
                rhoCoeff X μ (twoDagger ellOver i)) := hup_m
      _ = C_up * ((m : ℝ) * Real.exp (∑ i ∈ Finset.Icc 1 (intPart (log2 (m : ℝ))),
              rhoCoeff X μ (twoDagger ellOver i))) *
              (∫ ω, truncProcRight X μ bn 0 ω ^ 2 ∂μ) := by ring
      _ ≤ C_up * (Real.exp (k₀ : ℝ) * c_low⁻¹ * hD X μ ellUnder k₀ m * sigma X μ m ^ 2) *
              ((g bn)⁻¹ * tailInt bn) := by
            have := htail_nn bn; gcongr
      _ ≤ C_up * (Real.exp (k₀ : ℝ) * c_low⁻¹ * hD X μ ellUnder k₀ n * sigma X μ m ^ 2) *
              ((g bn)⁻¹ * tailInt bn) := by
            have := htail_nn bn; gcongr
      _ = C_up * Real.exp (k₀ : ℝ) * c_low⁻¹ *
            (hD X μ ellUnder k₀ n * (g bn)⁻¹) * tailInt bn * sigma X μ m ^ 2 := by ring
      _ ≤ C_up * Real.exp (k₀ : ℝ) * c_low⁻¹ * c₀⁻¹ * tailInt bn * sigma X μ m ^ 2 := by
            have := htail_nn bn; gcongr
      _ = (C_tr * tailInt bn) * sigma X μ m ^ 2 := by dsimp only [C_tr]
      _ ≤ η_var * sigma X μ m ^ 2 := mul_le_mul_of_nonneg_right hCtr_tail (sq_nonneg _)
  have hB_var : ∀ n m : ℕ, 1 ≤ m → m ≤ n →
      sigma (truncProcRight X μ (B n)) μ m ≤ (1 / 2) * sigma X μ m := by
    intro n m hm hmn
    by_cases hn : N₁ ≤ n
    · have hsq : sigma (truncProcRight X μ (B n)) μ m ^ 2 ≤ ((1 / 2) * sigma X μ m) ^ 2 := by
        refine (hR_large n m hn hm hmn).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right ((min_le_right ε (1 / 4)).trans_eq (by norm_num))
          (sq_nonneg _)
      exact (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (sigma_nonneg _ _ _)) |>.trans_eq
        (Real.sqrt_sq (mul_nonneg (by norm_num) (sigma_nonneg _ _ _)))
    · have hBn_eq : B n = M_init := by simp only [B, hn, ↓reduceIte]
      rw [hBn_eq]
      exact hM_init m hm (hmn.trans ((Nat.lt_of_not_ge hn).le.trans (le_max_left _ _)))
  have hB_a1 : ∀ n : ℕ, sigma X μ 1 ≤
      2 * (∫ ω, |truncProcLeft X μ (B n) 0 ω| ^ (2 + δ') ∂μ) ^ (1 / (2 + δ')) := by
    intro n
    by_cases hn : N₁ ≤ n
    · exact sigma_one_le_two_rpow_norm_of_truncRight_half hX (hB_nn n) hδ'0
        (hB_var n 1 le_rfl (hN₁_pos.trans hn))
    · have hBn_eq : B n = M_init := by simp only [B, hn, ↓reduceIte]
      rw [hBn_eq]
      exact sigma_one_le_two_rpow_norm_of_truncRight_half hX (by linarith) hδ'0
        (hM_init 1 le_rfl (le_max_right _ _))
  obtain ⟨C_mom, hCmom_pos, hmom⟩ :=
    uniform_truncLeft_rpow_moment hX hδ'0 hδ'_small hB_nn hB_var hB_a1
  let K : ℝ := C_mom *
    ((2 : ℝ) ^ (3 + δ') * (∫ ω, X 0 ω ^ 2 ∂μ) * c_low ^ (-((2 + δ') / 2)) + 1)
  have hK_nn : 0 ≤ K := by
    have := hX.expect_sq_pos.le
    dsimp only [K]; positivity
  refine ⟨N₁, B, K, hK_nn, (fun n _ _ ↦ hB_nn n), ?_, ?_⟩
  · intro n hn hn1
    exact (hR_large n n hn hn1 le_rfl).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  · intro n hn hn1
    have hn_cut : N_cut ≤ n := (le_max_left _ _).trans hn
    obtain ⟨_, hArg_le, _, _, _⟩ := hN_cut n hn_cut
    have hsig_pos : 0 < sigma X μ n := hX.sigma_pos hn1
    have hsig_p_pos : 0 < sigma X μ n ^ (2 + δ') := Real.rpow_pos_of_pos hsig_pos _
    have hrew : (fun ω ↦ |partialSum (truncProcLeft X μ (B n)) n ω / sigma X μ n| ^ (2 + δ')) =
        fun ω ↦ (sigma X μ n ^ (2 + δ'))⁻¹ *
          |partialSum (truncProcLeft X μ (B n)) n ω| ^ (2 + δ') := by
      ext ω
      rw [abs_div, abs_of_pos hsig_pos, Real.div_rpow (abs_nonneg _) hsig_pos.le,
        inv_mul_eq_div]
    rw [hrew, integral_const_mul, inv_mul_eq_div, div_le_iff₀ hsig_p_pos]
    have hBn_eq : B n = truncArg X μ ellUnder k₀ δ n := by simp only [B, hn, ↓reduceIte]
    have hBn_le_δ' : B n ≤ truncArg X μ ellUnder k₀ δ' n := hBn_eq ▸ hArg_le
    have hBn_rpow_le : B n ^ δ' ≤ truncArg X μ ellUnder k₀ δ' n ^ δ' :=
      Real.rpow_le_rpow (hB_nn n) hBn_le_δ' hδ'0.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hDelta_pos : 0 < hDelta X μ δ' n := by rw [hDelta_def]; exact Real.exp_pos _
    have hD_pos : 0 < hD X μ ellUnder k₀ n := by rw [hD_def]; exact Real.exp_pos _
    have hprod_pos : 0 < hDelta X μ δ' n * hD X μ ellUnder k₀ n ^ ((2 + δ') / 4) := by positivity
    have hArg_rpow_eq : truncArg X μ ellUnder k₀ δ' n ^ δ' =
        (n : ℝ) ^ (δ' / 2) * (hDelta X μ δ' n)⁻¹ * hD X μ ellUnder k₀ n ^ (-((2 + δ') / 4)) := by
      dsimp only [truncArg]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hprod_pos.le,
        show (-(1 / δ')) * δ' = (-1 : ℝ) by field_simp [hδ'0.ne'],
        Real.rpow_neg_one, mul_inv, ← Real.rpow_neg hD_pos.le,
        show (1 / 2 : ℝ) * δ' = δ' / 2 by ring, mul_assoc]
    have h_low_pow : c_low ^ ((2 + δ') / 2) *
        ((n : ℝ) * (n : ℝ) ^ (δ' / 2) * hD X μ ellUnder k₀ n ^ (-((2 + δ') / 4))) ≤
        sigma X μ n ^ (2 + δ') := by
      have h1 : c_low * (n : ℝ) * hD X μ ellUnder k₀ n ^ (-(1 / 2 : ℝ)) ≤ sigma X μ n ^ 2 :=
        hlow_all n hn1
      have hp_half : 0 ≤ (2 + δ') / 2 := by positivity
      have h2 := Real.rpow_le_rpow (by positivity) h1 hp_half
      have hrhs : (sigma X μ n ^ 2) ^ ((2 + δ') / 2) = sigma X μ n ^ (2 + δ') := by
        rw [← Real.rpow_natCast (sigma X μ n) 2, ← Real.rpow_mul hsig_pos.le]
        congr 1; push_cast; ring
      have hlhs : (c_low * (n : ℝ) * hD X μ ellUnder k₀ n ^ (-(1 / 2 : ℝ))) ^ ((2 + δ') / 2) =
          c_low ^ ((2 + δ') / 2) *
            ((n : ℝ) * (n : ℝ) ^ (δ' / 2) * hD X μ ellUnder k₀ n ^ (-((2 + δ') / 4))) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hclow_pos.le hn_pos.le,
          ← Real.rpow_mul hD_pos.le]
        have hn_eq : (n : ℝ) ^ ((2 + δ') / 2) = (n : ℝ) * (n : ℝ) ^ (δ' / 2) := by
          conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [hn_eq]
        have hD_exp : (-(1 / 2 : ℝ)) * ((2 + δ') / 2) = -((2 + δ') / 4) := by ring
        rw [hD_exp]
        ring
      rwa [hlhs, hrhs] at h2
    have h_cancel_clow : c_low ^ (-((2 + δ') / 2)) * c_low ^ ((2 + δ') / 2) = 1 := by
      rw [← Real.rpow_add hclow_pos, neg_add_cancel, Real.rpow_zero]
    have hn_delta_B : (n : ℝ) * hDelta X μ δ' n * B n ^ δ' ≤
        c_low ^ (-((2 + δ') / 2)) * sigma X μ n ^ (2 + δ') := by
      have h1 : (n : ℝ) * hDelta X μ δ' n * B n ^ δ' ≤
          (n : ℝ) * hDelta X μ δ' n * truncArg X μ ellUnder k₀ δ' n ^ δ' := by gcongr
      have h2 : (n : ℝ) * hDelta X μ δ' n * truncArg X μ ellUnder k₀ δ' n ^ δ' =
          (n : ℝ) * (n : ℝ) ^ (δ' / 2) * hD X μ ellUnder k₀ n ^ (-((2 + δ') / 4)) := by
        rw [hArg_rpow_eq]
        have hd_cancel : hDelta X μ δ' n * (hDelta X μ δ' n)⁻¹ = 1 :=
          mul_inv_cancel₀ hDelta_pos.ne'
        calc
          (n : ℝ) * hDelta X μ δ' n *
              ((n : ℝ) ^ (δ' / 2) * (hDelta X μ δ' n)⁻¹ * hD X μ ellUnder k₀ n ^ (-((2 + δ') / 4)))
              = (n : ℝ) * (n : ℝ) ^ (δ' / 2) * (hDelta X μ δ' n * (hDelta X μ δ' n)⁻¹) *
                  hD X μ ellUnder k₀ n ^ (-((2 + δ') / 4)) := by ring
          _ = (n : ℝ) * (n : ℝ) ^ (δ' / 2) * hD X μ ellUnder k₀ n ^ (-((2 + δ') / 4)) := by
                rw [hd_cancel, mul_one]
      have h3 := mul_le_mul_of_nonneg_left h_low_pow
        (Real.rpow_nonneg hclow_pos.le (-((2 + δ') / 2)))
      rw [← mul_assoc, h_cancel_clow, one_mul] at h3
      exact h1.trans (h2 ▸ h3)
    have hL_pt := truncProcLeft_rpow_integral_le hX hδ'0 (hB_nn n)
    have hL_term : (n : ℝ) * hDelta X μ δ' n *
        (∫ ω, |truncProcLeft X μ (B n) 0 ω| ^ (2 + δ') ∂μ) ≤
        ((2 : ℝ) ^ (3 + δ') * (∫ ω, X 0 ω ^ 2 ∂μ) * c_low ^ (-((2 + δ') / 2))) *
          sigma X μ n ^ (2 + δ') := by
      have h1 : (n : ℝ) * hDelta X μ δ' n *
          (∫ ω, |truncProcLeft X μ (B n) 0 ω| ^ (2 + δ') ∂μ) ≤
          (n : ℝ) * hDelta X μ δ' n *
            ((2 : ℝ) ^ (3 + δ') * B n ^ δ' * ∫ ω, X 0 ω ^ 2 ∂μ) := by gcongr
      have h2 : (n : ℝ) * hDelta X μ δ' n *
          ((2 : ℝ) ^ (3 + δ') * B n ^ δ' * ∫ ω, X 0 ω ^ 2 ∂μ) =
          ((2 : ℝ) ^ (3 + δ') * ∫ ω, X 0 ω ^ 2 ∂μ) * ((n : ℝ) * hDelta X μ δ' n * B n ^ δ') := by
        ring
      have hX2_nn := hX.expect_sq_pos.le
      calc
        (n : ℝ) * hDelta X μ δ' n * (∫ ω, |truncProcLeft X μ (B n) 0 ω| ^ (2 + δ') ∂μ)
            ≤ ((2 : ℝ) ^ (3 + δ') * ∫ ω, X 0 ω ^ 2 ∂μ) *
                ((n : ℝ) * hDelta X μ δ' n * B n ^ δ') := h1.trans_eq h2
        _ ≤ ((2 : ℝ) ^ (3 + δ') * ∫ ω, X 0 ω ^ 2 ∂μ) *
              (c_low ^ (-((2 + δ') / 2)) * sigma X μ n ^ (2 + δ')) := by gcongr
        _ = ((2 : ℝ) ^ (3 + δ') * (∫ ω, X 0 ω ^ 2 ∂μ) * c_low ^ (-((2 + δ') / 2))) *
              sigma X μ n ^ (2 + δ') := by ring
    calc
      ∫ ω, |partialSum (truncProcLeft X μ (B n)) n ω| ^ (2 + δ') ∂μ
          ≤ C_mom * ((n : ℝ) * hDelta X μ δ' n *
              (∫ ω, |truncProcLeft X μ (B n) 0 ω| ^ (2 + δ') ∂μ) +
              sigma X μ n ^ (2 + δ')) := hmom n hn1
      _ ≤ C_mom * (((2 : ℝ) ^ (3 + δ') * (∫ ω, X 0 ω ^ 2 ∂μ) * c_low ^ (-((2 + δ') / 2))) *
              sigma X μ n ^ (2 + δ') + sigma X μ n ^ (2 + δ')) := by gcongr
      _ = K * sigma X μ n ^ (2 + δ') := by dsimp only [K]; ring

end Papers.arxiv_2609_04638


