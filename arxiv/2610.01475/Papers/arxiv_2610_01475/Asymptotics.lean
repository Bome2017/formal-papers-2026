module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Birken and Niklas Kotarsky, "Dirichlet--Neumann waveform relaxation for heterogeneous heat
equations: fully discrete l^2 analysis", arXiv:2610.01475v1, https://arxiv.org/abs/2610.01475v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_01475/README.md. -/

public import Papers.arxiv_2610_01475.ConvergenceFactor
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Basic

/-!
# Asymptotic Regimes of the Fully Discrete Convergence Factor and Case Studies

This module formalizes the small-CFL ($|s_m| \gg 1$) and large-CFL ($|s_m| \ll 1$) asymptotics of
$\hat{\rho}_{FD}^{IE}$ (Theorem 2), the large-$\Delta t$ consistency limit, the constant-rate
minimax infimum identity (Remark 3), and the `Simple` and `Air-Steel` parameter benchmarks.

## Main declarations

* `Papers.arxiv_2610_01475.tendsto_mul_subdomainTransferAux_atTop`,
  `Papers.arxiv_2610_01475.tendsto_dnwrFDConvFactor_of_spatialFreqParam_atTop`,
  `Papers.arxiv_2610_01475.tendsto_dnwrFDConvFactor_dt_nhdsGT_zero`,
  `Papers.arxiv_2610_01475.tendstoUniformlyOn_dnwrFDConvFactor_pi_dt_nhdsGT_zero`
* `Papers.arxiv_2610_01475.tendstoUniformlyOn_dnwrFDConvFactor_mesh_atTop`,
  `Papers.arxiv_2610_01475.tendsto_dnwrFDConvFactor_mesh_atTop`,
  `Papers.arxiv_2610_01475.tendstoUniformlyOn_timeDiscConvFactor_dt_atTop`,
  `Papers.arxiv_2610_01475.tendstoUniformlyOn_dnwrFDConvFactor_dt_atTop`
* `Papers.arxiv_2610_01475.sInf_exp_mul_sSup_const_eq`,
  `Papers.arxiv_2610_01475.sInf_exp_mul_sSup_smallCFL_eq`
* `Papers.arxiv_2610_01475.simpleCase_optimalRelaxationParam`,
  `Papers.arxiv_2610_01475.simpleCase_smallCFLRate`,
  `Papers.arxiv_2610_01475.simpleCase_cfl_values`,
  `Papers.arxiv_2610_01475.airSteel_optimalRelaxationParam_mem`,
  `Papers.arxiv_2610_01475.airSteel_smallCFL_table_bounds`

## Source correspondence

* `analysisOfFullyDiscEst.tex`:
  * Theorem 2 (`\label{thm:assymptoticsRhoFD}`, lines 11--58):
    `tendsto_dnwrFDConvFactor_of_spatialFreqParam_atTop`,
    `tendsto_dnwrFDConvFactor_dt_nhdsGT_zero`,
    `tendstoUniformlyOn_dnwrFDConvFactor_mesh_atTop`, `tendsto_dnwrFDConvFactor_mesh_atTop`.
  * Remark 3 (`\label{rem:large}`, `\eqref{eq:approx}`, lines 71--80):
    `sInf_exp_mul_sSup_const_eq`, `sInf_exp_mul_sSup_smallCFL_eq`.
  * Large-$\Delta t$ consistency limit (lines 84--86):
    `tendstoUniformlyOn_timeDiscConvFactor_dt_atTop`,
    `tendstoUniformlyOn_dnwrFDConvFactor_dt_atTop`.
* `experiments.tex`:
  * `Simple` and `Air-Steel` parameter values and Table 1 rates (lines 9--81):
    `simpleCase_optimalRelaxationParam`, `simpleCase_smallCFLRate`, `simpleCase_cfl_values`,
    `airSteel_optimalRelaxationParam_mem`, `airSteel_smallCFL_table_bounds`.
-/

@[expose] public section

open Complex Filter
open scoped Nat Topology Uniformity

namespace Papers.arxiv_2610_01475

private lemma sinh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.sinh z ≠ 0 := by
  intro h; have h2 : Complex.exp z - Complex.exp (-z) = 0 := by rw [← Complex.two_sinh, h, mul_zero]
  have hn := congrArg norm (sub_eq_zero.mp h2)
  rw [Complex.norm_exp, Complex.norm_exp, neg_re, Real.exp_eq_exp] at hn; linarith
private lemma cosh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.cosh z ≠ 0 := by
  intro h; have h2 : Complex.exp z + Complex.exp (-z) = 0 := by rw [← Complex.two_cosh, h, mul_zero]
  have hn : ‖Complex.exp z‖ = ‖Complex.exp (-z)‖ := by
    simpa using congrArg norm (eq_neg_of_add_eq_zero_left h2)
  rw [Complex.norm_exp, Complex.norm_exp, neg_re, Real.exp_eq_exp] at hn; linarith
private lemma re_cpow_half_pos {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    0 < (s ^ (1 / 2 : ℂ)).re := by
  have habs := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hs)
  rw [Complex.cpow_def_of_ne_zero hs0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log s * (1 / 2 : ℂ)).im = s.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  rw [him]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
private lemma re_one_sub_exp_neg_div_nonneg {z : ℂ} {Δt : ℝ} (hz : 0 ≤ z.re) (hΔt : 0 < Δt) :
    0 ≤ ((1 - Complex.exp (-z)) / (Δt : ℂ)).re := by
  have hexp : (Complex.exp (-z)).re ≤ 1 := (Complex.re_le_norm _).trans (by
    rw [Complex.norm_exp, neg_re, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))
  rw [Complex.div_ofReal_re, sub_re, one_re]; exact div_nonneg (sub_nonneg.mpr hexp) hΔt.le
private lemma norm_one_sub_exp_neg_le_two {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - Complex.exp (-z)‖ ≤ 2 := by
  have hexp : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp, neg_re]; exact Real.exp_le_one_iff.mpr (by linarith)
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  rw [sq, ← Complex.cpow_add _ _ hz]; norm_num
private lemma tendstoUniformlyOn_div_of_compact {ι α : Type*} {l : Filter ι} [TopologicalSpace α]
    {s : Set α} (hs : IsCompact s) {F₁ F₂ : ι → α → ℂ} {f₁ f₂ : α → ℂ}
    (hF₁ : TendstoUniformlyOn F₁ f₁ l s) (hF₂ : TendstoUniformlyOn F₂ f₂ l s)
    (hf₁_cont : ContinuousOn f₁ s) (hf₂_cont : ContinuousOn f₂ s) (hf₁_ne : ∀ x ∈ s, f₁ x ≠ 0) :
    TendstoUniformlyOn (fun i x ↦ F₂ i x / F₁ i x) (fun x ↦ f₂ x / f₁ x) l s := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne; · simp [tendstoUniformlyOn_empty]
  obtain ⟨x₀, hx₀, hmin⟩ := hs.exists_isMinOn hs_ne hf₁_cont.norm
  obtain ⟨x₁, -, hmax⟩ := hs.exists_isMaxOn hs_ne hf₂_cont.norm
  set δ := ‖f₁ x₀‖; set M := ‖f₂ x₁‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hf₁_ne x₀ hx₀); have hM : 0 ≤ M := norm_nonneg _
  rw [Metric.tendstoUniformlyOn_iff] at hF₁ hF₂ ⊢; intro ε hε
  set η := min (δ / 2) (ε * δ ^ 2 / (2 * (δ + M + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [hF₁ η hη, hF₂ η hη] with i hi₁ hi₂ x hx
  have h1_ge : δ ≤ ‖f₁ x‖ := hmin hx; have h2_le : ‖f₂ x‖ ≤ M := hmax hx
  have hi₁' : ‖F₁ i x - f₁ x‖ < η := by simpa [dist_eq_norm, norm_sub_rev] using hi₁ x hx
  have hi₂' : ‖F₂ i x - f₂ x‖ < η := by simpa [dist_eq_norm, norm_sub_rev] using hi₂ x hx
  have hF₁_ge : δ / 2 ≤ ‖F₁ i x‖ := by
    have htri := norm_le_norm_sub_add (f₁ x) (F₁ i x); rw [norm_sub_rev] at htri
    linarith [min_le_left (δ / 2) (ε * δ ^ 2 / (2 * (δ + M + 1)))]
  have hF₁_ne : F₁ i x ≠ 0 := norm_pos_iff.mp (by linarith); have hf₁_ne' := hf₁_ne x hx
  rw [dist_eq_norm, norm_sub_rev, show F₂ i x / F₁ i x - f₂ x / f₁ x =
    ((F₂ i x - f₂ x) * f₁ x - f₂ x * (F₁ i x - f₁ x)) / (F₁ i x * f₁ x) by
    field_simp [hF₁_ne, hf₁_ne']; ring, norm_div, norm_mul]
  have hnum : ‖(F₂ i x - f₂ x) * f₁ x - f₂ x * (F₁ i x - f₁ x)‖ ≤ η * (‖f₁ x‖ + M) := by
    have htri := (norm_sub_le ((F₂ i x - f₂ x) * f₁ x) (f₂ x * (F₁ i x - f₁ x))).trans
      (by rw [norm_mul, norm_mul])
    have ha := add_le_add (mul_le_mul_of_nonneg_right hi₂'.le (norm_nonneg (f₁ x)))
      (mul_le_mul h2_le hi₁'.le (norm_nonneg _) hM); linarith
  have hdiv : ‖(F₂ i x - f₂ x) * f₁ x - f₂ x * (F₁ i x - f₁ x)‖ / (‖F₁ i x‖ * ‖f₁ x‖) ≤
      (η * 2 * (δ + M)) / δ ^ 2 := by
    refine (div_le_div₀ (by positivity) hnum (by positivity)
      (mul_le_mul_of_nonneg_right hF₁_ge (norm_nonneg _))).trans ?_
    rw [show (η * (‖f₁ x‖ + M)) / (δ / 2 * ‖f₁ x‖) = (η * 2 / δ) * ((‖f₁ x‖ + M) / ‖f₁ x‖) by
      field_simp [hδ.ne', norm_ne_zero_iff.mpr hf₁_ne'],
      show (η * 2 * (δ + M)) / δ ^ 2 = (η * 2 / δ) * (1 + M / δ) by field_simp [hδ.ne']]
    gcongr; rw [add_div, div_self (norm_ne_zero_iff.mpr hf₁_ne')]; gcongr
  have hmul := mul_le_mul_of_nonneg_right (min_le_right (δ / 2) (ε * δ ^ 2 / (2 * (δ + M + 1))))
    (by positivity : 0 ≤ 2 * (δ + M))
  have hp : 0 < ε * δ ^ 2 / (2 * (δ + M + 1)) * 2 := by positivity
  have hlt : (η * 2 * (δ + M)) / δ ^ 2 <
      (ε * δ ^ 2 / (2 * (δ + M + 1))) * 2 * (δ + M + 1) / δ ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  rw [show (ε * δ ^ 2 / (2 * (δ + M + 1))) * 2 * (δ + M + 1) / δ ^ 2 = ε by
    field_simp [hδ.ne', show δ + M + 1 ≠ 0 by positivity]] at hlt; linarith
private lemma two_mul_spatialFreqParam_eq {αm lamm Δxm Δt : ℝ} (hlamm : lamm ≠ 0) (hΔt : Δt ≠ 0)
    (z : ℂ) : 2 * spatialFreqParam αm lamm Δxm Δt z =
      ((αm : ℂ) * (1 - Complex.exp (-z)) / (lamm : ℂ)) * ((Δxm ^ 2 / Δt : ℝ) : ℂ) := by
  rw [spatialFreqParam_def]; push_cast
  field_simp [ofReal_ne_zero.mpr hlamm, ofReal_ne_zero.mpr hΔt]

/-! ### High-frequency / small-CFL asymptotics -/

private lemma tendsto_inv_cobounded_zero :
    Tendsto (fun σ : ℂ ↦ σ⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun σ : ℂ ↦ ‖σ‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  simpa only [norm_inv] using h
private lemma tendsto_two_add_div_self_cobounded :
    Tendsto (fun σ : ℂ ↦ (2 + σ) / σ) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hlim := (tendsto_const_nhds (x := (2 : ℂ)).mul tendsto_inv_cobounded_zero).add
    (tendsto_const_nhds (x := (1 : ℂ)))
  rw [mul_zero, zero_add] at hlim; refine hlim.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with σ hσ
  field_simp [norm_pos_iff.mp hσ]
private lemma tendsto_chebRec_div_pow_cobounded (f : ℕ → ℂ → ℂ)
    (hf_rec : ∀ n σ, f (n + 2) σ = (2 + σ) * f (n + 1) σ - f n σ)
    (hf1 : Tendsto (fun σ : ℂ ↦ f 1 σ / σ) (Bornology.cobounded ℂ) (𝓝 1))
    (hf2 : Tendsto (fun σ : ℂ ↦ f 2 σ / σ ^ 2) (Bornology.cobounded ℂ) (𝓝 1))
    {n : ℕ} (hn : 1 ≤ n) : Tendsto (fun σ : ℂ ↦ f n σ / σ ^ n) (Bornology.cobounded ℂ) (𝓝 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n; · omega
    · simpa using hf1
    · exact hf2
    · have ih1 := ih (n + 2) (by omega) (by omega); have ih0 := ih (n + 1) (by omega) (by omega)
      have hsq : Tendsto (fun σ : ℂ ↦ (σ⁻¹) ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
        simpa using tendsto_inv_cobounded_zero.pow 2
      have hlim := (tendsto_two_add_div_self_cobounded.mul ih1).sub (hsq.mul ih0)
      rw [one_mul, zero_mul, sub_zero] at hlim; refine hlim.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with σ hσ
      rw [hf_rec (n + 1) σ, pow_succ _ (n + 2), pow_succ _ (n + 1)]
      field_simp [norm_pos_iff.mp hσ]
/-- High-argument asymptotic of `subdomainTransferAux`: `σ * subdomainTransferAux n σ → 1`. -/
theorem tendsto_mul_subdomainTransferAux_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun σ : ℂ ↦ σ * subdomainTransferAux n σ) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hsq : Tendsto (fun σ : ℂ ↦ (σ⁻¹) ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa using tendsto_inv_cobounded_zero.pow 2
  have hP1 : Tendsto (fun σ : ℂ ↦ chebSecondShift 2 σ / σ) (Bornology.cobounded ℂ) (𝓝 1) :=
    tendsto_two_add_div_self_cobounded.congr fun σ ↦ by
      rw [chebSecondShift_succ_succ 0, chebSecondShift_one, chebSecondShift_zero, sub_zero, mul_one]
  have hP2 : Tendsto (fun σ : ℂ ↦ chebSecondShift 3 σ / σ ^ 2) (Bornology.cobounded ℂ) (𝓝 1) := by
    have hlim := (tendsto_two_add_div_self_cobounded.pow 2).sub hsq
    rw [one_pow, sub_zero] at hlim; refine hlim.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with σ hσ
    rw [chebSecondShift_succ_succ 1, chebSecondShift_succ_succ 0, chebSecondShift_one,
      chebSecondShift_zero, sub_zero]; field_simp [norm_pos_iff.mp hσ]
  have hP : Tendsto (fun σ : ℂ ↦ chebSecondShift n σ / σ ^ (n - 1))
      (Bornology.cobounded ℂ) (𝓝 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases m with _ | m; · simp
    simpa only [Nat.add_sub_cancel] using
      tendsto_chebRec_div_pow_cobounded (fun k σ ↦ chebSecondShift (k + 1) σ)
        (fun k σ ↦ chebSecondShift_succ_succ (k + 1) σ) hP1 hP2 (by omega : 1 ≤ m + 1)
  have hQ1 : Tendsto (fun σ : ℂ ↦ chebFirstShift 1 σ / σ) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa [chebFirstShift_one] using tendsto_two_add_div_self_cobounded
  have hQ2 : Tendsto (fun σ : ℂ ↦ chebFirstShift 2 σ / σ ^ 2) (Bornology.cobounded ℂ) (𝓝 1) := by
    have hlim := (tendsto_two_add_div_self_cobounded.pow 2).sub
      (tendsto_const_nhds (x := (2 : ℂ)).mul hsq)
    rw [one_pow, mul_zero, sub_zero] at hlim; refine hlim.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with σ hσ
    rw [chebFirstShift_succ_succ 0, chebFirstShift_one, chebFirstShift_zero]
    field_simp [norm_pos_iff.mp hσ]
  have hQ := tendsto_chebRec_div_pow_cobounded chebFirstShift chebFirstShift_succ_succ hQ1 hQ2 hn
  have hdiv := hP.div hQ one_ne_zero; rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with σ hσ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only [Pi.div_apply]; simp only [Nat.add_sub_cancel, subdomainTransferAux_def]
  rw [pow_succ _ m]; field_simp [norm_pos_iff.mp hσ]
private lemma norm_dnwrFDConvFactor_sub_smallCFL_le {α₁ α₂ lam₁ lam₂ a b Δt θ δ : ℝ}
    {n₁ n₂ : ℕ} {z : ℂ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hδ : δ ≤ 1 / 2)
    (hexp : 1 - Complex.exp (-z) ≠ 0)
    (h1 : ‖(2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt z) *
        subdomainTransferAux n₁ (2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt z) - 1‖ ≤ δ)
    (h2 : ‖(2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt z) *
        subdomainTransferAux n₂ (2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt z) - 1‖ ≤ δ) :
    ‖dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ z -
        ((1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ)‖ ≤
      |θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ)))| * (4 * δ) := by
  set σ₁ := 2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt z
  set σ₂ := 2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt z
  set u := σ₂ * subdomainTransferAux n₂ σ₂; set v := σ₁ * subdomainTransferAux n₁ σ₁
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h2
  have hv_norm : 1 / 2 ≤ ‖v‖ := by
    have htri := norm_le_norm_sub_add (1 : ℂ) v; rw [norm_one, norm_sub_rev] at htri; linarith
  have hv_ne : v ≠ 0 := norm_pos_iff.mp (by linarith)
  have hquot : ‖u / v - 1‖ ≤ 4 * δ := by
    rw [show u / v - 1 = ((u - 1) - (v - 1)) / v by field_simp [hv_ne]; ring, norm_div]
    have hnum : ‖(u - 1) - (v - 1)‖ ≤ 2 * δ :=
      (norm_sub_le _ _).trans (by linarith [add_le_add h2 h1])
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hv_norm).trans_eq (by ring)
  have hdx₁ : a / (n₁ : ℝ) ≠ 0 := div_ne_zero ha.ne' (Nat.cast_ne_zero.mpr (by omega))
  have hdx₂ : b / (n₂ : ℝ) ≠ 0 := div_ne_zero hb.ne' (Nat.cast_ne_zero.mpr (by omega))
  have hσ₁_eq := two_mul_spatialFreqParam_eq (αm := α₁) (Δxm := a / (n₁ : ℝ)) hlam₁.ne' hΔt.ne' z
  have hσ₂_eq := two_mul_spatialFreqParam_eq (αm := α₂) (Δxm := b / (n₂ : ℝ)) hlam₂.ne' hΔt.ne' z
  have hσ₁_ne : σ₁ ≠ 0 := by
    change 2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt z ≠ 0; rw [hσ₁_eq]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hα₁.ne') hexp)
      (ofReal_ne_zero.mpr hlam₁.ne')) (ofReal_ne_zero.mpr (by positivity))
  have hσ₂_ne : σ₂ ≠ 0 := by
    change 2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt z ≠ 0; rw [hσ₂_eq]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hα₂.ne') hexp)
      (ofReal_ne_zero.mpr hlam₂.ne')) (ofReal_ne_zero.mpr (by positivity))
  have hratio : ((θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ) * (σ₂ / σ₁) =
      ((θ * (lam₁ * (b / (n₂ : ℝ))) / (lam₂ * (a / (n₁ : ℝ))) : ℝ) : ℂ) := by
    change ((θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ) *
        ((2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt z) /
          (2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt z)) = _
    rw [hσ₁_eq, hσ₂_eq]; push_cast
    field_simp [ofReal_ne_zero.mpr hα₁.ne', ofReal_ne_zero.mpr hα₂.ne',
      ofReal_ne_zero.mpr hlam₁.ne', ofReal_ne_zero.mpr hlam₂.ne',
      ofReal_ne_zero.mpr hdx₁, ofReal_ne_zero.mpr hdx₂, ofReal_ne_zero.mpr hΔt.ne', hexp]
  have hsub_eq : dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ z -
      ((1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ) =
      -((θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ) * (u / v - 1) := by
    rw [dnwrFDConvFactor_def, subdomainTransfer_def, subdomainTransfer_def]
    change ((1 - θ : ℝ) : ℂ) - _ * (subdomainTransferAux n₂ σ₂ / subdomainTransferAux n₁ σ₁) -
        ((1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ) = _
    rw [← hratio, show u / v = (σ₂ / σ₁) * (subdomainTransferAux n₂ σ₂ / subdomainTransferAux n₁ σ₁)
      from by dsimp [u, v]; field_simp [hσ₁_ne, hσ₂_ne]]; push_cast; ring
  rw [hsub_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hquot (abs_nonneg _)
/-- Along any filter where `0 < Δt i`, `0 ≤ (z i).re`, and `‖s₁‖, ‖s₂‖ → ∞`, `dnwrFDConvFactor`
tends to `1 - θ - θ * (α₁ * (a / n₁)) / (α₂ * (b / n₂))`. -/
theorem tendsto_dnwrFDConvFactor_of_spatialFreqParam_atTop {ι : Type*} {l : Filter ι}
    {Δt : ι → ℝ} {z : ι → ℂ} {α₁ α₂ lam₁ lam₂ a b : ℝ} (θ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ha : 0 < a) (hb : 0 < b) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hΔt : ∀ᶠ i in l, 0 < Δt i) (_hz : ∀ᶠ i in l, 0 ≤ (z i).re)
    (hs₁ : Tendsto (fun i ↦ ‖spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) (Δt i) (z i)‖) l atTop)
    (hs₂ : Tendsto (fun i ↦ ‖spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) (Δt i) (z i)‖) l atTop) :
    Tendsto (fun i ↦ dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b (Δt i) θ n₁ n₂ (z i)) l
      (𝓝 ((1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ)) := by
  let σ₁ : ι → ℂ := fun i ↦ 2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) (Δt i) (z i)
  let σ₂ : ι → ℂ := fun i ↦ 2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) (Δt i) (z i)
  have hf₁ := (tendsto_mul_subdomainTransferAux_atTop hn₁).comp
    ((tendsto_norm_atTop_iff_cobounded (f := σ₁)).mp
      (by simpa [σ₁, norm_mul] using hs₁.const_mul_atTop two_pos))
  have hf₂ := (tendsto_mul_subdomainTransferAux_atTop hn₂).comp
    ((tendsto_norm_atTop_iff_cobounded (f := σ₂)).mp
      (by simpa [σ₂, norm_mul] using hs₂.const_mul_atTop two_pos))
  rw [Metric.tendsto_nhds] at hf₁ hf₂ ⊢; intro ε hε
  set c := |θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ)))|
  set δ := min (1 / 2) (ε / (8 * (c + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [hΔt, hs₁.eventually_gt_atTop 0, hf₁ δ hδ_pos, hf₂ δ hδ_pos] with i hΔti h1p h1 h2
  have hexp_ne : 1 - Complex.exp (-z i) ≠ 0 := fun h ↦
    (norm_pos_iff.mp h1p) (by rw [spatialFreqParam_def, h, mul_zero, zero_div])
  rw [dist_eq_norm] at h1 h2 ⊢
  refine lt_of_le_of_lt (norm_dnwrFDConvFactor_sub_smallCFL_le (θ := θ) hα₁ hα₂ hlam₁ hlam₂ ha hb
    hΔti hn₁ hn₂ (min_le_left _ _) hexp_ne h1.le h2.le) ?_
  calc c * (4 * δ) ≤ c * (4 * (ε / (8 * (c + 1)))) := by gcongr; exact min_le_right _ _
    _ = (c / (c + 1)) * (ε / 2) := by field_simp [show c + 1 ≠ 0 by positivity]; ring
    _ < 1 * (ε / 2) := by gcongr; rw [div_lt_one (by positivity)]; linarith
    _ < ε := by linarith
private lemma one_sub_exp_neg_I_mul_ne_zero {ω : ℝ} (hω_mem : ω ∈ Set.Icc (-Real.pi) Real.pi)
    (hω : ω ≠ 0) : 1 - Complex.exp (-(Complex.I * (ω : ℂ))) ≠ 0 := by
  intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h).symm
  have him : -ω = (k : ℝ) * (2 * Real.pi) := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using congrArg Complex.im hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Int.cast_zero, zero_mul] at him; exact hω (by linarith)
  · have hpi := Real.pi_pos
    rcases Int.lt_or_gt_of_ne hk0 with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith [hω_mem.2, show ω ≥ 2 * Real.pi by nlinarith]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith [hω_mem.1, show ω ≤ -(2 * Real.pi) by nlinarith]
/-- For fixed `0 ≤ r` and nonzero `ω ∈ [-π, π]`, as `Δt → 0⁺`, `dnwrFDConvFactor` tends to
`1 - θ - θ * (α₁ * (a / n₁)) / (α₂ * (b / n₂))`. -/
theorem tendsto_dnwrFDConvFactor_dt_nhdsGT_zero {α₁ α₂ lam₁ lam₂ a b r ω : ℝ} (θ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hr : 0 ≤ r) (hω_mem : ω ∈ Set.Icc (-Real.pi) Real.pi) (hω : ω ≠ 0) :
    Tendsto (fun Δt : ℝ ↦
        dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ (((r * Δt : ℝ) : ℂ) + Complex.I * ω))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ)) := by
  have hnum : Tendsto (fun Δt : ℝ ↦ ‖1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * ω))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖1 - Complex.exp (-(Complex.I * (ω : ℂ)))‖) := by
    have hc : Continuous (fun Δt : ℝ ↦ ‖1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * ω))‖) :=
      by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hnum_pos : 0 < ‖1 - Complex.exp (-(Complex.I * (ω : ℂ)))‖ :=
    norm_pos_iff.mpr (one_sub_exp_neg_I_mul_ne_zero hω_mem hω)
  have hspatial (αm lamm Δxm : ℝ) (hαm : 0 < αm) (hlamm : 0 < lamm) (hΔxm : 0 < Δxm) :
      Tendsto (fun Δt : ℝ ↦
        ‖spatialFreqParam αm lamm Δxm Δt (((r * Δt : ℝ) : ℂ) + Complex.I * ω)‖)
        (𝓝[>] (0 : ℝ)) atTop := by
    refine ((tendsto_const_nhds (x := (αm * Δxm ^ 2) / (2 * lamm)).mul hnum).pos_mul_atTop
      (mul_pos (by positivity) hnum_pos) tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
    rw [spatialFreqParam_def, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    field_simp [hlamm.ne', hΔt.ne']
  have harg_re : ∀ᶠ Δt : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (((r * Δt : ℝ) : ℂ) + Complex.I * ω).re := by
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
      add_zero]; exact mul_nonneg hr hΔt.le
  exact tendsto_dnwrFDConvFactor_of_spatialFreqParam_atTop θ hα₁ hα₂ hlam₁ hlam₂ ha hb hn₁ hn₂
    self_mem_nhdsWithin harg_re (hspatial α₁ lam₁ (a / (n₁ : ℝ)) hα₁ hlam₁ (by positivity))
    (hspatial α₂ lam₂ (b / (n₂ : ℝ)) hα₂ hlam₂ (by positivity))
private lemma norm_two_mul_spatialFreqParam_pi_gt {αm lamm Δxm Δt R : ℝ} {z : ℂ}
    (hαm : 0 ≤ αm) (hlamm : 0 < lamm) (hΔt : 0 < Δt) (h1exp : 1 ≤ ‖1 - Complex.exp (-z)‖)
    (hΔt_lt : Δt < (αm * Δxm ^ 2) / (lamm * (max R 1 + 1))) :
    R < ‖2 * spatialFreqParam αm lamm Δxm Δt z‖ := by
  rw [two_mul_spatialFreqParam_eq hlamm.ne' hΔt.ne' z, norm_mul, norm_div, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hαm, Real.norm_of_nonneg hlamm.le, Real.norm_of_nonneg (by positivity)]
  have hR1 : max R 1 + 1 ≤ (αm * Δxm ^ 2) / (lamm * Δt) := by
    rw [le_div_iff₀ (mul_pos hlamm hΔt)]
    rw [lt_div_iff₀ (mul_pos hlamm (by positivity))] at hΔt_lt; linarith
  have hge : max R 1 + 1 ≤ (αm * ‖1 - Complex.exp (-z)‖ / lamm) * (Δxm ^ 2 / Δt) := by
    calc max R 1 + 1 ≤ (αm * Δxm ^ 2) / (lamm * Δt) := hR1
      _ ≤ (αm * ‖1 - Complex.exp (-z)‖ / lamm) * (Δxm ^ 2 / Δt) := by
        have := mul_le_mul_of_nonneg_left h1exp (show 0 ≤ αm * Δxm ^ 2 / (lamm * Δt) by positivity)
        convert this using 1 <;> ring
  linarith [le_max_left R 1]
/-- At `ω = π`, as `Δt → 0⁺`, `dnwrFDConvFactor` converges uniformly over `r ∈ Set.Ici (0 : ℝ)`
to `1 - θ - θ * (α₁ * (a / n₁)) / (α₂ * (b / n₂))`. -/
theorem tendstoUniformlyOn_dnwrFDConvFactor_pi_dt_nhdsGT_zero {α₁ α₂ lam₁ lam₂ a b : ℝ} (θ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    TendstoUniformlyOn
      (fun (Δt r : ℝ) ↦ dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
        (((r * Δt : ℝ) : ℂ) + Complex.I * Real.pi))
      (fun _ ↦ ((1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (Set.Ici (0 : ℝ)) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set c := |θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ)))|
  set δ := min (1 / 2) (ε / (8 * (c + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hlim₁ := Metric.tendsto_nhds.mp (tendsto_mul_subdomainTransferAux_atTop hn₁) δ hδ_pos
  have hlim₂ := Metric.tendsto_nhds.mp (tendsto_mul_subdomainTransferAux_atTop hn₂) δ hδ_pos
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hlim₁ hlim₂
  obtain ⟨R₁, -, hR₁⟩ := hlim₁; obtain ⟨R₂, -, hR₂⟩ := hlim₂; set R := max (max R₁ R₂) 1
  have hdx₁ : 0 < a / (n₁ : ℝ) := div_pos ha (Nat.cast_pos.mpr hn₁)
  have hdx₂ : 0 < b / (n₂ : ℝ) := div_pos hb (Nat.cast_pos.mpr hn₂)
  set Δt₀ := min ((α₁ * (a / (n₁ : ℝ)) ^ 2) / (lam₁ * (R + 1)))
    ((α₂ * (b / (n₂ : ℝ)) ^ 2) / (lam₂ * (R + 1)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) : 0 < Δt₀)]
    with Δt hΔt r _
  set z : ℂ := ((r * Δt : ℝ) : ℂ) + Complex.I * Real.pi
  have hexp_eq : 1 - Complex.exp (-z) = ((1 + Real.exp (-(r * Δt)) : ℝ) : ℂ) := by
    have h1 : -z = ((-(r * Δt) : ℝ) : ℂ) + (-(Real.pi * Complex.I)) := by dsimp [z]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      ← Complex.ofReal_exp]; push_cast; ring
  have h1exp_ge : 1 ≤ ‖1 - Complex.exp (-z)‖ := by
    rw [hexp_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Real.exp_pos (-(r * Δt))]
  have hR₁_le : max R₁ 1 ≤ R := max_le (le_trans (le_max_left R₁ R₂) (le_max_left _ 1))
    (le_max_right _ 1)
  have hR₂_le : max R₂ 1 ≤ R := max_le (le_trans (le_max_right R₁ R₂) (le_max_left _ 1))
    (le_max_right _ 1)
  have hnorm_σ₁ := norm_two_mul_spatialFreqParam_pi_gt (Δxm := a / (n₁ : ℝ)) (R := R₁) hα₁.le
    hlam₁ hΔt.1 h1exp_ge (lt_of_lt_of_le hΔt.2 ((min_le_left _ _).trans (by gcongr)))
  have hnorm_σ₂ := norm_two_mul_spatialFreqParam_pi_gt (Δxm := b / (n₂ : ℝ)) (R := R₂) hα₂.le
    hlam₂ hΔt.1 h1exp_ge (lt_of_lt_of_le hΔt.2 ((min_le_right _ _).trans (by gcongr)))
  have h1 := (hR₁ hnorm_σ₁.le).le; have h2 := (hR₂ hnorm_σ₂.le).le
  rw [dist_eq_norm] at h1 h2 ⊢; rw [norm_sub_rev]
  refine lt_of_le_of_lt (norm_dnwrFDConvFactor_sub_smallCFL_le (θ := θ) hα₁ hα₂ hlam₁ hlam₂ ha hb
    hΔt.1 hn₁ hn₂ (min_le_left _ _) (norm_pos_iff.mp (by linarith)) h1 h2) ?_
  calc c * (4 * δ) ≤ c * (4 * (ε / (8 * (c + 1)))) := by gcongr; exact min_le_right _ _
    _ = (c / (c + 1)) * (ε / 2) := by field_simp [show c + 1 ≠ 0 by positivity]; ring
    _ < 1 * (ε / 2) := by gcongr; rw [div_lt_one (by positivity)]; linarith
    _ < ε := by linarith

/-! ### Mesh-refinement limit to `timeDiscConvFactor` and large-`Δt` consistency limit -/

private noncomputable def sinSeriesDiv (ζ : ℂ) : ℂ := ∑' k : ℕ, ζ ^ k / ((2 * k + 1)! : ℂ)
private noncomputable def cosSeriesSqrt (ζ : ℂ) : ℂ := ∑' k : ℕ, ζ ^ k / ((2 * k)! : ℂ)
private lemma summable_norm_div_even_factorial (R : ℝ) :
    Summable (fun k : ℕ ↦ ‖R‖ ^ k / ((2 * k)! : ℝ)) := by
  have hexp : Summable (fun k : ℕ ↦ (max ‖R‖ 1) ^ (2 * k) / ((2 * k)! : ℝ)) :=
    ((Real.summable_pow_div_factorial (max ‖R‖ 1)).comp_injective fun _ _ h ↦ by omega)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hexp
  gcongr; exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) k).trans
    (pow_le_pow_right₀ (le_max_right _ _) (by omega))
private lemma summable_norm_div_odd_factorial (R : ℝ) :
    Summable (fun k : ℕ ↦ ‖R‖ ^ k / ((2 * k + 1)! : ℝ)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by gcongr; omega)
    (summable_norm_div_even_factorial R)
private lemma sinSeriesDiv_mul_self (ξ : ℂ) : ξ * sinSeriesDiv (ξ ^ 2) = Complex.sinh ξ := by
  have hsum : HasSum (fun k : ℕ ↦ ξ * ((ξ ^ 2) ^ k / ((2 * k + 1)! : ℂ))) (Complex.sinh ξ) := by
    convert Complex.hasSum_sinh ξ using 1; ext k; rw [← pow_mul, ← mul_div_assoc, ← pow_succ']
  have hs : Summable (fun k : ℕ ↦ (ξ ^ 2) ^ k / ((2 * k + 1)! : ℂ)) :=
    (summable_norm_div_odd_factorial ‖ξ ^ 2‖).of_norm_bounded fun k ↦ by
      rw [norm_div, norm_pow, Complex.norm_natCast, Real.norm_of_nonneg (norm_nonneg _)]
  rw [sinSeriesDiv, ← hs.tsum_mul_left]; exact hsum.tsum_eq
private lemma cosSeriesSqrt_sq (ξ : ℂ) : cosSeriesSqrt (ξ ^ 2) = Complex.cosh ξ := by
  have hsum : HasSum (fun k : ℕ ↦ (ξ ^ 2) ^ k / ((2 * k)! : ℂ)) (Complex.cosh ξ) := by
    convert Complex.hasSum_cosh ξ using 1; ext k; rw [← pow_mul]
  exact hsum.tsum_eq
private lemma continuous_series_of_fact {g : ℕ → ℕ}
    (hsum : ∀ R : ℝ, Summable (fun k : ℕ ↦ ‖R‖ ^ k / ((g k)! : ℝ))) :
    Continuous (fun ζ : ℂ ↦ ∑' k : ℕ, ζ ^ k / ((g k)! : ℂ)) := by
  rw [continuous_iff_continuousAt]; intro ζ
  have hball : ContinuousOn (fun ζ : ℂ ↦ ∑' k : ℕ, ζ ^ k / ((g k)! : ℂ))
      (Metric.closedBall 0 (‖ζ‖ + 1)) := by
    refine continuousOn_tsum (fun _ ↦ by fun_prop) (hsum (‖ζ‖ + 1)) fun k w hw ↦ ?_
    simp only [Metric.mem_closedBall, dist_zero_right] at hw
    rw [norm_div, norm_pow, Complex.norm_natCast, Real.norm_of_nonneg (by positivity)]; gcongr
  exact hball.continuousAt (Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one)
    fun w hw ↦ by
    simp only [Metric.mem_ball, dist_eq_norm] at hw
    simp only [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (w - ζ) ζ; simp only [sub_add_cancel] at htri; linarith)
private lemma continuous_sinSeriesDiv : Continuous sinSeriesDiv :=
  continuous_series_of_fact (g := fun k ↦ 2 * k + 1) summable_norm_div_odd_factorial
private lemma continuous_cosSeriesSqrt : Continuous cosSeriesSqrt :=
  continuous_series_of_fact (g := fun k ↦ 2 * k) summable_norm_div_even_factorial
private lemma sinSeriesDiv_ne_zero_of_re_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    sinSeriesDiv ζ ≠ 0 := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · rw [sinSeriesDiv, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp
  · intro h; have hsh := sinSeriesDiv_mul_self (ζ ^ (1 / 2 : ℂ))
    rw [cpow_half_sq, h, mul_zero] at hsh
    exact sinh_ne_zero_of_re_pos (re_cpow_half_pos hζ hζ0) hsh.symm
private lemma cosSeriesSqrt_ne_zero_of_re_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    cosSeriesSqrt ζ ≠ 0 := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · rw [cosSeriesSqrt, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp
  · have hch := cosSeriesSqrt_sq (ζ ^ (1 / 2 : ℂ)); rw [cpow_half_sq] at hch; rw [hch]
    exact cosh_ne_zero_of_re_pos (re_cpow_half_pos hζ hζ0)
private lemma sinSeriesDiv_div_cosSeriesSqrt_eq_inv_mulCoth {c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : 0 ≤ s.re) :
    sinSeriesDiv (((c ^ 2 : ℝ) : ℂ) * s) / cosSeriesSqrt (((c ^ 2 : ℝ) : ℂ) * s) =
      (Complex.mulCoth ((c : ℂ) * s ^ (1 / 2 : ℂ)))⁻¹ := by
  set ξ : ℂ := (c : ℂ) * s ^ (1 / 2 : ℂ)
  have hsq : ξ ^ 2 = ((c ^ 2 : ℝ) : ℂ) * s := by
    dsimp [ξ]; rw [mul_pow, cpow_half_sq]; push_cast; ring
  rcases eq_or_ne s 0 with rfl | hs0
  · have hξ0 : ξ = 0 := by simp [ξ]
    rw [hξ0, Complex.mulCoth_zero, inv_one, mul_zero, sinSeriesDiv, cosSeriesSqrt,
      tsum_eq_single 0 (fun k hk ↦ by simp [hk]), tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp
  · have hξ_re : 0 < ξ.re := by simpa [ξ] using mul_pos hc (re_cpow_half_pos hs hs0)
    have hξ_ne : ξ ≠ 0 := by rintro h; simp [h] at hξ_re
    rw [← hsq, cosSeriesSqrt_sq, show sinSeriesDiv (ξ ^ 2) = Complex.sinh ξ / ξ from
      (eq_div_iff_mul_eq hξ_ne).mpr (by rw [mul_comm]; exact sinSeriesDiv_mul_self ξ),
      Complex.mulCoth_of_ne_zero hξ_ne, Complex.coth_def]
    field_simp [hξ_ne, sinh_ne_zero_of_re_pos hξ_re, cosh_ne_zero_of_re_pos hξ_re]
private lemma choose_cheb_rec (n k : ℕ) :
    Nat.choose (n + 2 + (k + 1)) (2 * (k + 1) + 1) +
        Nat.choose (n + (k + 1)) (2 * (k + 1) + 1) =
      2 * Nat.choose (n + 1 + (k + 1)) (2 * (k + 1) + 1) + Nat.choose (n + 1 + k) (2 * k + 1) := by
  set m := n + k + 1; set j := 2 * k + 1
  rw [show n + 2 + (k + 1) = m + 2 by omega, show n + 1 + (k + 1) = m + 1 by omega,
    show n + (k + 1) = m by omega, show 2 * (k + 1) + 1 = j + 2 by omega,
    show n + 1 + k = m by omega, Nat.choose_succ_succ (m + 1) (j + 1),
    Nat.choose_succ_succ m j, Nat.choose_succ_succ m (j + 1)]; ring
private lemma chebSecondShift_eq_sum_choose (n M : ℕ) (hM : n ≤ M) (σ : ℂ) :
    chebSecondShift n σ = ∑ k ∈ Finset.range M, (Nat.choose (n + k) (2 * k + 1) : ℂ) * σ ^ k := by
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    rcases n with _ | _ | n
    · refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rcases M with _ | M; · omega
      rw [Finset.sum_range_succ']
      have h0 : ∑ x ∈ Finset.range M,
          (Nat.choose (1 + (x + 1)) (2 * (x + 1) + 1) : ℂ) * σ ^ (x + 1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      simp [h0]
    · rcases M with _ | M; · omega
      rw [chebSecondShift_succ_succ, ih (n + 1) (by omega) (M + 1) (by omega),
        ih n (by omega) (M + 1) (by omega)]
      have htop : (Nat.choose ((n + 1) + M) (2 * M + 1) : ℂ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      have hshift : σ * ∑ k ∈ Finset.range (M + 1),
            (Nat.choose (n + 1 + k) (2 * k + 1) : ℂ) * σ ^ k =
          ∑ k ∈ Finset.range M, (Nat.choose (n + 1 + k) (2 * k + 1) : ℂ) * σ ^ (k + 1) := by
        rw [Finset.mul_sum, Finset.sum_range_succ, htop]; simp only [zero_mul, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
      have hs1 := Finset.sum_range_succ'
        (fun k ↦ (Nat.choose (n + 1 + k) (2 * k + 1) : ℂ) * σ ^ k) M
      have hs0 := Finset.sum_range_succ' (fun k ↦ (Nat.choose (n + k) (2 * k + 1) : ℂ) * σ ^ k) M
      have hs2 := Finset.sum_range_succ'
        (fun k ↦ (Nat.choose (n + 2 + k) (2 * k + 1) : ℂ) * σ ^ k) M
      rw [add_mul, hshift, hs1, mul_add, Finset.mul_sum, hs0, hs2]
      simp only [pow_zero, mul_one, mul_zero, zero_add, add_zero, Nat.choose_one_right,
        Nat.cast_add, Nat.cast_ofNat]
      have hsum_eq : ∑ k ∈ Finset.range M,
          ((2 : ℂ) * ((Nat.choose (n + 1 + (k + 1)) (2 * (k + 1) + 1) : ℂ) * σ ^ (k + 1)) +
            (Nat.choose (n + 1 + k) (2 * k + 1) : ℂ) * σ ^ (k + 1) -
            (Nat.choose (n + (k + 1)) (2 * (k + 1) + 1) : ℂ) * σ ^ (k + 1)) =
          ∑ k ∈ Finset.range M,
            (Nat.choose (n + 2 + (k + 1)) (2 * (k + 1) + 1) : ℂ) * σ ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hch := congrArg (Nat.cast (R := ℂ)) (choose_cheb_rec n k)
        push_cast at hch; linear_combination -σ ^ (k + 1) * hch
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_eq ⊢
      linear_combination hsum_eq
private lemma descFactorial_cheb_second (n k : ℕ) :
    ((Nat.descFactorial (n + k) (2 * k + 1) : ℕ) : ℝ) =
      (n : ℝ) * ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hkn : k + 1 < n
    · have h1 : Nat.descFactorial (n + (k + 1)) (2 * (k + 1) + 1) =
          (n + k + 1) * Nat.descFactorial (n + k) (2 * k + 1) * (n - (k + 1)) := by
        rw [show n + (k + 1) = (n + k) + 1 by omega,
          show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.succ_descFactorial_succ,
          Nat.descFactorial_succ, show n + k - (2 * k + 1) = n - (k + 1) by omega]; ring
      rw [h1]; push_cast; rw [Nat.cast_sub hkn.le, ih, Finset.prod_range_succ]; push_cast; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      rcases eq_or_ne n 0 with rfl | hn0; · simp
      have hzero : (n : ℝ) ^ 2 - (((n - 1 + 1 : ℕ) : ℝ)) ^ 2 = 0 := by
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)]; ring
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n - 1 < k + 1)) hzero, mul_zero]
private def chebFirstCoeff (n : ℕ) : ℕ → ℕ
  | 0 => 2 | k + 1 => Nat.choose (n + k) (2 * k + 2) + Nat.choose (n + k + 1) (2 * k + 2)
private lemma chebFirstShift_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) (σ : ℂ) :
    chebFirstShift n σ = ∑ k ∈ Finset.range (n + 1), (chebFirstCoeff n k : ℂ) * σ ^ k := by
  rw [← chebSecondShift_succ_sub_pred hn, chebSecondShift_eq_sum_choose (n + 1) (n + 1) le_rfl,
    chebSecondShift_eq_sum_choose (n - 1) (n + 1) (by omega),
    Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
  simp only [pow_zero, mul_one, mul_zero, zero_add, add_zero, chebFirstCoeff, Nat.choose_one_right]
  have hcast : ((n + 1 : ℕ) : ℂ) - ((n - 1 : ℕ) : ℂ) = 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; push_cast; ring
  have hsub : ∑ k ∈ Finset.range n, ((Nat.choose (n + 1 + (k + 1)) (2 * (k + 1) + 1) : ℂ) *
        σ ^ (k + 1) - (Nat.choose (n - 1 + (k + 1)) (2 * (k + 1) + 1) : ℂ) * σ ^ (k + 1)) =
      ∑ k ∈ Finset.range n, ((Nat.choose (n + k) (2 * k + 2) +
        Nat.choose (n + k + 1) (2 * k + 2) : ℕ) : ℂ) * σ ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : Nat.choose (n + 1 + (k + 1)) (2 * (k + 1) + 1) =
        Nat.choose (n - 1 + (k + 1)) (2 * (k + 1) + 1) +
          Nat.choose (n + k) (2 * k + 2) + Nat.choose (n + k + 1) (2 * k + 2) := by
      set m := n + k; set j := 2 * k + 2
      rw [show n + 1 + (k + 1) = m + 2 by omega, show n - 1 + (k + 1) = m by omega,
        show 2 * (k + 1) + 1 = j + 1 by omega, show n + k + 1 = m + 1 by omega,
        Nat.choose_succ_succ (m + 1) j, Nat.choose_succ_succ m j]; ring
    have hchC := congrArg (Nat.cast (R := ℂ)) hch
    push_cast at hchC ⊢; linear_combination σ ^ (k + 1) * hchC
  rw [Finset.sum_sub_distrib] at hsub; linear_combination hcast + hsub
private lemma descFactorial_cheb_first {n : ℕ} (_hn : 1 ≤ n) (k : ℕ) :
    ((chebFirstCoeff n k * (2 * k)! : ℕ) : ℝ) =
      2 * ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
  rcases k with _ | k; · simp [chebFirstCoeff]
  by_cases hkn : k < n
  · have hsum_df : chebFirstCoeff n (k + 1) * (2 * (k + 1))! =
        2 * n * Nat.descFactorial (n + k) (2 * k + 1) := by
      rw [chebFirstCoeff, add_mul, show 2 * (k + 1) = 2 * k + 2 by omega,
        mul_comm _ (2 * k + 2)!, mul_comm _ (2 * k + 2)!,
        ← Nat.descFactorial_eq_factorial_mul_choose (n + k) (2 * k + 2),
        ← Nat.descFactorial_eq_factorial_mul_choose (n + k + 1) (2 * k + 2),
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.descFactorial_succ (n + k),
        show n + k + 1 = (n + k) + 1 by omega, Nat.succ_descFactorial_succ,
        show n + k - (2 * k + 1) = n - (k + 1) by omega]
      have hle : k + 1 ≤ n := hkn; zify [hle]; ring
    rw [hsum_df]; push_cast; rw [descFactorial_cheb_second n k, Finset.prod_range_succ']
    push_cast; ring
  · have hnk : n < k + 1 := by omega
    rw [chebFirstCoeff, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      zero_add, zero_mul, Nat.cast_zero,
      Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by ring), mul_zero]
private noncomputable def chebWeight (a n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - ((j + a : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2)
private lemma chebWeight_mem_Icc {a n : ℕ} (ha : a ≤ 1) (hn : 1 ≤ n) (k : ℕ) :
    chebWeight a n k ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hkn : k + a ≤ n
  · have h0 : ∀ j ∈ Finset.range k, 0 ≤ 1 - ((j + a : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 := fun j hj ↦ by
      have hj1 : ((j + a : ℕ) : ℝ) ≤ n := by
        have := Finset.mem_range.mp hj; exact_mod_cast (by omega : j + a ≤ n)
      exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (by positivity))
    refine ⟨Finset.prod_nonneg h0, ?_⟩; clear hkn
    induction k with
    | zero => simp [chebWeight]
    | succ k ih =>
      rw [chebWeight, Finset.prod_range_succ]
      have h0' : ∀ j ∈ Finset.range k, 0 ≤ 1 - ((j + a : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
        fun j hj ↦ h0 j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      calc _ ≤ 1 * 1 := mul_le_mul (ih h0') (sub_le_self _ (by positivity))
            (h0 k (Finset.mem_range.mpr (Nat.lt_succ_self k))) zero_le_one
        _ = 1 := one_mul 1
  · have hz : 1 - ((n - a + a : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 = 0 := by
      rw [Nat.sub_add_cancel (by omega), div_self (by positivity), sub_self]
    rw [chebWeight, Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n - a < k)) hz]
    exact ⟨le_rfl, zero_le_one⟩
private lemma tendsto_chebWeight (a k : ℕ) :
    Tendsto (fun n : ℕ ↦ chebWeight a n k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [chebWeight]
  | succ k ih =>
    simp only [chebWeight, Finset.prod_range_succ] at ih ⊢
    have h0 : Tendsto (fun n : ℕ ↦ ((k + a : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using ih.mul (tendsto_const_nhds.sub h0)
private lemma chebWeight_mul_pow (a n k : ℕ) (hn : 1 ≤ n) :
    chebWeight a n k * (n : ℝ) ^ (2 * k) =
      ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - ((j + a : ℕ) : ℝ) ^ 2) := by
  have hc : ((n : ℝ) ^ 2) ^ k = ∏ _ ∈ Finset.range k, (n : ℝ) ^ 2 := by simp
  rw [chebWeight, pow_mul (n : ℝ) 2 k, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ by
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
private lemma chebSecondShift_div_nat_eq_tsum {n : ℕ} (hn : 1 ≤ n) (ζ : ℂ) :
    chebSecondShift n (ζ / (n : ℂ) ^ 2) / (n : ℂ) =
      ∑' k : ℕ, (chebWeight 1 n k : ℂ) * (ζ ^ k / ((2 * k + 1)! : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : chebSecondShift n (ζ / (n : ℂ) ^ 2) / (n : ℂ) =
      ∑ k ∈ Finset.range n, (chebWeight 1 n k : ℂ) * (ζ ^ k / ((2 * k + 1)! : ℂ)) := by
    rw [chebSecondShift_eq_sum_choose n n le_rfl, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : ((Nat.choose (n + k) (2 * k + 1) : ℕ) : ℝ) =
        ((n : ℝ) * ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2)) /
          ((2 * k + 1)! : ℝ) := by
      rw [← descFactorial_cheb_second n k, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    have hfacC := congrArg (fun r : ℝ ↦ (r : ℂ)) hfac
    have hwtC := congrArg (fun r : ℝ ↦ (r : ℂ)) (chebWeight_mul_pow 1 n k hn)
    push_cast at hfacC hwtC; rw [hfacC, ← hwtC, div_pow, ← pow_mul]
    field_simp [hnC, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k + 1))]
  rw [hsum]; refine (tsum_eq_sum fun k hk ↦ ?_).symm
  have hle : n ≤ k := by simpa [Finset.mem_range] using hk
  have hw0 : chebWeight 1 n k = 0 := Finset.prod_eq_zero
    (Finset.mem_range.mpr (by omega : n - 1 < k))
    (by rw [Nat.sub_add_cancel hn, div_self (by positivity), sub_self])
  simp [hw0]
private lemma chebFirstShift_div_two_eq_tsum {n : ℕ} (hn : 1 ≤ n) (ζ : ℂ) :
    chebFirstShift n (ζ / (n : ℂ) ^ 2) / 2 =
      ∑' k : ℕ, (chebWeight 0 n k : ℂ) * (ζ ^ k / ((2 * k)! : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : chebFirstShift n (ζ / (n : ℂ) ^ 2) / 2 =
      ∑ k ∈ Finset.range (n + 1), (chebWeight 0 n k : ℂ) * (ζ ^ k / ((2 * k)! : ℂ)) := by
    rw [chebFirstShift_eq_sum_choose hn, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : ((chebFirstCoeff n k : ℕ) : ℝ) =
        (2 * ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)) / ((2 * k)! : ℝ) := by
      rw [← descFactorial_cheb_first hn k]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    have hfacC := congrArg (fun r : ℝ ↦ (r : ℂ)) hfac
    have hwtC := congrArg (fun r : ℝ ↦ (r : ℂ)) (by simpa using chebWeight_mul_pow 0 n k hn)
    push_cast at hfacC hwtC; rw [hfacC, ← hwtC, div_pow, ← pow_mul]
    field_simp [hnC, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))]
  rw [hsum]; refine (tsum_eq_sum fun k hk ↦ ?_).symm
  have hlt : n < k := by simpa [Finset.mem_range] using hk
  have hw0 : chebWeight 0 n k = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr hlt)
    (by simp only [add_zero]; rw [div_self (by positivity), sub_self])
  simp [hw0]
private lemma tendstoUniformlyOn_weightedSeries {a : ℕ} (ha : a ≤ 1) {g : ℕ → ℕ} (R : ℝ)
    (hsum : Summable (fun k : ℕ ↦ ‖R‖ ^ k / ((g k)! : ℝ))) :
    TendstoUniformlyOn
      (fun (n : ℕ) (ζ : ℂ) ↦ ∑' k : ℕ, (chebWeight a n k : ℂ) * (ζ ^ k / ((g k)! : ℂ)))
      (fun ζ : ℂ ↦ ∑' k : ℕ, ζ ^ k / ((g k)! : ℂ)) atTop {ζ : ℂ | ‖ζ‖ ≤ R} := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hdom : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, |1 - chebWeight a n k| * (‖R‖ ^ k / ((g k)! : ℝ)))
      atTop (𝓝 (∑' _k : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_) ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_chebWeight a k)).abs.mul_const _
    · filter_upwards [eventually_ge_atTop 1] with n hn k
      have hw := chebWeight_mem_Icc ha hn k; rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity)
        (abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩)
  rw [tsum_zero] at hdom
  filter_upwards [eventually_ge_atTop 1, (Metric.tendsto_nhds.mp hdom) ε hε] with n hn hbound ζ hζ
  have hnorm_le : ‖ζ‖ ≤ ‖R‖ := le_trans hζ (le_abs_self R)
  have hs1 : Summable (fun k : ℕ ↦ (chebWeight a n k : ℂ) * (ζ ^ k / ((g k)! : ℂ))) :=
    hsum.of_norm_bounded fun k ↦ by
      have hw := chebWeight_mem_Icc ha hn k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.1, norm_div, norm_pow,
        Complex.norm_natCast]
      exact (mul_le_of_le_one_left (by positivity) hw.2).trans (by gcongr)
  have hs2 : Summable (fun k : ℕ ↦ ζ ^ k / ((g k)! : ℂ)) :=
    hsum.of_norm_bounded fun k ↦ by rw [norm_div, norm_pow, Complex.norm_natCast]; gcongr
  have hsum_bd : Summable (fun k : ℕ ↦ |1 - chebWeight a n k| * (‖R‖ ^ k / ((g k)! : ℝ))) :=
    hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      have hw := chebWeight_mem_Icc ha hn k
      exact mul_le_of_le_one_left (by positivity)
        (abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩)
  rw [dist_eq_norm, norm_sub_rev, ← hs1.tsum_sub hs2]
  have hle_sum : ∑' k : ℕ, ‖(chebWeight a n k : ℂ) * (ζ ^ k / ((g k)! : ℂ)) -
        ζ ^ k / ((g k)! : ℂ)‖ ≤
      ∑' k : ℕ, |1 - chebWeight a n k| * (‖R‖ ^ k / ((g k)! : ℝ)) := by
    refine ((hs1.sub hs2).norm).tsum_le_tsum (fun k ↦ ?_) hsum_bd
    rw [show (chebWeight a n k : ℂ) * (ζ ^ k / ((g k)! : ℂ)) - ζ ^ k / ((g k)! : ℂ) =
      -((1 - chebWeight a n k : ℝ) : ℂ) * (ζ ^ k / ((g k)! : ℂ)) by push_cast; ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
      Complex.norm_natCast]; gcongr
  rw [dist_zero_right, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hbound
  exact ((norm_tsum_le_tsum_norm (hs1.sub hs2).norm).trans hle_sum).trans_lt hbound
private lemma tendstoUniformlyOn_two_div_nat_mul_subdomainTransferAux (R : ℝ) :
    TendstoUniformlyOn
      (fun (n : ℕ) (ζ : ℂ) ↦ (2 / (n : ℂ)) * subdomainTransferAux n (ζ / (n : ℂ) ^ 2))
      (fun ζ : ℂ ↦ sinSeriesDiv ζ / cosSeriesSqrt ζ) atTop {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ≤ R} := by
  set K : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ≤ R}
  have hKc : IsCompact K := by
    rw [show K = {ζ : ℂ | 0 ≤ ζ.re} ∩ Metric.closedBall 0 R from by
      ext ζ; simp [K, Metric.mem_closedBall, dist_zero_right]]
    exact (isCompact_closedBall (0 : ℂ) R).inter_left
      (isClosed_le continuous_const Complex.continuous_re)
  have hS : TendstoUniformlyOn (fun (n : ℕ) (ζ : ℂ) ↦ chebSecondShift n (ζ / (n : ℂ) ^ 2) / (n : ℂ))
      sinSeriesDiv atTop K := by
    refine ((tendstoUniformlyOn_weightedSeries (a := 1) (g := fun k ↦ 2 * k + 1) le_rfl R
      (summable_norm_div_odd_factorial R)).mono
      (show K ⊆ {ζ : ℂ | ‖ζ‖ ≤ R} from fun _ h ↦ h.2)).congr ?_
    filter_upwards [eventually_ge_atTop 1] with n hn ζ _
    exact (chebSecondShift_div_nat_eq_tsum hn ζ).symm
  have hC : TendstoUniformlyOn (fun (n : ℕ) (ζ : ℂ) ↦ chebFirstShift n (ζ / (n : ℂ) ^ 2) / 2)
      cosSeriesSqrt atTop K := by
    refine ((tendstoUniformlyOn_weightedSeries (a := 0) (g := fun k ↦ 2 * k) zero_le_one R
      (summable_norm_div_even_factorial R)).mono
      (show K ⊆ {ζ : ℂ | ‖ζ‖ ≤ R} from fun _ h ↦ h.2)).congr ?_
    filter_upwards [eventually_ge_atTop 1] with n hn ζ _
    exact (chebFirstShift_div_two_eq_tsum hn ζ).symm
  refine (tendstoUniformlyOn_div_of_compact hKc hC hS continuous_cosSeriesSqrt.continuousOn
    continuous_sinSeriesDiv.continuousOn
    fun ζ hζ ↦ cosSeriesSqrt_ne_zero_of_re_nonneg hζ.1).congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn ζ _
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change chebSecondShift n (ζ / (n : ℂ) ^ 2) / (n : ℂ) /
      (chebFirstShift n (ζ / (n : ℂ) ^ 2) / 2) =
    2 / (n : ℂ) * subdomainTransferAux n (ζ / (n : ℂ) ^ 2)
  rw [subdomainTransferAux_def]; field_simp [hnC]
private lemma tendstoUniformlyOn_scaled_transfer {c Δt r M : ℝ} (hΔt : 0 < Δt) (hr : 0 ≤ r) :
    let s : ℝ → ℂ := fun ω ↦ (1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * ω))) / (Δt : ℂ)
    let ζ : ℝ → ℂ := fun ω ↦ ((c ^ 2 : ℝ) : ℂ) * s ω
    TendstoUniformlyOn
      (fun (n : ℕ) (ω : ℝ) ↦ (2 / (n : ℂ)) * subdomainTransferAux n (ζ ω / (n : ℂ) ^ 2))
      (fun ω : ℝ ↦ sinSeriesDiv (ζ ω) / cosSeriesSqrt (ζ ω)) atTop (Set.Icc (-M) M) ∧
    Continuous (fun ω : ℝ ↦ sinSeriesDiv (ζ ω) / cosSeriesSqrt (ζ ω)) ∧
    (∀ ω : ℝ, 0 ≤ (ζ ω).re) := by
  intro s ζ
  have hs_re (ω : ℝ) : 0 ≤ (s ω).re :=
    re_one_sub_exp_neg_div_nonneg (by simp [mul_nonneg hr hΔt.le]) hΔt
  have hζ_re (ω : ℝ) : 0 ≤ (ζ ω).re := by
    rw [Complex.re_ofReal_mul]; exact mul_nonneg (sq_nonneg _) (hs_re ω)
  have hζ_mem (ω : ℝ) : ζ ω ∈ {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ c ^ 2 * (2 / Δt)} := by
    refine ⟨hζ_re ω, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    dsimp [s]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔt.le]
    exact div_le_div_of_nonneg_right
      (norm_one_sub_exp_neg_le_two (by simp [mul_nonneg hr hΔt.le])) hΔt.le
  have hlim_aux := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_two_div_nat_mul_subdomainTransferAux (c ^ 2 * (2 / Δt)))
  have hs_cont : Continuous s := by dsimp [s]; fun_prop
  refine ⟨?_, (continuous_sinSeriesDiv.comp (continuous_const.mul hs_cont)).div
    (continuous_cosSeriesSqrt.comp (continuous_const.mul hs_cont)) fun ω ↦
      cosSeriesSqrt_ne_zero_of_re_nonneg (hζ_re ω), hζ_re⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hlim_aux ε hε] with n hn ω _; exact hn (ζ ω) (hζ_mem ω)
private lemma tendstoUniformlyOn_dnwrFDConvFactor_mesh_Icc {α₁ α₂ lam₁ lam₂ a b Δt r M : ℝ}
    (θ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 ≤ r) :
    TendstoUniformlyOn
      (fun (n : ℕ × ℕ) (ω : ℝ) ↦
        dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n.1 n.2 (((r * Δt : ℝ) : ℂ) + Complex.I * ω))
      (fun ω : ℝ ↦
        timeDiscConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ (((r * Δt : ℝ) : ℂ) + Complex.I * ω))
      (atTop ×ˢ atTop) (Set.Icc (-M) M) := by
  let c₁ := Real.sqrt (α₁ / lam₁) * a; let c₂ := Real.sqrt (α₂ / lam₂) * b
  have hc₁ : 0 < c₁ := mul_pos (Real.sqrt_pos.mpr (div_pos hα₁ hlam₁)) ha
  have hc₂ : 0 < c₂ := mul_pos (Real.sqrt_pos.mpr (div_pos hα₂ hlam₂)) hb
  let s : ℝ → ℂ := fun ω ↦ (1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * ω))) / (Δt : ℂ)
  let ζ₁ : ℝ → ℂ := fun ω ↦ ((c₁ ^ 2 : ℝ) : ℂ) * s ω
  let ζ₂ : ℝ → ℂ := fun ω ↦ ((c₂ ^ 2 : ℝ) : ℂ) * s ω
  obtain ⟨ht1, hc_1, hz1_re⟩ := tendstoUniformlyOn_scaled_transfer (c := c₁) (M := M) hΔt hr
  obtain ⟨ht2, hc_2, hz2_re⟩ := tendstoUniformlyOn_scaled_transfer (c := c₂) (M := M) hΔt hr
  have hlim₁ : TendstoUniformlyOn
      (fun (n : ℕ × ℕ) (ω : ℝ) ↦ (2 / (n.1 : ℂ)) * subdomainTransferAux n.1 (ζ₁ ω / (n.1 : ℂ) ^ 2))
      (fun ω : ℝ ↦ sinSeriesDiv (ζ₁ ω) / cosSeriesSqrt (ζ₁ ω))
      (atTop ×ˢ atTop) (Set.Icc (-M) M) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    exact (Metric.tendstoUniformlyOn_iff.mp ht1 ε hε).filter_mono tendsto_fst
  have hlim₂ : TendstoUniformlyOn
      (fun (n : ℕ × ℕ) (ω : ℝ) ↦ (2 / (n.2 : ℂ)) * subdomainTransferAux n.2 (ζ₂ ω / (n.2 : ℂ) ^ 2))
      (fun ω : ℝ ↦ sinSeriesDiv (ζ₂ ω) / cosSeriesSqrt (ζ₂ ω))
      (atTop ×ˢ atTop) (Set.Icc (-M) M) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    exact (Metric.tendstoUniformlyOn_iff.mp ht2 ε hε).filter_mono tendsto_snd
  have hquot := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_div_of_compact isCompact_Icc
    hlim₁ hlim₂ hc_1.continuousOn hc_2.continuousOn fun ω _ ↦ div_ne_zero
      (sinSeriesDiv_ne_zero_of_re_nonneg (hz1_re ω))
      (cosSeriesSqrt_ne_zero_of_re_nonneg (hz1_re ω)))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set C := ‖((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ)‖ + 1; have hC : 0 < C := by positivity
  filter_upwards [hquot (ε / C) (by positivity),
    (eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ))]
    with ⟨n₁, n₂⟩ hq ⟨hn₁, hn₂⟩ ω hω
  have hs_re : 0 ≤ (s ω).re :=
    re_one_sub_exp_neg_div_nonneg (by simp [mul_nonneg hr hΔt.le]) hΔt
  have htd : timeDiscConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ (((r * Δt : ℝ) : ℂ) + Complex.I * ω) =
      ((1 - θ : ℝ) : ℂ) - ((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) *
        ((sinSeriesDiv (ζ₂ ω) / cosSeriesSqrt (ζ₂ ω)) /
          (sinSeriesDiv (ζ₁ ω) / cosSeriesSqrt (ζ₁ ω))) := by
    rw [sinSeriesDiv_div_cosSeriesSqrt_eq_inv_mulCoth hc₁ hs_re,
      sinSeriesDiv_div_cosSeriesSqrt_eq_inv_mulCoth hc₂ hs_re, inv_div_inv,
      timeDiscConvFactor_def, contConvFactor_eq_mulCoth_div hα₁ hα₂ hlam₁ hlam₂ ha hb θ hs_re]
  have hσ_eq (α lam L : ℝ) (hlam : lam ≠ 0) (hL : 0 ≤ α / lam) (n : ℕ) (hn : 1 ≤ n) :
      2 * spatialFreqParam α lam (L / (n : ℝ)) Δt (((r * Δt : ℝ) : ℂ) + Complex.I * ω) =
        (((Real.sqrt (α / lam) * L) ^ 2 : ℝ) : ℂ) * s ω / (n : ℂ) ^ 2 := by
    rw [two_mul_spatialFreqParam_eq hlam hΔt.ne', mul_pow, Real.sq_sqrt hL]; dsimp [s]; push_cast
    field_simp [ofReal_ne_zero.mpr hlam, ofReal_ne_zero.mpr hΔt.ne',
      Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hfd : dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
        (((r * Δt : ℝ) : ℂ) + Complex.I * ω) =
      ((1 - θ : ℝ) : ℂ) - ((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) *
        (((2 / (n₂ : ℂ)) * subdomainTransferAux n₂ (ζ₂ ω / (n₂ : ℂ) ^ 2)) /
          ((2 / (n₁ : ℂ)) * subdomainTransferAux n₁ (ζ₁ ω / (n₁ : ℂ) ^ 2))) := by
    have hn₁C : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn₂C : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [dnwrFDConvFactor_def, subdomainTransfer_def, subdomainTransfer_def,
      hσ_eq α₁ lam₁ a hlam₁.ne' (div_pos hα₁ hlam₁).le n₁ hn₁,
      hσ_eq α₂ lam₂ b hlam₂.ne' (div_pos hα₂ hlam₂).le n₂ hn₂]
    change ((1 - θ : ℝ) : ℂ) - _ * (subdomainTransferAux n₂ (ζ₂ ω / (n₂ : ℂ) ^ 2) /
      subdomainTransferAux n₁ (ζ₁ ω / (n₁ : ℂ) ^ 2)) = _
    push_cast; field_simp [hn₁C, hn₂C, ofReal_ne_zero.mpr hlam₂.ne', ofReal_ne_zero.mpr ha.ne']
  rw [htd, hfd, dist_eq_norm,
    show (((1 - θ : ℝ) : ℂ) - ((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) * _) -
        (((1 - θ : ℝ) : ℂ) - ((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) * _) =
      -((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) *
        ((sinSeriesDiv (ζ₂ ω) / cosSeriesSqrt (ζ₂ ω)) /
          (sinSeriesDiv (ζ₁ ω) / cosSeriesSqrt (ζ₁ ω)) -
        ((2 / (n₂ : ℂ)) * subdomainTransferAux n₂ (ζ₂ ω / (n₂ : ℂ) ^ 2)) /
          ((2 / (n₁ : ℂ)) * subdomainTransferAux n₁ (ζ₁ ω / (n₁ : ℂ) ^ 2))) by ring,
    norm_mul, norm_neg]
  have hq' := hq ω hω; rw [dist_eq_norm] at hq'
  calc ‖((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ)‖ * _
      ≤ ‖((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ)‖ * (ε / C) :=
        mul_le_mul_of_nonneg_left hq'.le (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ _ hC.ne'
/-- Under spatial mesh refinement `(n₁, n₂) → (∞, ∞)`, `dnwrFDConvFactor` converges uniformly
over `ω ∈ [-π, π]` to `timeDiscConvFactor`. -/
theorem tendstoUniformlyOn_dnwrFDConvFactor_mesh_atTop {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} (θ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 ≤ r) :
    TendstoUniformlyOn
      (fun (n : ℕ × ℕ) (ω : ℝ) ↦
        dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n.1 n.2 (((r * Δt : ℝ) : ℂ) + Complex.I * ω))
      (fun ω : ℝ ↦
        timeDiscConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ (((r * Δt : ℝ) : ℂ) + Complex.I * ω))
      (atTop ×ˢ atTop) (Set.Icc (-Real.pi) Real.pi) :=
  tendstoUniformlyOn_dnwrFDConvFactor_mesh_Icc θ hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr
/-- Pointwise convergence of `dnwrFDConvFactor` to `timeDiscConvFactor` as `(n₁, n₂) → (∞, ∞)`.
-/
theorem tendsto_dnwrFDConvFactor_mesh_atTop {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} (θ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 ≤ r) (ω : ℝ) :
    Tendsto (fun n : ℕ × ℕ ↦
        dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n.1 n.2 (((r * Δt : ℝ) : ℂ) + Complex.I * ω))
      (atTop ×ˢ atTop)
      (𝓝 (timeDiscConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ (((r * Δt : ℝ) : ℂ) + Complex.I * ω))) :=
  (tendstoUniformlyOn_dnwrFDConvFactor_mesh_Icc (M := |ω|) θ hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt
    hr).tendsto_at ⟨neg_abs_le ω, le_abs_self ω⟩
private lemma tendstoUniformlyOn_comp_one_sub_exp_div_dt {G : ℂ → ℂ} {L : ℂ} (hG0 : G 0 = L)
    (hG : ContinuousWithinAt G {s : ℂ | 0 ≤ s.re} 0) :
    TendstoUniformlyOn (fun (Δt : ℝ) (p : ℝ × ℝ) ↦
        G ((1 - Complex.exp (-(((p.1 * Δt : ℝ) : ℂ) + Complex.I * p.2))) / (Δt : ℂ)))
      (fun _ ↦ L) atTop (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-Real.pi) Real.pi) := by
  rw [Metric.continuousWithinAt_iff] at hG; rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε; obtain ⟨δ, hδ, hball⟩ := hG ε hε
  filter_upwards [eventually_gt_atTop (2 / δ)] with Δt hΔt ⟨r, ω⟩ ⟨hr, _⟩
  have hΔt_pos : 0 < Δt := lt_trans (by positivity) hΔt
  set z : ℂ := ((r * Δt : ℝ) : ℂ) + Complex.I * ω
  set s : ℂ := (1 - Complex.exp (-z)) / (Δt : ℂ)
  have hz_re : 0 ≤ z.re := by
    simp only [z, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
      add_zero]; exact mul_nonneg hr hΔt_pos.le
  have hs_lt : dist s 0 < δ := by
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hΔt_pos.le]
    calc ‖1 - Complex.exp (-z)‖ / Δt ≤ 2 / Δt :=
          div_le_div_of_nonneg_right (norm_one_sub_exp_neg_le_two hz_re) hΔt_pos.le
      _ < δ := by rw [div_lt_iff₀ hΔt_pos]; rw [div_lt_iff₀ hδ] at hΔt; linarith
  simpa [dist_comm, hG0] using hball (re_one_sub_exp_neg_div_nonneg hz_re hΔt_pos) hs_lt
/-- Large-time-step limit (`Δt → +∞`) of `timeDiscConvFactor`, uniform on `[0, ∞) × [-π, π]`. -/
theorem tendstoUniformlyOn_timeDiscConvFactor_dt_atTop {α₁ α₂ lam₁ lam₂ a b : ℝ} (θ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) :
    TendstoUniformlyOn (fun (Δt : ℝ) (p : ℝ × ℝ) ↦
        timeDiscConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ (((p.1 * Δt : ℝ) : ℂ) + Complex.I * p.2))
      (fun _ ↦ ((1 - θ - θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ))
      atTop (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-Real.pi) Real.pi) :=
  tendstoUniformlyOn_comp_one_sub_exp_div_dt (contConvFactor_zero α₁ α₂ lam₁ lam₂ a b θ)
    (continuousOn_contConvFactor_re_nonneg hα₁ hα₂ hlam₁ hlam₂ ha hb θ (0 : ℂ) (by simp))
/-- Large-time-step limit (`Δt → +∞`) of `dnwrFDConvFactor`, uniform on `[0, ∞) × [-π, π]`. -/
theorem tendstoUniformlyOn_dnwrFDConvFactor_dt_atTop {α₁ α₂ lam₁ lam₂ a b : ℝ} (θ : ℝ)
    (_hα₁ : 0 < α₁) (_hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (_hb : 0 < b) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    TendstoUniformlyOn (fun (Δt : ℝ) (p : ℝ × ℝ) ↦
        dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ (((p.1 * Δt : ℝ) : ℂ) + Complex.I * p.2))
      (fun _ ↦ ((1 - θ - θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ))
      atTop (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-Real.pi) Real.pi) := by
  let c₁ := α₁ * (a / (n₁ : ℝ)) ^ 2 / lam₁; let c₂ := α₂ * (b / (n₂ : ℝ)) ^ 2 / lam₂
  let G : ℂ → ℂ := fun s ↦ ((1 - θ : ℝ) : ℂ) -
    ((θ * (lam₁ * (b / (n₂ : ℝ))) / (lam₂ * (a / (n₁ : ℝ))) : ℝ) : ℂ) *
      (subdomainTransferAux n₂ ((c₂ : ℂ) * s) / subdomainTransferAux n₁ ((c₁ : ℂ) * s))
  have hG_cont : ContinuousAt G 0 := by
    have hf (n : ℕ) (c : ℝ) :
        ContinuousAt (fun s : ℂ ↦ subdomainTransferAux n ((c : ℂ) * s)) 0 := by
      simp only [funext (subdomainTransferAux_def n)]
      exact ((continuous_chebSecondShift n).comp
        (continuous_const.mul continuous_id)).continuousAt.div
        ((continuous_chebFirstShift n).comp (continuous_const.mul continuous_id)).continuousAt
        (by simp)
    refine continuousAt_const.sub (continuousAt_const.mul ((hf n₂ c₂).div (hf n₁ c₁) ?_))
    simp [Nat.cast_ne_zero.mpr (by omega : n₁ ≠ 0)]
  have hG0 : G 0 = ((1 - θ - θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) := by
    dsimp [G]; simp only [mul_zero, subdomainTransferAux_zero_arg]
    have hn₁C : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn₂C : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [ofReal_ne_zero.mpr hlam₂.ne', ofReal_ne_zero.mpr ha.ne', hn₁C, hn₂C]
  refine (tendstoUniformlyOn_comp_one_sub_exp_div_dt hG0 hG_cont.continuousWithinAt).congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Δt hΔt ⟨r, ω⟩ _
  set z : ℂ := ((r * Δt : ℝ) : ℂ) + Complex.I * ω
  set s : ℂ := (1 - Complex.exp (-z)) / (Δt : ℂ)
  have hs1 : 2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt z = (c₁ : ℂ) * s := by
    rw [two_mul_spatialFreqParam_eq hlam₁.ne' hΔt.ne']; dsimp [c₁, s]; push_cast; ring
  have hs2 : 2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt z = (c₂ : ℂ) * s := by
    rw [two_mul_spatialFreqParam_eq hlam₂.ne' hΔt.ne']; dsimp [c₂, s]; push_cast; ring
  dsimp [G]; rw [dnwrFDConvFactor_def, subdomainTransfer_def, subdomainTransfer_def, hs1, hs2]

/-! ### Infimum identity and case-study benchmarks -/

/-- Minimizing `exp (r * T) * sSup ((fun _ ↦ |c| ^ k) '' [-π, π])` over `r > 0` gives `|c| ^ k`.
-/
theorem sInf_exp_mul_sSup_const_eq {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (k : ℕ) :
    sInf ((fun r : ℝ ↦ Real.exp (r * T) *
        sSup ((fun _ : ℝ ↦ |c| ^ k) '' Set.Icc (-Real.pi) Real.pi)) '' Set.Ioi 0) =
      |c| ^ k := by
  have hIcc : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨0, neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have hsup : sSup ((fun _ : ℝ ↦ |c| ^ k) '' Set.Icc (-Real.pi) Real.pi) = |c| ^ k := by
    rw [hIcc.image_const, csSup_singleton]
  simp only [hsup]
  set S : Set ℝ := (fun r : ℝ ↦ Real.exp (r * T) * |c| ^ k) '' Set.Ioi 0
  have hS_ne : S.Nonempty := ⟨Real.exp (1 * T) * |c| ^ k, 1, one_pos, rfl⟩
  have hS_bd : ∀ y ∈ S, |c| ^ k ≤ y := by
    rintro y ⟨r, hr, rfl⟩
    simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg (le_of_lt hr) hT))
      (by positivity : 0 ≤ |c| ^ k)
  refine le_antisymm ?_ (le_csInf hS_ne hS_bd)
  have hlim : Tendsto (fun r : ℝ ↦ Real.exp (r * T) * |c| ^ k) (𝓝[>] 0) (𝓝 (|c| ^ k)) := by
    have hc : Continuous (fun r : ℝ ↦ Real.exp (r * T) * |c| ^ k) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ csInf_le ⟨|c| ^ k, hS_bd⟩ ⟨r, hr, rfl⟩)
/-- Small-CFL specialization of `sInf_exp_mul_sSup_const_eq`. -/
theorem sInf_exp_mul_sSup_smallCFL_eq {T : ℝ} (hT : 0 ≤ T) (α₁ α₂ Δx₁ Δx₂ θ : ℝ) (k : ℕ) :
    sInf ((fun r : ℝ ↦ Real.exp (r * T) *
        sSup ((fun _ : ℝ ↦ |1 - θ - θ * (α₁ * Δx₁) / (α₂ * Δx₂)| ^ k) ''
          Set.Icc (-Real.pi) Real.pi)) '' Set.Ioi 0) =
      |1 - θ - θ * (α₁ * Δx₁) / (α₂ * Δx₂)| ^ k :=
  sInf_exp_mul_sSup_const_eq hT (1 - θ - θ * (α₁ * Δx₁) / (α₂ * Δx₂)) k
/-- Optimal relaxation parameter for the `Simple` benchmark (`α₁ = 4, α₂ = λ₁ = λ₂ = 1`). -/
theorem simpleCase_optimalRelaxationParam : optimalRelaxationParam 4 1 1 1 = 1 / 3 := by
  have hs4 : Real.sqrt (4 * 1) = 2 := by
    rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [optimalRelaxationParam_def, hs4]; norm_num
/-- Small-CFL convergence rate `2 / 3` for the `Simple` benchmark (`Δx₁ = Δx₂ ≠ 0`). -/
theorem simpleCase_smallCFLRate {Δx : ℝ} (hΔx : Δx ≠ 0) :
    |1 - (1 / 3 : ℝ) - (1 / 3 : ℝ) * (4 * Δx) / (1 * Δx)| = 2 / 3 := by
  field_simp [hΔx]; norm_num
/-- Subsolver CFL numbers `5 / 2` and `10` for the `Simple` benchmark (`Δx = 0.1, Δt = 0.1`). -/
theorem simpleCase_cfl_values :
    subsolverCFL 4 1 (1 / 10) (1 / 10) = 5 / 2 ∧ subsolverCFL 1 1 (1 / 10) (1 / 10) = 10 := by
  rw [subsolverCFL_def, subsolverCFL_def]; norm_num
/-- Optimal relaxation parameter range for the `Air-Steel` test case, rounding to `0.9996`. -/
theorem airSteel_optimalRelaxationParam_mem :
    optimalRelaxationParam 1299 3470000 (243 / 10000) (489 / 10) ∈
      Set.Ioo (999568 / 1000000 : ℝ) (999570 / 1000000) := by
  rw [optimalRelaxationParam_def]
  have hp₁_lo : (5618 / 1000 : ℝ) < Real.sqrt (1299 * (243 / 10000)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp₁_hi : Real.sqrt (1299 * (243 / 10000)) < (5619 / 1000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp₂_lo : (13026 : ℝ) < Real.sqrt (3470000 * (489 / 10)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp₂_hi : Real.sqrt (3470000 * (489 / 10)) < (13027 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden : 0 < Real.sqrt (1299 * (243 / 10000)) + Real.sqrt (3470000 * (489 / 10)) := by linarith
  refine ⟨?_, ?_⟩ <;> [rw [lt_div_iff₀ hden]; rw [div_lt_iff₀ hden]] <;> nlinarith
/-- Small-CFL estimated rate bounds for the four `Air-Steel` Table 1 mesh configurations. -/
theorem airSteel_smallCFL_table_bounds :
    let θ := optimalRelaxationParam 1299 3470000 (243 / 10000) (489 / 10)
    let rate : ℝ → ℝ → ℝ := fun dx₁ dx₂ ↦ |1 - θ - θ * (1299 * dx₁) / (3470000 * dx₂)|
    rate (1 / 1000) (1 / 1000) ∈ Set.Ioo (55 / 1000000) (65 / 1000000) ∧
      rate (1 / 1000) (1 / 10000) ∈ Set.Ioo (30 / 10000) (35 / 10000) ∧
      rate (1 / 10000) (1 / 1000) ∈ Set.Ioo (35 / 100000) (45 / 100000) ∧
      rate (1 / 10000) (1 / 10000) ∈ Set.Ioo (55 / 1000000) (65 / 1000000) := by
  intro θ rate; have hθ := airSteel_optimalRelaxationParam_mem
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [rate]
  · rw [abs_of_nonneg (by linarith [hθ.1, hθ.2])]
    exact ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
  · rw [abs_of_nonpos (by linarith [hθ.1, hθ.2])]
    exact ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
  · rw [abs_of_nonneg (by linarith [hθ.1, hθ.2])]
    exact ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
  · rw [abs_of_nonneg (by linarith [hθ.1, hθ.2])]
    exact ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩


end Papers.arxiv_2610_01475

end
