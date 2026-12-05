module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.FisherKPPGrowth
public import Papers.arxiv_2607_12864.MutationProportions
public import Papers.arxiv_2607_12864.WeakSelection

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Spatial Muller's Ratchet: Propagation of $u_0$ and Fisher–KPP Spreading Speed (Theorem 2.6)

Gaussian ball unimodality (`brownian_abs_sub_eq_abs`, `brownian_abs_sub_antitone`), subcritical
mass propagation for $u_0$ (Lemma 7.10, `u_zero_propagation_mass`), and the Fisher–KPP asymptotic
spreading speed for the full coupled PDE system (Theorem 2.6, `spreading_speed_Fisher_KPP`)
(`arXiv:2607.12864`), proved under standard Lean axioms.

## Main declarations

* `brownian_abs_sub_eq_abs`, `brownian_abs_sub_antitone`: reflection symmetry and unimodality of
  shifted Gaussian ball probabilities under `brownianMeasure m 0`.
* `u_zero_propagation_mass`: Lemma 7.10, subcritical propagation of positive $u_0$ mass at any
  speed $c \in (0, c^*)$.
* `spreading_speed_Fisher_KPP`: Theorem 2.6, upper speed $\sup_{x \ge c^* T} \|u(T, x)\|_{\ell_1}
  \to 0$ and lower speed $\liminf_{T \to \infty} \inf_{x \in [0, (c^* - \varepsilon) T]}
  u_k(T, x) \ge \nu_k > 0$ for all $\varepsilon \in (0, c^*)$ and all $k \in \mathbb{N}_0$.
* `spreading_speed_foutelEtheridge`, `spreading_speed_example`: joint non-vacuity instantiations in
  the Foutel-Rodier–Etheridge regime on `exampleInitialProfile`.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_propagation_mass_u_0}`: `u_zero_propagation_mass`.
  * `\label{Paper02_spreading_speed_Fisher_KPP}`: `spreading_speed_Fisher_KPP`.
  * Section 3 (`\label{Paper02_regime_fisher_kpp_mullers_ratchet}`):
    `spreading_speed_foutelEtheridge`, `spreading_speed_example`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Gaussian Ball Unimodality and Feynman–Kac Event Helpers -/

private lemma measurableSet_ballEnd (t z r : ℝ) :
    MeasurableSet {ω : C(ℝ≥0, ℝ) | |brownianCoord t ω - z| ≤ r} :=
  (isClosed_le (continuous_abs.comp ((continuous_brownianCoord t).sub continuous_const))
    continuous_const).measurableSet

/-- Reflection symmetry $\mathbb{P}_0(|W(t) - d| \le r) = \mathbb{P}_0(|W(t) - |d|| \le r)$. -/
theorem brownian_abs_sub_eq_abs {m t : ℝ} (d r : ℝ) :
    (brownianMeasure m 0).real {ω | |brownianCoord t ω - d| ≤ r} =
      (brownianMeasure m 0).real {ω | |brownianCoord t ω - (|d|)| ≤ r} := by
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd]
  · rw [abs_of_neg hd]
    have hpre : (fun ω : C(ℝ≥0, ℝ) ↦ -ω) ⁻¹' {ω | |brownianCoord t ω - d| ≤ r} =
        {ω | |brownianCoord t ω - -d| ≤ r} := by
      ext ω; simp only [mem_preimage, mem_ofPred, brownianCoord_neg]
      rw [show -brownianCoord t ω - d = -(brownianCoord t ω - -d) by ring, abs_neg]
    conv_lhs => rw [← brownianMeasure_eq_map_neg m]
    rw [measureReal_def, Measure.map_apply continuous_neg.measurable
      (measurableSet_ballEnd t d r), hpre, ← measureReal_def]

/-- Monotonicity $\mathbb{P}_0(|W(t) - v| \le r) \le \mathbb{P}_0(|W(t) - u| \le r)$ for
$0 \le u \le v$ and $r \ge 0$. -/
theorem brownian_abs_sub_antitone {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {u v r : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hr : 0 ≤ r) :
    (brownianMeasure m 0).real {ω | |brownianCoord t ω - v| ≤ r} ≤
      (brownianMeasure m 0).real {ω | |brownianCoord t ω - u| ≤ r} := by
  let g : ℝ → ℝ := gaussianKernel m t; have hg : Continuous g := continuous_gaussianKernel hm ht
  have hF_eq (w : ℝ) : (brownianMeasure m 0).real {ω | |brownianCoord t ω - w| ≤ r} =
      ∫ y in (w - r)..(w + r), g y := by
    have hset : {ω : C(ℝ≥0, ℝ) | |brownianCoord t ω - w| ≤ r} =
        {ω | brownianCoord t ω ∈ Icc (w - r) (w + r)} := by
      ext ω; simp only [mem_ofPred, mem_Icc, abs_sub_le_iff]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hset, brownianMeasure_zero_real_mem_eq_setIntegral hm ht measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [hF_eq v, hF_eq u]
  have hshift : (∫ y in (u - r)..(v - r), g y) = ∫ y in (u + r)..(v + r), g (y - 2 * r) := by
    simpa only [show u + r - 2 * r = u - r by ring, show v + r - 2 * r = v - r by ring] using
      (intervalIntegral.integral_comp_sub_right g (2 * r) (a := u + r) (b := v + r)).symm
  have hmono : (∫ y in (u + r)..(v + r), g y) ≤ ∫ y in (u + r)..(v + r), g (y - 2 * r) :=
    intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
      ((hg.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _) fun y hy ↦ by
        simp only [g, gaussianKernel_def]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by nlinarith [hy.1, hy.2]) (by positivity)
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable (u - r) (v - r)) (hg.intervalIntegrable (v - r) (u + r)),
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable (v - r) (u + r)) (hg.intervalIntegrable (u + r) (v + r))]

private lemma brownian_abs_sub_pos {m t : ℝ} (hm : 0 < m) (ht : 0 < t) {d r : ℝ} (hd : 0 ≤ d)
    (hr : 0 < r) : 0 < (brownianMeasure m 0).real {ω | |brownianCoord t ω - d| ≤ r} := by
  have hsub : {ω : C(ℝ≥0, ℝ) | brownianCoord t ω ∈ Icc d (d + r)} ⊆
      {ω | |brownianCoord t ω - d| ≤ r} := fun _ hω ↦ by
    simp only [mem_ofPred, mem_Icc] at hω ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlo := (brownian_mem_Icc_bounds hm hd (by linarith : d ≤ d + r) ht).1
  rw [add_sub_cancel_left] at hlo
  exact ((by positivity : 0 < (r / √(2 * π * m * t)) *
    exp (-((d + r) ^ 2) / (2 * m * t))).trans_le hlo).trans_le
    (measureReal_mono hsub (measure_ne_top _ _))

private lemma brownian_ballEnd_ge {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {z y c r : ℝ} (hdist : |y - z| ≤ c) (hr : 0 ≤ r) :
    (brownianMeasure m 0).real {ω | |brownianCoord t ω - c| ≤ r} ≤
      (brownianMeasure m z).real {ω | |brownianCoord t ω - y| ≤ r} := by
  rw [brownianMeasure_real_eq_zero_add m z (measurableSet_ballEnd t y r),
    show {ω : C(ℝ≥0, ℝ) | ContinuousMap.const ℝ≥0 z + ω ∈
      {ω | |brownianCoord t ω - y| ≤ r}} = {ω | |brownianCoord t ω - (y - z)| ≤ r} by
      ext ω; simp only [mem_ofPred, brownianCoord_const_add]
      rw [show z + brownianCoord t ω - y = brownianCoord t ω - (y - z) by ring],
    brownian_abs_sub_eq_abs (y - z) r]
  exact brownian_abs_sub_antitone hm ht (abs_nonneg _) hdist hr

private lemma brownian_tiltedCenteredTube_real_ge {m R cStar : ℝ} (C₂ : ℝ)
    (htilted : ∀ b : ℝ, |b| ≤ cStar → ∀ r ∈ Icc (0 : ℝ) R, ∀ t ≥ 1,
      C₂ * r * exp (-(b ^ 2 * t) / (2 * m) - (π ^ 2 * m * t) / (8 * R ^ 2)) ≤
        (brownianMeasure m 0).real {ω | (∀ τ ∈ Icc (0 : ℝ) t,
          |brownianCoord τ ω - b * τ| ≤ R) ∧ |brownianCoord t ω - b * t| ≤ r})
    {y a S Δ r : ℝ} (ha : |a| ≤ cStar) (hr : r ∈ Icc (0 : ℝ) R) (hΔ : 1 ≤ Δ) :
    MeasurableSet {ω : C(ℝ≥0, ℝ) | (∀ τ ∈ Icc (0 : ℝ) Δ,
      |brownianCoord τ ω - (y + a * (S - τ))| ≤ R) ∧ |brownianCoord Δ ω - (y + a * (S - Δ))| ≤ r}
    ∧ C₂ * r * exp (-(a ^ 2 * Δ) / (2 * m) - (π ^ 2 * m * Δ) / (8 * R ^ 2)) ≤
      (brownianMeasure m (y + a * S)).real {ω | (∀ τ ∈ Icc (0 : ℝ) Δ,
        |brownianCoord τ ω - (y + a * (S - τ))| ≤ R) ∧
          |brownianCoord Δ ω - (y + a * (S - Δ))| ≤ r} := by
  let E : Set C(ℝ≥0, ℝ) := {ω | (∀ τ ∈ Icc (0 : ℝ) Δ,
    |brownianCoord τ ω - (y + a * (S - τ))| ≤ R) ∧ |brownianCoord Δ ω - (y + a * (S - Δ))| ≤ r}
  have hmset : MeasurableSet E := by
    rw [show E = (⋂ τ ∈ Icc (0 : ℝ) Δ, {ω | |brownianCoord τ ω - (y + a * (S - τ))| ≤ R}) ∩
        {ω | |brownianCoord Δ ω - (y + a * (S - Δ))| ≤ r} by ext; simp [E]]
    exact (isClosed_biInter fun τ _ ↦ isClosed_le (continuous_abs.comp
      ((continuous_brownianCoord τ).sub continuous_const)) continuous_const).measurableSet.inter
      (measurableSet_ballEnd Δ (y + a * (S - Δ)) r)
  refine ⟨hmset, ?_⟩
  rw [brownianMeasure_real_eq_zero_add m (y + a * S) hmset,
    show {ω : C(ℝ≥0, ℝ) | ContinuousMap.const ℝ≥0 (y + a * S) + ω ∈ E} =
      {ω | (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω - (-a) * τ| ≤ R) ∧
        |brownianCoord Δ ω - (-a) * Δ| ≤ r} by
      ext ω; simp only [E, mem_ofPred, brownianCoord_const_add]
      simp_rw [show ∀ τ : ℝ, y + a * S + brownianCoord τ ω - (y + a * (S - τ)) =
        brownianCoord τ ω - (-a) * τ by intro τ; ring]]
  simpa only [even_two.neg_pow] using htilted (-a) (by rwa [abs_neg]) r hr Δ hΔ

private lemma holder_threshold_exists {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hfkpp : IsFisherKPPReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) {B : ℝ} (hB : 0 < B) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ τ ≥ (1 : ℝ), ∀ y₁ y₂ : ℝ, |y₁ - y₂| ≤ ε →
      |continuousMildSolution m s qPos qNeg μ f τ y₁ 0 -
        continuousMildSolution m s qPos qNeg μ f τ y₂ 0| ≤ B := by
  obtain ⟨ε₀, hε₀, hhold⟩ := u_zero_holder_uniform_time hm hfkpp hf
  let η := min ((min 1 ε₀) / 2) B
  have hη : 0 < η := lt_min (half_pos (lt_min zero_lt_one hε₀)) hB
  have hhalf := half_lt_self (lt_min zero_lt_one hε₀)
  exact ⟨η ^ 3, ⟨pow_pos hη 3, pow_lt_one₀ hη.le ((min_le_left _ _).trans_lt
    (hhalf.trans_le (min_le_left _ _))) (by norm_num)⟩, fun τ hτ y₁ y₂ hy ↦ (hhold η ⟨hη,
    (min_le_left _ _).trans_lt (hhalf.trans_le (min_le_right _ _))⟩ τ hτ y₁ y₂ hy).trans
    (min_le_right _ _)⟩

private lemma fkPot_ge_of_ae {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {f : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsControlledInitialProfile f) {T t cPot : ℝ} (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T)
    (ω : C(ℝ≥0, ℝ)) (hae : ∀ᵐ τ : ℝ ∂volume.restrict (Icc (0 : ℝ) t), cPot ≤ netGrowthRate qPos
      qNeg μ ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖) :
    t * cPot ≤ ∫ τ in Icc (0 : ℝ) t, netGrowthRate qPos qNeg μ
      ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖ := by
  have hge := integral_mono_ae (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (integrableOn_netGrowth_fkPot hm hmono.fitness hmono.poly (Ioo_subset_Icc_self hmono.mu_mem)
      hf.initial (T := T) (t := t) hT ht ω) hae
  rwa [setIntegral_const, Real.volume_real_Icc_of_le ht.1, sub_zero, smul_eq_mul] at hge

private lemma fkPot_ge_mul_Hmin {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {f : ℝ → ℓ¹(ℕ, ℝ)}
    (hf : IsControlledInitialProfile f) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T)
    (ω : C(ℝ≥0, ℝ)) : t * netGrowthMin qPos qNeg μ ≤ ∫ τ in Icc (0 : ℝ) t, netGrowthRate qPos
      qNeg μ ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖ :=
  fkPot_ge_of_ae hm hmono hf hT ht ω <| (Measure.restrict_congr_set
    (Ico_ae_eq_Icc : Ico (0 : ℝ) t =ᵐ[volume] Icc 0 t) ▸
    (ae_restrict_mem measurableSet_Ico)).mono fun _ hτ ↦ netGrowthMin_le_netGrowthRate qPos qNeg μ
      ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf
        (sub_pos.mpr (hτ.2.trans_le ht.2)) _⟩

private lemma fkPot_le_mul_Hmax {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hfkpp : IsFisherKPPReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) {T : ℝ} (hT : 0 < T) (ω : C(ℝ≥0, ℝ)) :
    (∫ τ in Icc (0 : ℝ) T, ((1 - μ) * qPos.eval ‖continuousMildSolution m s qPos qNeg μ f
      (T - τ) (brownianCoord τ ω)‖ - qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f
      (T - τ) (brownianCoord τ ω)‖)) ≤ T * netGrowthMax qPos qNeg μ := by
  have hmono := hfkpp.monostable
  have hi := integral_mono_ae (integrableOn_netGrowth_fkPot hm hmono.fitness hmono.poly
    (Ioo_subset_Icc_self hmono.mu_mem) hf.initial (T := T) (t := T) hT ⟨hT.le, le_rfl⟩ ω)
    (integrableOn_const (C := netGrowthMax qPos qNeg μ) isCompact_Icc.measure_lt_top.ne)
    ((Measure.restrict_congr_set (Ico_ae_eq_Icc : Ico (0 : ℝ) T =ᵐ[volume] Icc 0 T) ▸
      (ae_restrict_mem measurableSet_Ico)).mono fun _ hτ ↦ netGrowthRate_le_netGrowthMax hfkpp
        ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf (sub_pos.mpr hτ.2) _⟩)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul] at hi
  exact (setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
    (netGrowthRate_apply _ _ _ _).symm).le.trans hi

private lemma fk_u_zero_lower_of_event {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {T t : ℝ} (hT_pos : 0 < T) (ht : t ∈ Ico (0 : ℝ) T) (x : ℝ)
    {E : Set C(ℝ≥0, ℝ)} (hE : MeasurableSet E) {cVal cPot : ℝ}
    (hval : ∀ ω ∈ E, cVal ≤ continuousMildSolution m s qPos qNeg μ f (T - t)
      (brownianCoord t ω) 0)
    (hpot : ∀ ω ∈ E, t * cPot ≤ ∫ τ in Icc (0 : ℝ) t, netGrowthRate qPos qNeg μ
      ‖continuousMildSolution m s qPos qNeg μ f (T - τ) (brownianCoord τ ω)‖) :
    (cVal * exp (t * cPot)) * (brownianMeasure m x).real E ≤
      continuousMildSolution m s qPos qNeg μ f T x 0 := by
  have hs := hmono.fitness; have hq := hmono.poly; have hfi := hf.initial
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem
  have hTt_pos : 0 < T - t := sub_pos.mpr ht.2
  have hnn (y : ℝ) : 0 ≤ continuousMildSolution m s qPos qNeg μ f (T - t) y 0 :=
    continuousMildSolution_nonneg hm hs hq hμ hfi hTt_pos.le y 0
  have hi := integral_mono (((integrable_indicator_iff hE).mpr (integrableOn_const (C := (1 : ℝ))
      (measure_ne_top _ _))).const_mul (cVal * exp (t * cPot)))
    (integrable_bdd_exp_netGrowth hm hs hq hμ hfi (T := T) (t := t) hT_pos ht x
      ((continuousMildSolution_contDiff_coord hm hs hq hμ hfi 0).contDiff_space _
        hTt_pos).continuous zero_le_one fun y ↦ by
      rw [abs_of_nonneg (hnn y)]
      exact (apply_le_norm_lp_one _ 0).trans
        (continuousMildSolution_norm_le_one hm hmono hf hTt_pos y))
    fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω, mul_one]
        exact mul_le_mul (hval ω hω) (exp_le_exp.mpr (hpot ω hω)) (exp_pos _).le (hnn _)
      · rw [indicator_of_notMem hω, mul_zero]; exact mul_nonneg (hnn _) (exp_pos _).le
  rw [integral_const_mul, show (fun a ↦ E.indicator (fun _ ↦ (1 : ℝ)) a) =
    E.indicator 1 from rfl, integral_indicator_one hE] at hi
  simp only [netGrowthRate_apply] at hi
  rwa [← feynman_kac_u_zero hm hs hq hμ hfi (T := T) (t := t) hT_pos.le ⟨ht.1, ht.2.le⟩ x] at hi

/-! ### 2. Lemma 7.10: Subcritical Propagation of Positive $u_0$ Mass -/

private lemma fk_tilted_tube_step {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {t S Δ x a c R δ r cVal C₂ : ℝ} (ht : 1 ≤ t) (hΔ1 : 1 ≤ Δ) (hΔS : Δ ≤ S) (ha : |a| ≤ c)
    (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hrR : r ≤ R - 1) (hcVal : 0 ≤ cVal)
    (hC₂ : 0 ≤ C₂)
    (htilted : ∀ b : ℝ, |b| ≤ c → ∀ r' ∈ Icc (0 : ℝ) (R - 1), ∀ τ ≥ 1,
      C₂ * r' * exp (-(b ^ 2 * τ) / (2 * m) - (π ^ 2 * m * τ) / (8 * (R - 1) ^ 2)) ≤
        (brownianMeasure m 0).real {ω | (∀ θ ∈ Icc (0 : ℝ) τ,
          |brownianCoord θ ω - b * θ| ≤ R - 1) ∧ |brownianCoord τ ω - b * τ| ≤ r'})
    (hnobad : ∀ τ ∈ Icc (S - Δ) S, ∀ y : ℝ, |y - (x + a * τ)| ≤ R →
      ‖continuousMildSolution m s qPos qNeg μ f (t + τ) y‖ < netGrowthEquilibrium qPos qNeg μ - δ)
    (hprev : ∀ y ∈ Icc (x - 2 * r) (x + 2 * r),
      cVal ≤ continuousMildSolution m s qPos qNeg μ f (t + (S - Δ)) (y + a * (S - Δ)) 0) :
    ∀ y' ∈ Icc (x - r) (x + r),
      cVal * (C₂ * r * exp (Δ * (netGrowthMinSub qPos qNeg μ δ - c ^ 2 / (2 * m) -
          π ^ 2 * m / (8 * (R - 1) ^ 2)))) ≤
        continuousMildSolution m s qPos qNeg μ f (t + S) (y' + a * S) 0 := fun y' hy' ↦ by
  let Hδ := netGrowthMinSub qPos qNeg μ δ
  have htilt := brownian_tiltedCenteredTube_real_ge C₂ htilted ha (y := y') (S := S) (Δ := Δ)
    (r := r) ⟨hr0, hrR⟩ hΔ1
  have hfk := fk_u_zero_lower_of_event hm hmono hf (T := t + S) (t := Δ) (by linarith)
    ⟨by linarith, by linarith⟩ (y' + a * S) htilt.1 (cVal := cVal) (cPot := Hδ)
    (fun ω hω ↦ by
      rw [show t + S - Δ = t + (S - Δ) by ring]
      let y := brownianCoord Δ ω - a * (S - Δ); have h1 := abs_le.mp hω.2
      simpa [y, show y + a * (S - Δ) = brownianCoord Δ ω by ring] using
        hprev y ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)
    (fun ω hω ↦ fkPot_ge_of_ae hm hmono hf (by linarith) ⟨by linarith, by linarith⟩ ω <|
      (ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ netGrowthMinSub_le_netGrowthRate
        qPos qNeg μ δ ⟨norm_nonneg _, by
          have h1 := abs_le.mp (hω.1 θ hθ); rw [show t + S - θ = t + (S - θ) by ring]
          exact (hnobad _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ _
            (abs_le.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)).le⟩)
  have hexp_ge : exp (Δ * (Hδ - c ^ 2 / (2 * m) - π ^ 2 * m / (8 * (R - 1) ^ 2))) ≤
      exp (Δ * Hδ) * exp (-(a ^ 2 * Δ) / (2 * m) - (π ^ 2 * m * Δ) / (8 * (R - 1) ^ 2)) := by
    rw [← exp_add]; apply exp_le_exp.mpr
    have hdiv : -(c ^ 2 * Δ / (2 * m)) ≤ -(a ^ 2 * Δ) / (2 * m) := by
      rw [neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rwa [abs_of_nonneg hc])) (by linarith)) (by positivity)
    linarith [show Δ * (Hδ - c ^ 2 / (2 * m) - π ^ 2 * m / (8 * (R - 1) ^ 2)) =
      Δ * Hδ - c ^ 2 * Δ / (2 * m) - (π ^ 2 * m * Δ) / (8 * (R - 1) ^ 2) by ring]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hC₂ hr0))
    hcVal).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left htilt.2
    (mul_nonneg hcVal (exp_pos (Δ * Hδ)).le)).trans hfk)

private lemma fk_ball_step {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {t₀ Δ z x' c r cVal : ℝ} (ht₀ : 0 < t₀) (hΔ : 0 < Δ) (hdist : |z - x'| ≤ c)
    (hr : 0 ≤ r) (hcVal : 0 ≤ cVal)
    (hprev : ∀ y : ℝ, |y - z| ≤ r → cVal ≤ continuousMildSolution m s qPos qNeg μ f t₀ y 0) :
    cVal * exp (Δ * netGrowthMin qPos qNeg μ) *
        (brownianMeasure m 0).real {ω | |brownianCoord Δ ω - c| ≤ r} ≤
      continuousMildSolution m s qPos qNeg μ f (t₀ + Δ) x' 0 :=
  (mul_le_mul_of_nonneg_left (brownian_ballEnd_ge hm hΔ hdist hr)
    (mul_nonneg hcVal (exp_pos _).le)).trans <|
    fk_u_zero_lower_of_event hm hmono hf (T := t₀ + Δ) (t := Δ) (by linarith)
      ⟨hΔ.le, by linarith⟩ x' (measurableSet_ballEnd Δ z r) (cVal := cVal)
      (cPot := netGrowthMin qPos qNeg μ)
      (fun ω hω ↦ by rw [add_sub_cancel_right]; exact hprev _ (mem_ofPred.mp hω))
      (fun ω _ ↦ fkPot_ge_mul_Hmin hm hmono hf (by linarith) ⟨hΔ.le, by linarith⟩ ω)

private lemma propagation_cases_exhaust {P : ℝ → Prop} {Smax : ℝ}
    (h1 : ¬ ∀ τ ∈ Icc (0 : ℝ) (Smax + 2), ¬ P τ)
    (h2 : ¬ ∃ τ ∈ Icc Smax (Smax + 2), P τ) :
    ∃ τTilde ∈ Icc (0 : ℝ) Smax, P τTilde ∧ ∀ τ ∈ Icc (τTilde + 1) (Smax + 2), ¬ P τ := by
  push Not at h1 h2; obtain ⟨τ₀, hτ₀_mem, hτ₀_bad⟩ := h1
  let S : Set ℝ := {τ' ∈ Icc (0 : ℝ) Smax | P τ'}
  have hS_ne : S.Nonempty := ⟨τ₀, ⟨⟨hτ₀_mem.1, le_of_not_gt fun h ↦
    h2 τ₀ ⟨h.le, hτ₀_mem.2⟩ hτ₀_bad⟩, hτ₀_bad⟩⟩
  obtain ⟨τTilde, hτTilde_mem, hτTilde_gt⟩ :=
    exists_lt_of_lt_csSup hS_ne (show sSup S - 1 / 2 < sSup S by linarith)
  refine ⟨τTilde, hτTilde_mem.1, hτTilde_mem.2, fun τ hτ hbad ↦ ?_⟩
  rcases le_or_gt τ Smax with hτ_le | hτ_gt
  · exact absurd (le_csSup (⟨Smax, fun _ h ↦ h.1.2⟩ : BddAbove S)
      ⟨⟨by linarith [hτTilde_mem.1.1, hτ.1], hτ_le⟩, hbad⟩)
      (not_le_of_gt (by linarith [hτ.1, hτTilde_gt]))
  · exact h2 τ ⟨hτ_gt.le, hτ.2⟩ hbad

/-- **Lemma 7.10** (`\label{Paper02_propagation_mass_u_0}`): for any subcritical speed
$c \in (0, c^*)$, $u_0$ propagates a positive lower bound $\nu_0^* \in (0, U_{\mathrm{eq}} /
(2(1 + A)))$ across any space-time displacement $|x - x'| \le c T$ with $T \ge t^*(c)$. -/
theorem u_zero_propagation_mass {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hfkpp : IsFisherKPPReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {A : ℝ} (hA_pos : 0 < A)
    (hA_equiv : ∀ T > 0, ∀ x : ℝ, ‖continuousMildSolution m s qPos qNeg μ f T x‖ ≤
      (1 + A) * continuousMildSolution m s qPos qNeg μ f T x 0)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (criticalSpeed m qPos qNeg μ)) :
    ∃ ν₀Star ∈ Ioo (0 : ℝ) (netGrowthEquilibrium qPos qNeg μ / (2 * (1 + A))),
      ∃ tStar > 0, ∀ T ≥ tStar, ∀ t ≥ (1 : ℝ), ∀ x x' : ℝ,
        ν₀Star ≤ continuousMildSolution m s qPos qNeg μ f t x 0 → |x - x'| ≤ c * T →
        ν₀Star ≤ continuousMildSolution m s qPos qNeg μ f (t + T) x' 0 := by
  have hmono := hfkpp.monostable; let Ueq := netGrowthEquilibrium qPos qNeg μ
  let Hmin := netGrowthMin qPos qNeg μ; have hHmin_neg : Hmin < 0 := netGrowthMin_neg hmono
  have hUeq_pos : 0 < Ueq := (netGrowthEquilibrium_mem_Ioo hmono).1
  obtain ⟨δ, hδ, hHδ_gt⟩ := exists_netGrowthMinSub_gt hm hmono hc
  have hUδ : 0 < Ueq - δ := sub_pos.mpr hδ.2; let Hδ := netGrowthMinSub qPos qNeg μ δ
  let rad : ℝ := π ^ 2 * m / (8 * (Hδ - c ^ 2 / (2 * m))); let R : ℝ := max 3 (√rad + 2)
  have hRm1_gt1 : 1 < R - 1 := by linarith [le_max_left (3 : ℝ) (√rad + 2)]
  have hRm1_sq : rad < (R - 1) ^ 2 := (Real.sqrt_lt' (by linarith)).mp
    (by linarith [le_max_right (3 : ℝ) (√rad + 2)])
  let gap : ℝ := Hδ - c ^ 2 / (2 * m) - π ^ 2 * m / (8 * (R - 1) ^ 2)
  have hgap_pos : 0 < gap := by
    dsimp [gap]; rw [sub_pos, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity : 0 < 8 * (Hδ - c ^ 2 / (2 * m)))] at hRm1_sq; linarith
  obtain ⟨ε₁, hε₁, hhold₁⟩ := holder_threshold_exists hm hfkpp hf
    (B := (Ueq - δ) / (2 * (1 + A))) (div_pos hUδ (by positivity))
  obtain ⟨C₂, hC₂_pos, htilted⟩ := brownian_tilted_tube_lower_bound (R := R - 1) hm
    (by linarith) hc.1
  let P₁ := (brownianMeasure m 0).real {ω | |brownianCoord 1 ω - (c + R + 1)| ≤ ε₁}
  have hP₁_pos : 0 < P₁ := brownian_abs_sub_pos hm zero_lt_one (by linarith [hc.1]) hε₁.1
  let P₂ := (brownianMeasure m 0).real {ω | |brownianCoord 1 ω - c| ≤ 1 / 2}
  have hP₂_pos : 0 < P₂ := brownian_abs_sub_pos hm zero_lt_one hc.1.le (by norm_num)
  let bound₂ := ((Ueq - δ) * ε₁ / ((1 + A) * √(6 * m * π))) *
    exp (3 * Hmin - (3 * c + R + 1) ^ 2 / (2 * m))
  let bound₃ := exp (2 * Hmin) * ((Ueq - δ) * C₂ / (4 * (1 + A))) * P₁ * P₂
  let ν₀Star := min ((Ueq - δ) / (4 * (1 + A))) (min bound₂ bound₃)
  have hν_pos : 0 < ν₀Star := lt_min (div_pos hUδ (by positivity)) (lt_min (mul_pos (div_pos
    (mul_pos hUδ hε₁.1) (by positivity)) (exp_pos _)) (mul_pos (mul_pos (mul_pos (exp_pos _)
    (div_pos (mul_pos hUδ hC₂_pos) (by positivity))) hP₁_pos) hP₂_pos))
  have hν_lt : ν₀Star < Ueq / (2 * (1 + A)) := (min_le_left _ _).trans_lt (by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [hδ.1, hUeq_pos, hA_pos])
  obtain ⟨ε₂, hε₂, hhold₂⟩ := holder_threshold_exists hm hfkpp hf (half_pos hν_pos)
  let P₃ := (brownianMeasure m 0).real {ω | |brownianCoord 1 ω - c| ≤ ε₂ / 2}
  have hP₃_pos : 0 < P₃ := brownian_abs_sub_pos hm zero_lt_one hc.1.le (half_pos hε₂.1)
  let targ := exp (-Hmin) * P₃⁻¹ * (4 / (ε₂ * C₂)) + 1
  let tStar := max 4 (1 + (Real.log targ + 1) / gap)
  refine ⟨ν₀Star, ⟨hν_pos, hν_lt⟩, tStar, by linarith [le_max_left 4 (1 + (Real.log targ + 1) /
    gap)], fun T hT t ht x x' hux hxx' ↦ ?_⟩
  have hT4 : 4 ≤ T := (le_max_left 4 _).trans hT; have hT_pos : 0 < T := by linarith
  have hbig_exp : exp (-Hmin) * P₃⁻¹ < (ε₂ / 4) * C₂ * exp ((T - 1) * gap) := by
    have h2_exp : targ < exp ((T - 1) * gap) :=
      Real.exp_log (show 0 < targ by have := hε₂.1; dsimp [targ]; positivity) ▸
        exp_lt_exp.mpr (by linarith [(div_le_iff₀ hgap_pos).mp (le_sub_iff_add_le'.mpr
          ((le_max_right 4 (1 + (Real.log targ + 1) / gap)).trans hT))])
    rw [show exp (-Hmin) * P₃⁻¹ = (ε₂ / 4) * C₂ * (targ - 1) by
      dsimp [targ]; field_simp [hε₂.1.ne', hC₂_pos.ne']; ring]
    exact mul_lt_mul_of_pos_left (by linarith) (by have := hε₂.1; positivity)
  let u := continuousMildSolution m s qPos qNeg μ f; let a := (x' - x) / T
  have ha_abs : |a| ≤ c := by rwa [abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos, abs_sub_comm]
  have hx'_eq : x' = x + a * T := by dsimp [a]; field_simp [hT_pos.ne']; ring
  let P_bad : ℝ → Prop := fun τ ↦ ∃ y : ℝ, |y - (x + a * τ)| ≤ R ∧ Ueq - δ ≤ ‖u (t + τ) y‖
  have h_23_step (τTilde yTilde : ℝ) (hτT : 0 ≤ τTilde) (hn : Ueq - δ ≤ ‖u (t + τTilde) yTilde‖) :
      ∀ z : ℝ, |z - yTilde| ≤ ε₁ → (Ueq - δ) / (2 * (1 + A)) ≤ u (t + τTilde) z 0 := fun z hz ↦ by
    have hu_yT : (Ueq - δ) / (1 + A) ≤ u (t + τTilde) yTilde 0 := by
      rw [div_le_iff₀ (by positivity), mul_comm]; exact hn.trans (hA_equiv _ (by linarith) _)
    linarith [(abs_le.mp (hhold₁ (t + τTilde) (by linarith) z yTilde hz)).1,
      show (Ueq - δ) / (1 + A) - (Ueq - δ) / (2 * (1 + A)) = (Ueq - δ) / (2 * (1 + A)) by
        field_simp; ring]
  by_cases hcase1 : ∀ τ ∈ Icc (0 : ℝ) (T - 1), ¬ P_bad τ
  · have hstep1 := fk_tilted_tube_step hm hmono hf ht (S := T - 1) (Δ := T - 1)
      (by linarith [hT4]) le_rfl ha_abs hc.1.le (x := x) (R := R) (δ := δ) (r := ε₂ / 2)
      (cVal := ν₀Star / 2) (half_pos hε₂.1).le (by linarith [hε₂.2])
      (by linarith [hε₂.2, hRm1_gt1]) (half_pos hν_pos).le hC₂_pos.le htilted
      (fun τ hτ y hy ↦ by rw [sub_self] at hτ; exact not_le.mp fun hn ↦ hcase1 τ hτ ⟨y, hy, hn⟩)
      (fun y hy ↦ by
        rw [sub_self, mul_zero, add_zero, add_zero]
        linarith [(abs_le.mp (hhold₂ t ht y x (abs_le.mpr ⟨by linarith [hy.1],
          by linarith [hy.2]⟩))).1])
    have hfinal : ν₀Star * exp (-Hmin) * P₃⁻¹ * exp Hmin * P₃ ≤ u (t + T) x' 0 := by
      simpa only [show t + T - 1 + 1 = t + T by ring, one_mul] using
        fk_ball_step hm hmono hf (by linarith : 0 < t + T - 1) zero_lt_one (z := x + a * (T - 1))
          (x' := x') (c := c) (r := ε₂ / 2) (cVal := ν₀Star * exp (-Hmin) * P₃⁻¹)
          (by rw [show x + a * (T - 1) - x' = -a by rw [hx'_eq]; ring, abs_neg]; exact ha_abs)
          (half_pos hε₂.1).le (by positivity) fun y hy ↦ by
          have hy1 := abs_le.mp hy
          have hle1 : ν₀Star * exp (-Hmin) * P₃⁻¹ ≤
              (ν₀Star / 2) * (C₂ * (ε₂ / 2) * exp ((T - 1) * gap)) := by
            have := mul_le_mul_of_nonneg_left hbig_exp.le hν_pos.le
            linarith [show ν₀Star * ((ε₂ / 4) * C₂ * exp ((T - 1) * gap)) =
              (ν₀Star / 2) * (C₂ * (ε₂ / 2) * exp ((T - 1) * gap)) by ring]
          simpa only [sub_add_cancel, add_sub_assoc] using
            hle1.trans (hstep1 (y - a * (T - 1)) ⟨by linarith, by linarith⟩)
    rwa [show ν₀Star * exp (-Hmin) * P₃⁻¹ * exp Hmin * P₃ = ν₀Star * (exp (-Hmin) * exp Hmin) *
      (P₃⁻¹ * P₃) by ring, ← exp_add, neg_add_cancel, exp_zero, inv_mul_cancel₀ hP₃_pos.ne',
      mul_one, mul_one] at hfinal
  · by_cases hcase2 : ∃ τ ∈ Icc (T - 3) (T - 1), P_bad τ
    · obtain ⟨τTilde, hτT, yTilde, hyT_dist, hnorm⟩ := hcase2
      let Δ₂ := T - τTilde; have hΔ₂_ge1 : 1 ≤ Δ₂ := by dsimp [Δ₂]; linarith [hτT.2]
      have hΔ₂_le3 : Δ₂ ≤ 3 := by dsimp [Δ₂]; linarith [hτT.1]
      have hΔ₂_pos : 0 < Δ₂ := zero_lt_one.trans_le hΔ₂_ge1
      have hd_le : |yTilde - x'| ≤ 3 * c + R := by
        have h_ad : |a * Δ₂| ≤ c * 3 := by
          rw [abs_mul, abs_of_pos hΔ₂_pos]; exact mul_le_mul ha_abs hΔ₂_le3 hΔ₂_pos.le hc.1.le
        rw [show yTilde - x' = (yTilde - (x + a * τTilde)) - a * Δ₂ by
          dsimp [Δ₂]; rw [hx'_eq]; ring]
        exact (abs_sub _ _).trans (by linarith [hyT_dist, h_ad])
      have hfk₃ := fk_ball_step hm hmono hf (by linarith [ht, hτT.1] : 0 < t + τTilde) hΔ₂_pos
        hd_le hε₁.1.le (div_pos hUδ (by positivity)).le
        (h_23_step τTilde yTilde (by linarith [hτT.1]) hnorm)
      rw [show t + τTilde + Δ₂ = t + T by dsimp [Δ₂]; ring] at hfk₃
      have hprob₃ : (2 * ε₁ / √(6 * m * π)) * exp (-((3 * c + R + 1) ^ 2) / (2 * m)) ≤
          (brownianMeasure m 0).real {ω | |brownianCoord Δ₂ ω - (3 * c + R)| ≤ ε₁} := by
        have hsub : {ω : C(ℝ≥0, ℝ) | brownianCoord Δ₂ ω ∈ Icc (3 * c + R - ε₁) (3 * c + R + ε₁)} ⊆
            {ω | |brownianCoord Δ₂ ω - (3 * c + R)| ≤ ε₁} := fun _ hω ↦ by
          simp only [mem_ofPred, mem_Icc] at hω ⊢
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hlo := (brownian_mem_Icc_bounds hm (x := 3 * c + R - ε₁) (y := 3 * c + R + ε₁)
          (by linarith [hc.1, hε₁.2, hRm1_gt1]) (by linarith [hε₁.1]) hΔ₂_pos).1
        rw [show 3 * c + R + ε₁ - (3 * c + R - ε₁) = 2 * ε₁ by ring] at hlo
        have hsqrt : √(2 * π * m * Δ₂) ≤ √(6 * m * π) := Real.sqrt_le_sqrt (by
          rw [show 6 * m * π = 2 * π * m * 3 by ring]
          exact mul_le_mul_of_nonneg_left hΔ₂_le3 (by positivity))
        have hexp : -((3 * c + R + 1) ^ 2) / (2 * m) ≤
            -((3 * c + R + ε₁) ^ 2) / (2 * m * Δ₂) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          have hp := pow_le_pow_left₀ (by linarith [hc.1, hε₁.1, hRm1_gt1])
            (by linarith [hε₁.2] : 3 * c + R + ε₁ ≤ 3 * c + R + 1) 2
          exact (div_le_div_of_nonneg_right hp (by positivity)).trans (div_le_div_of_nonneg_left
            (by positivity) (by positivity) (le_mul_of_one_le_right (by positivity) hΔ₂_ge1))
        exact (mul_le_mul (div_le_div_of_nonneg_left (mul_pos two_pos hε₁.1).le (Real.sqrt_pos.mpr
          (mul_pos (by positivity) hΔ₂_pos)) hsqrt) (exp_le_exp.mpr hexp) (exp_pos _).le
          (div_nonneg (mul_pos two_pos hε₁.1).le (Real.sqrt_nonneg _))).trans
          (hlo.trans (measureReal_mono hsub (measure_ne_top _ _)))
      have hbd2_eq : bound₂ = ((Ueq - δ) / (2 * (1 + A)) * exp (3 * Hmin)) *
          ((2 * ε₁ / √(6 * m * π)) * exp (-((3 * c + R + 1) ^ 2) / (2 * m))) := by
        dsimp [bound₂]; rw [show 3 * Hmin - (3 * c + R + 1) ^ 2 / (2 * m) =
          3 * Hmin + (-((3 * c + R + 1) ^ 2) / (2 * m)) by ring, exp_add]; field_simp
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans <| hbd2_eq.symm ▸ (mul_le_mul
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hΔ₂_le3
          hHmin_neg.le)) (div_pos hUδ (by positivity)).le) hprob₃ (by have := hε₁.1; positivity)
        (by positivity)).trans hfk₃
    · rw [show T - 1 = (T - 3) + 2 by ring] at hcase1 hcase2
      obtain ⟨τTilde, hτT, ⟨yTilde, hyT_dist, hnorm⟩, hτT_after⟩ :=
        propagation_cases_exhaust hcase1 hcase2
      rw [show T - 3 + 2 = T - 1 by ring] at hτT_after
      let cVal3 := (Ueq - δ) / (2 * (1 + A)) * exp Hmin * P₁
      have hcVal3_nn : 0 ≤ cVal3 := by dsimp [cVal3]; positivity
      let Δ₃ := T - τTilde - 2; have hΔ₃_ge1 : 1 ≤ Δ₃ := by dsimp [Δ₃]; linarith [hτT.2]
      have hstep3 := fk_tilted_tube_step hm hmono hf ht (S := T - 1) (Δ := Δ₃) hΔ₃_ge1
        (by dsimp [Δ₃]; linarith [hτT.1]) ha_abs hc.1.le (x := x) (R := R) (δ := δ) (r := 1 / 2)
        (cVal := cVal3) (by norm_num) (by norm_num) (by linarith [hRm1_gt1]) hcVal3_nn hC₂_pos.le
        htilted (fun τ hτ y hy ↦ not_le.mp fun hn ↦ hτT_after τ ⟨by dsimp [Δ₃] at hτ; linarith
          [hτ.1], hτ.2⟩ ⟨y, hy, hn⟩)
        (fun y hy ↦ by
          rw [show (T - 1 - Δ₃) = τTilde + 1 by dsimp [Δ₃]; ring, ← add_assoc]
          have hd : |yTilde - (y + a * (τTilde + 1))| ≤ c + R + 1 := by
            rw [show yTilde - (y + a * (τTilde + 1)) =
              (yTilde - (x + a * τTilde)) + (x - y) - a by ring]
            have h1 : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
            exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
              (by linarith [hyT_dist, h1, ha_abs]))
          have hball := fk_ball_step hm hmono hf (by linarith [ht, hτT.1] : 0 < t + τTilde)
            zero_lt_one hd hε₁.1.le (div_pos hUδ (by positivity)).le
            (h_23_step τTilde yTilde hτT.1 hnorm)
          dsimp only [cVal3, Hmin, P₁]; rwa [one_mul] at hball)
      let cVal4 := exp Hmin * ((Ueq - δ) * C₂ / (4 * (1 + A))) * P₁
      have hfinal : cVal4 * exp Hmin * P₂ ≤ u (t + T) x' 0 := by
        simpa only [show t + T - 1 + 1 = t + T by ring, one_mul] using
          fk_ball_step hm hmono hf (by linarith : 0 < t + T - 1) zero_lt_one
            (z := x + a * (T - 1)) (x' := x') (c := c) (r := 1 / 2) (cVal := cVal4)
            (by rw [show x + a * (T - 1) - x' = -a by rw [hx'_eq]; ring, abs_neg]; exact ha_abs)
            (by norm_num) (by dsimp [cVal4]; positivity) fun y hy ↦ by
            have hmul := mul_le_mul_of_nonneg_left (a := cVal3 * (C₂ * (1 / 2)))
              (show (1 : ℝ) ≤ exp (Δ₃ * gap) from Real.one_le_exp_iff.mpr (mul_nonneg
                (by linarith [hΔ₃_ge1]) hgap_pos.le))
              (mul_nonneg hcVal3_nn (mul_nonneg hC₂_pos.le (by norm_num)))
            have hstep_pt := hstep3 (y - a * (T - 1))
              ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
            rw [sub_add_cancel, ← add_sub_assoc] at hstep_pt
            exact (((by dsimp [cVal3, cVal4]; field_simp; ring :
              cVal4 = cVal3 * (C₂ * (1 / 2)) * 1).symm ▸ hmul).trans_eq
              (by dsimp [gap]; ring)).trans hstep_pt
      have hbd3_eq : bound₃ = cVal4 * exp Hmin * P₂ := by
        dsimp [bound₃, cVal4]; rw [show 2 * Hmin = Hmin + Hmin by ring, exp_add]; ring
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hbd3_eq ▸ hfinal)

/-! ### 3. Theorem 2.6: Spreading Speed under Fisher–KPP Dynamics -/

private lemma upper_speed_bound_u_zero {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hfkpp : IsFisherKPPReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hsupp : Function.support f ⊆ Iic R₀)
    {T : ℝ} (hT : R₀ / criticalSpeed m qPos qNeg μ < T) {x : ℝ}
    (hx : criticalSpeed m qPos qNeg μ * T ≤ x) :
    continuousMildSolution m s qPos qNeg μ f T x 0 ≤
      (√(m * T) / ((criticalSpeed m qPos qNeg μ * T - R₀) * √(2 * π))) *
        exp (criticalSpeed m qPos qNeg μ * R₀ / m) := by
  have hmono := hfkpp.monostable; have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.initial
  let cStar := criticalSpeed m qPos qNeg μ; let Hmax := netGrowthMax qPos qNeg μ
  have hcStar_pos : 0 < cStar := criticalSpeed_pos hm hmono
  have hT_pos : 0 < T := (div_pos hR₀ hcStar_pos).trans hT
  have hcTR_pos : 0 < cStar * T - R₀ := sub_pos.mpr ((div_lt_iff₀' hcStar_pos).mp hT)
  let E : Set C(ℝ≥0, ℝ) := {ω | brownianCoord T ω ≤ R₀}
  have hE : MeasurableSet E :=
    (isClosed_le (continuous_brownianCoord T) continuous_const).measurableSet
  have hae_le1 : ∀ᵐ ω ∂brownianMeasure m x, f (brownianCoord T ω) 0 ≤ 1 :=
    ((quasiMeasurePreserving_brownianCoord hm hT_pos x).ae
      ((ae_norm_le_eLpNorm_toReal hfi.memLp_top).mono fun _ hy ↦
        hy.trans ((ENNReal.toReal_mono ENNReal.one_ne_top hf.eLpNorm_le_one).trans_eq
          ENNReal.toReal_one))).mono fun _ hω ↦ (apply_le_norm_lp_one _ 0).trans hω
  let u := continuousMildSolution m s qPos qNeg μ f
  let F : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ f (brownianCoord T ω) 0 * exp (∫ τ in Icc (0 : ℝ) T,
    ((1 - μ) * qPos.eval ‖u (T - τ) (brownianCoord τ ω)‖ -
      qNeg.eval ‖u (T - τ) (brownianCoord τ ω)‖))
  have hω_le (ω : C(ℝ≥0, ℝ)) (hω : f (brownianCoord T ω) 0 ≤ 1) : F ω ≤ exp (T * Hmax) :=
    (mul_le_mul hω (exp_le_exp.mpr (fkPot_le_mul_Hmax hm hfkpp hf hT_pos ω))
      (exp_pos _).le zero_le_one).trans_eq (one_mul _)
  let FG : C(ℝ≥0, ℝ) → ℝ → ℝ := fun ω τ ↦ ((Ioi (0 : ℝ) ×ˢ univ : Set (ℝ × ℝ)).indicator
    (fun p : ℝ × ℝ ↦ netGrowthRate qPos qNeg μ ‖u p.1 p.2‖)) (T - τ, brownianCoord τ ω)
  have hint_fk : Integrable F (brownianMeasure m x) := by
    refine (integrable_const (exp (T * Hmax))).mono' ?_ (hae_le1.mono fun ω hω ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _),
        abs_of_nonneg (hfi.nonneg (brownianCoord T ω) 0)]; exact hω_le ω hω)
    have hFG_m : Measurable (Function.uncurry FG) :=
      (measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ)
        (((continuous_const.mul qPos.continuous).sub qNeg.continuous).comp_continuousOn
          (continuousMildSolution_contDiff_norm hm hs hq hμ hfi).continuousOn)).comp
        ((measurable_const.sub measurable_snd).prodMk ((continuous_eval.comp
          (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))).measurable.comp
          (measurable_snd.prodMk measurable_fst)))
    have h_eq : (fun ω : C(ℝ≥0, ℝ) ↦ exp (∫ τ in Icc (0 : ℝ) T, ((1 - μ) * qPos.eval
          ‖u (T - τ) (brownianCoord τ ω)‖ - qNeg.eval ‖u (T - τ) (brownianCoord τ ω)‖))) =
        fun ω ↦ exp (∫ τ in Icc (0 : ℝ) T, FG ω τ) := by
      ext ω; congr 1
      rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc : Ico (0 : ℝ) T =ᵐ[volume] Icc 0 T)]
      exact setIntegral_congr_fun measurableSet_Ico fun τ hτ ↦ by
        dsimp only [FG]
        rw [indicator_of_mem (show (T - τ, brownianCoord τ ω) ∈ Ioi (0 : ℝ) ×ˢ univ from
          ⟨mem_Ioi.mpr (sub_pos.mpr hτ.2), trivial⟩), netGrowthRate_apply]
    exact ((((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0).continuous.comp_stronglyMeasurable
      hfi.stronglyMeasurable).aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_brownianCoord hm hT_pos x)).mul
      (h_eq ▸ (measurable_setIntegral_Icc measurable_const measurable_const
        hFG_m).exp).aestronglyMeasurable)
  have hu_le : u T x 0 ≤ exp (T * Hmax) * (brownianMeasure m x).real E := by
    rw [show u T x 0 = continuousMildSolution m s qPos qNeg μ f T x 0 from rfl,
      feynman_kac_u_zero_init hm hs hq hμ hfi hT_pos.le x]
    have hi := integral_mono_ae hint_fk (((integrable_indicator_iff hE).mpr
      (integrableOn_const (C := (1 : ℝ)) (measure_ne_top _ _))).const_mul (exp (T * Hmax)))
      (hae_le1.mono fun ω hω ↦ by
        dsimp only; by_cases hωE : ω ∈ E
        · rw [indicator_of_mem hωE, mul_one]; exact hω_le ω hω
        · rw [indicator_of_notMem hωE, mul_zero]; dsimp only [F]
          rw [show f (brownianCoord T ω) 0 = 0 by
            rw [Function.notMem_support.mp fun hy ↦ hωE (hsupp hy)]; rfl, zero_mul])
    rwa [integral_const_mul, show (fun a ↦ E.indicator (fun _ ↦ (1 : ℝ)) a) =
      E.indicator 1 from rfl, integral_indicator_one hE] at hi
  have hprob : (brownianMeasure m x).real E ≤ (√(m * T) / ((cStar * T - R₀) * √(2 * π))) *
      exp (-((cStar * T - R₀) ^ 2) / (2 * m * T)) := by
    rw [brownianMeasure_real_eq_zero_add m x hE,
      show {ω : C(ℝ≥0, ℝ) | ContinuousMap.const ℝ≥0 x + ω ∈ E} =
        {ω | x - R₀ ≤ -brownianCoord T ω} by
        ext ω; simp only [E, mem_ofPred, brownianCoord_const_add]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
    have hsym : (brownianMeasure m 0).real {ω | x - R₀ ≤ -brownianCoord T ω} =
        (brownianMeasure m 0).real {ω | x - R₀ ≤ brownianCoord T ω} := by
      conv_rhs => rw [← brownianMeasure_eq_map_neg m]
      rw [measureReal_def, measureReal_def, Measure.map_apply continuous_neg.measurable
        (isClosed_le continuous_const (continuous_brownianCoord T)).measurableSet]; rfl
    exact hsym ▸ (measureReal_mono (fun _ hω ↦ (sub_le_sub_right hx R₀).trans hω)
      (measure_ne_top _ _)).trans (brownian_tail_ge_le hm hT_pos hcTR_pos)
  have hexp_comb :
      exp (T * Hmax) * exp (-((cStar * T - R₀) ^ 2) / (2 * m * T)) ≤ exp (cStar * R₀ / m) := by
    rw [← exp_add]; apply exp_le_exp.mpr
    have hH : Hmax = cStar ^ 2 / (2 * m) := by
      dsimp only [cStar, Hmax]; rw [criticalSpeed_sq hm.le hmono]; field_simp
    have hpos : 0 ≤ R₀ ^ 2 / (2 * m * T) := by positivity
    rw [hH]; linarith [show T * (cStar ^ 2 / (2 * m)) + -((cStar * T - R₀) ^ 2) / (2 * m * T) =
      cStar * R₀ / m - R₀ ^ 2 / (2 * m * T) by field_simp; ring]
  refine (hu_le.trans (mul_le_mul_of_nonneg_left hprob (exp_pos _).le)).trans ?_
  rw [mul_left_comm (exp (T * Hmax))]
  exact mul_le_mul_of_nonneg_left hexp_comb (by positivity)

/-- **Theorem 2.6** (`\label{Paper02_spreading_speed_Fisher_KPP}`): under Fisher–KPP reaction
dynamics and compactly-supported-on-the-right initial condition $\mathrm{supp}\, f \subseteq
(-\infty, R_0]$, the solution $u(T, x)$ spreads into $(0, \infty)$ with exact asymptotic speed
$c^* = \sqrt{2 m ((1 - \mu) q_+(0) - q_-(0))}$ across every subpopulation $k \in \mathbb{N}_0$. -/
theorem spreading_speed_Fisher_KPP {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hfkpp : IsFisherKPPReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hsupp : Function.support f ⊆ Iic R₀) :
    Tendsto (fun T : ℝ ↦ sSup ((fun x : ℝ ↦
      ‖continuousMildSolution m s qPos qNeg μ f T x‖) '' Ici (criticalSpeed m qPos qNeg μ * T)))
      atTop (𝓝 0) ∧
    (∃ ν : ℓ¹(ℕ, ℝ), IsNonnegSeq ν ∧ (∀ k : ℕ, 0 < ν k) ∧
      ∀ ε ∈ Ioo (0 : ℝ) (criticalSpeed m qPos qNeg μ), ∀ k : ℕ,
        (∀ᶠ T in atTop, ∀ x ∈ Icc 0 ((criticalSpeed m qPos qNeg μ - ε) * T),
          ν k ≤ continuousMildSolution m s qPos qNeg μ f T x k) ∧
        ν k ≤ Filter.liminf (fun T : ℝ ↦
          sInf ((fun x : ℝ ↦ continuousMildSolution m s qPos qNeg μ f T x k) ''
            Icc 0 ((criticalSpeed m qPos qNeg μ - ε) * T))) atTop) := by
  have hmono := hfkpp.monostable; let u := continuousMildSolution m s qPos qNeg μ f
  let cStar := criticalSpeed m qPos qNeg μ
  have hcStar_pos : 0 < cStar := criticalSpeed_pos hm hmono
  obtain ⟨A, hA_pos, hA_equiv⟩ := exists_total_mass_le_const_mul_u_zero hm hmono hf
  have hA_le : ∀ T > 0, ∀ x : ℝ, ‖u T x‖ ≤ (1 + A) * u T x 0 := fun T hT x ↦ (hA_equiv T hT x).2
  refine ⟨?_, ?_⟩
  · let M : ℝ → ℝ := fun T ↦
      (1 + A) * exp (cStar * R₀ / m) * (2 * √m / (cStar * √(2 * π))) * (√T)⁻¹
    have hM_ev : ∀ᶠ T in atTop, 0 ≤ sSup ((fun x : ℝ ↦ ‖u T x‖) '' Ici (cStar * T)) ∧
        sSup ((fun x : ℝ ↦ ‖u T x‖) '' Ici (cStar * T)) ≤ M T := by
      refine (eventually_gt_atTop (2 * R₀ / cStar)).mono fun T hT2 ↦ ?_
      have hT : R₀ / cStar < T := (div_lt_div_of_pos_right (by linarith) hcStar_pos).trans hT2
      have hT_pos : 0 < T := (div_pos hR₀ hcStar_pos).trans hT
      refine ⟨(norm_nonneg _).trans (le_csSup ⟨1, fun _ ⟨x, _, hx⟩ ↦
          hx ▸ continuousMildSolution_norm_le_one hm hmono hf hT_pos x⟩ ⟨cStar * T, le_rfl, rfl⟩),
        csSup_le ⟨‖u T (cStar * T)‖, cStar * T, le_rfl, rfl⟩ fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ ?_⟩
      have hdiv :
          √(m * T) / ((cStar * T - R₀) * √(2 * π)) ≤ (2 * √m / (cStar * √(2 * π))) * (√T)⁻¹ := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith [(div_lt_iff₀' hcStar_pos).mp hT2] :
            (cStar / 2) * T ≤ cStar * T - R₀) (by positivity))).trans_eq ?_
        rw [Real.sqrt_mul hm.le T]; field_simp [(Real.sqrt_pos.mpr hT_pos).ne', hcStar_pos.ne']
        rw [Real.sq_sqrt hT_pos.le]
      exact (hA_le T hT_pos x).trans <| (mul_le_mul_of_nonneg_left ((upper_speed_bound_u_zero hm
        hfkpp hf hR₀ hsupp hT hx).trans (mul_le_mul_of_nonneg_right hdiv (exp_pos _).le))
        (by linarith)).trans_eq (by dsimp [M]; ring)
    exact squeeze_zero' (hM_ev.mono fun _ h ↦ h.1) (hM_ev.mono fun _ h ↦ h.2) (by
      simpa [M] using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul
        ((1 + A) * exp (cStar * R₀ / m) * (2 * √m / (cStar * √(2 * π)))))
  · let Ueq := netGrowthEquilibrium qPos qNeg μ; let c_fixed : ℝ := cStar / 2
    have hUeq_pos : 0 < Ueq := (netGrowthEquilibrium_mem_Ioo hmono).1
    have hc_fixed : c_fixed ∈ Ioo (0 : ℝ) cStar := ⟨half_pos hcStar_pos, half_lt_self hcStar_pos⟩
    obtain ⟨ν₀Star, hν₀_mem, tStar_fixed, htStar_fixed, hprop_fixed⟩ :=
      u_zero_propagation_mass hm hfkpp hf hA_pos hA_le hc_fixed
    obtain ⟨τ, hτ, R, hR, zStar, hzStar, hgrow⟩ := u_zero_exponential_growth hm hfkpp hf hA_pos
      hA_le ⟨half_pos hUeq_pos, half_lt_self hUeq_pos⟩
    have hu1_pos : 0 < u 1 0 0 := continuousMildSolution_zero_pos hm hmono hf zero_lt_one 0
    obtain ⟨t_seed, ht_seed, y_seed, hy_seed, hu_seed⟩ := hgrow (min (zStar / 2) (u 1 0 0 / 2))
      ⟨lt_min (half_pos hzStar) (half_pos hu1_pos), (min_le_left _ _).trans_lt (half_lt_self
        hzStar)⟩ 1 le_rfl 0 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hu1_pos))
    have hUeq_sub : (netGrowthEquilibrium qPos qNeg μ - Ueq / 2) / (1 + A) =
        netGrowthEquilibrium qPos qNeg μ / (2 * (1 + A)) := by dsimp [Ueq]; field_simp; ring
    obtain ⟨πLow, _, _, hπLow_lim, _, _, hπLow_bound⟩ :=
      exists_mutation_proportion_bounds hm hmono hf
    let ν : ℓ¹(ℕ, ℝ) := (ν₀Star / 2) • lowerEquilibriumLp s qPos μ
    have hleq_pos (k : ℕ) : 0 < lowerEquilibriumLp s qPos μ k := by
      rw [lowerEquilibriumLp_apply hmono]; exact mul_pos (hmono.alphaSeq_pos k)
        (pow_pos (div_pos hmono.birthMin_pos hmono.birthMax_pos) k)
    refine ⟨ν, fun k ↦ mul_nonneg (half_pos hν₀_mem.1).le (hleq_pos k).le,
      fun k ↦ mul_pos (half_pos hν₀_mem.1) (hleq_pos k), fun ε hε k ↦ ?_⟩
    have hc_sub_pos : 0 < cStar - ε := sub_pos.mpr hε.2
    let c : ℝ := max (cStar - ε / 2) (cStar / 2)
    obtain ⟨ν₀_c, hν₀_c_mem, tStar_c, htStar_c, hprop_c⟩ := u_zero_propagation_mass hm hfkpp hf
      hA_pos hA_le (c := c) ⟨(half_pos hcStar_pos).trans_le (le_max_right _ _),
        max_lt (by linarith [hε.1]) (half_lt_self hcStar_pos)⟩
    let z_c : ℝ := min (zStar / 2) (ν₀_c / 2)
    let Δ_c : ℝ := max 0 (τ * Real.log (1 / z_c)); let B_wait : ℝ := max tStar_fixed (R / c_fixed)
    let D : ℝ := Δ_c + B_wait
    have hD_nn : 0 ≤ D := add_nonneg (le_max_left _ _) (htStar_fixed.le.trans (le_max_left _ _))
    have hu0_ev : ∀ᶠ T in atTop, ∀ x ∈ Icc 0 ((cStar - ε) * T), ν₀Star ≤ u T x 0 := by
      refine (eventually_ge_atTop (max (D + t_seed + tStar_c) ((R + c * (D + t_seed)) /
        (ε / 2)))).mono fun T hT x hx ↦ ?_
      let T' : ℝ := T - D
      have hT'_ge : 1 ≤ T' := by dsimp [T', D]; linarith [(le_max_left _ _).trans hT, ht_seed.1]
      have hy_dist : |y_seed - x| ≤ c * (T' - t_seed) := by
        have h1 := (div_le_iff₀ (half_pos hε.1)).mp ((le_max_right _ _).trans hT)
        have h2 : (ε / 2) * T ≤ (c - (cStar - ε)) * T := mul_le_mul_of_nonneg_right
          (by linarith [le_max_left (cStar - ε / 2) (cStar / 2)]) (by linarith [hD_nn, hT'_ge])
        exact (abs_sub _ _).trans ((add_le_add (abs_le.mpr ⟨by linarith [hy_seed.1],
          by linarith [hy_seed.2]⟩ : |y_seed| ≤ R)
          ((abs_of_nonneg hx.1).trans_le hx.2)).trans (by dsimp [T']; linarith))
      have hu_T' : ν₀_c ≤ u T' x 0 := by
        simpa only [add_sub_cancel] using hprop_c (T' - t_seed)
          (by dsimp [T']; linarith [(le_max_left _ _).trans hT]) t_seed ht_seed.1 y_seed x
          (hν₀_c_mem.2.le.trans (hUeq_sub ▸ hu_seed)) hy_dist
      obtain ⟨t₂, ht₂, y₂, hy₂, hu₂⟩ := hgrow z_c
        ⟨lt_min (half_pos hzStar) (half_pos hν₀_c_mem.1),
          (min_le_left _ _).trans_lt (half_lt_self hzStar)⟩ T' hT'_ge x
        ((min_le_right _ _).trans_lt ((half_lt_self hν₀_c_mem.1).trans_le hu_T'))
      have hBw : B_wait ≤ T - t₂ := by
        dsimp [T', D, Δ_c] at *; linarith [ht₂.2, le_max_right (0 : ℝ) (τ * Real.log (1 / z_c))]
      have hy₂_dist : |y₂ - x| ≤ c_fixed * (T - t₂) :=
        (abs_le.mpr ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩).trans (((div_le_iff₀'
          hc_fixed.1).mp (le_max_right _ _)).trans (mul_le_mul_of_nonneg_left hBw hc_fixed.1.le))
      simpa only [add_sub_cancel] using hprop_fixed (T - t₂) ((le_max_left _ _).trans hBw) t₂
        (hT'_ge.trans ht₂.1) y₂ x (hν₀_mem.2.le.trans (hUeq_sub ▸ hu₂)) hy₂_dist
    have h_ev : ∀ᶠ T in atTop, ∀ x ∈ Icc 0 ((cStar - ε) * T), ν k ≤ u T x k := by
      have hπ_ev : ∀ᶠ T in atTop, lowerEquilibriumLp s qPos μ k / 2 ≤ πLow T k :=
        (((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.tendsto _).comp hπLow_lim)
          (Ici_mem_nhds (half_lt_self (hleq_pos k)))
      filter_upwards [hu0_ev, hπ_ev, eventually_gt_atTop (0 : ℝ)] with T hT_u0 hT_π hT_pos x hx
      refine le_trans ?_ (hπLow_bound k T hT_pos x).1
      change (ν₀Star / 2) * lowerEquilibriumLp s qPos μ k ≤ _
      linarith [mul_le_mul hT_π (hT_u0 x hx) hν₀_mem.1.le ((half_pos (hleq_pos k)).le.trans hT_π)]
    have h_inf_ev :
        ∀ᶠ T in atTop, ν k ≤ sInf ((fun x : ℝ ↦ u T x k) '' Icc 0 ((cStar - ε) * T)) :=
      h_ev.mp ((eventually_ge_atTop (0 : ℝ)).mono fun T hT_nn hT_ev ↦ le_csInf ⟨u T 0 k, 0,
        ⟨le_rfl, mul_nonneg hc_sub_pos.le hT_nn⟩, rfl⟩ fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hT_ev x hx)
    have h_bd_le :
        ∀ᶠ T in atTop, sInf ((fun x : ℝ ↦ u T x k) '' Icc 0 ((cStar - ε) * T)) ≤ 1 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun T hT_pos ↦ by
        let S_T := (fun x : ℝ ↦ u T x k) '' Icc 0 ((cStar - ε) * T)
        have hbdd : BddBelow S_T := ⟨0, fun _ ⟨x, _, hfx⟩ ↦ hfx ▸ continuousMildSolution_nonneg
          hm hmono.fitness hmono.poly (Ioo_subset_Icc_self hmono.mu_mem) hf.initial hT_pos.le x k⟩
        exact (csInf_le hbdd ⟨0, ⟨le_rfl, mul_nonneg hc_sub_pos.le hT_pos.le⟩, rfl⟩).trans
          ((apply_le_norm_lp_one _ k).trans
            (continuousMildSolution_norm_le_one hm hmono hf hT_pos 0))
    exact ⟨h_ev, Filter.le_liminf_of_le
      (Filter.isBoundedUnder_of_eventually_le h_bd_le).isCoboundedUnder_ge h_inf_ev⟩

/-- Joint non-vacuity instantiation of Theorem 2.6 in the Foutel-Rodier–Etheridge regime
(`0 ≤ B ≤ 1 / (1 - μ)`) with multiplicative fitness `geometricFitnessSeq` and initial profile
`exampleInitialProfile`, yielding exact spreading speed $c^* = \sqrt{2 m r (1 - \mu)}$. -/
theorem spreading_speed_foutelEtheridge {m r B μ sParam : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hμ : μ ∈ Ioo (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) (1 / (1 - μ)))
    (hs : sParam ∈ Ioo (0 : ℝ) 1) :
    let u := continuousMildSolution m (geometricFitnessSeq sParam)
      (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) μ exampleInitialProfile
    let cStar := √(2 * m * r * (1 - μ))
    IsFisherKPPReaction (geometricFitnessSeq sParam)
        (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) μ ∧
      IsControlledInitialProfile exampleInitialProfile ∧
      Function.support exampleInitialProfile ⊆ Iic (1 : ℝ) ∧
      Tendsto (fun T : ℝ ↦ sSup ((fun x : ℝ ↦ ‖u T x‖) '' Ici (cStar * T))) atTop (𝓝 0) ∧
      (∃ ν : ℓ¹(ℕ, ℝ), IsNonnegSeq ν ∧ (∀ k : ℕ, 0 < ν k) ∧
        ∀ ε ∈ Ioo (0 : ℝ) cStar, ∀ k : ℕ,
          (∀ᶠ T in atTop, ∀ x ∈ Icc 0 ((cStar - ε) * T), ν k ≤ u T x k) ∧
          ν k ≤ Filter.liminf (fun T : ℝ ↦
            sInf ((fun x : ℝ ↦ u T x k) '' Icc 0 ((cStar - ε) * T))) atTop) := by
  have hfkpp := (isFisherKPPReaction_foutelEtheridge_iff hr hB.1 hμ
    (isFitnessSeq_geometricFitnessSeq hs) (strictAnti_geometricFitnessSeq hs)).mpr hB.2
  have hc := criticalSpeed_foutelEtheridge m r B μ
  obtain ⟨hup, hlo⟩ := spreading_speed_Fisher_KPP hm hfkpp
    isControlledInitialProfile_exampleInitialProfile zero_lt_one
    support_exampleInitialProfile_subset
  rw [hc] at hup hlo
  exact ⟨hfkpp, isControlledInitialProfile_exampleInitialProfile,
    support_exampleInitialProfile_subset, hup, hlo⟩

/-- Concrete zero-hypothesis witness of Fisher–KPP spreading speed $c^* = 1$ in the spatial
Muller's ratchet model. -/
theorem spreading_speed_example :
    let u := continuousMildSolution 1 (geometricFitnessSeq (1 / 2))
      (foutelEtheridgeBirthPoly 1 1) (foutelEtheridgeDeathPoly 1 1) (1 / 2)
      exampleInitialProfile
    IsFisherKPPReaction (geometricFitnessSeq (1 / 2))
        (foutelEtheridgeBirthPoly 1 1) (foutelEtheridgeDeathPoly 1 1) (1 / 2) ∧
      IsControlledInitialProfile exampleInitialProfile ∧
      Tendsto (fun T : ℝ ↦ sSup ((fun x : ℝ ↦ ‖u T x‖) '' Ici T)) atTop (𝓝 0) ∧
      (∃ ν : ℓ¹(ℕ, ℝ), IsNonnegSeq ν ∧ (∀ k : ℕ, 0 < ν k) ∧
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ,
          (∀ᶠ T in atTop, ∀ x ∈ Icc 0 ((1 - ε) * T), ν k ≤ u T x k) ∧
          ν k ≤ Filter.liminf (fun T : ℝ ↦
            sInf ((fun x : ℝ ↦ u T x k) '' Icc 0 ((1 - ε) * T))) atTop) := by
  have hinst := spreading_speed_foutelEtheridge (m := 1) (r := 1) (B := 1) (μ := 1 / 2)
    (sParam := 1 / 2) zero_lt_one zero_lt_one (by norm_num) ⟨zero_le_one, by norm_num⟩
    (by norm_num)
  have hc : √(2 * 1 * 1 * (1 - (1 / 2 : ℝ))) = 1 := by norm_num
  rcases hinst with ⟨h1, h2, _, h3, h4⟩
  simp only [hc, one_mul] at h3; rw [hc] at h4
  exact ⟨h1, h2, h3, h4⟩

end Papers.arxiv_2607_12864
