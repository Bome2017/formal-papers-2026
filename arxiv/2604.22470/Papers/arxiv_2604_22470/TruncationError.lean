module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, Hubert Woszczek,
   "Error of discretization of Caputo fractional derivative in weighted spaces",
   arXiv:2604.22470, https://arxiv.org/abs/2604.22470. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22470.Defs

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.IntervalFractional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Boundedness of the Caputo Derivative and Uniform L1 Truncation Error in $W^{2,p}_\omega(0, T)$

This module formalizes Section 2 (Proposition 1 and Theorem 1) of Płociniczak and Woszczek
(`arXiv:2604.22470`), establishing weighted Sobolev mapping and uniform L1 discretization bounds
for the Caputo fractional derivative $D^\alpha$ ($0 < \alpha < 1$) on $(0, T)$ under Muckenhoupt
$A_p(0, T)$ weights ($1 < p < \infty$):

* **Proposition 1 (`caputoDeriv_memWeightedLp` and `weightedLpNorm_caputoDeriv_le`)**:
  $D^\alpha$ maps $W^{1,p}_\omega(0, T)$ boundedly into $L^p_\omega(0, T)$ with
  $\|D^\alpha y\|_{L^p_\omega(0, T)} \le C \|y\|_{W^{1,p}_\omega(0, T)}$.
* **Cellwise Taylor and Hölder estimates**:
  `abs_deriv_sub_diffQuot_le`, `cell_l1_integral_le_holder`, `abs_singular_cell_le`,
  `abs_interior_cell_le`, and `sum_interior_cells_le`.
* **Theorem 1 (`l1_truncation_error_seminorm_bound` and `l1_truncation_error_bound`)**:
  Uniform truncation error bound
  $R_n(y) \le C \tau^{2 - \alpha - 1/p} \Lambda(\omega, \tau) \|y\|_{W^{2,p}_\omega(0, T)}$
  for all $n \le N$ and all $y \in W^{2,p}_\omega(0, T)$, with $C > 0$ depending only on $\alpha$
  and $p$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_22470

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Proposition 1: Boundedness of $D^\alpha : W^{1,p}_\omega(0, T) \to L^p_\omega(0, T)$ -/

section CaputoBoundedness

private lemma aestronglyMeasurable_riemannLiouvilleIntegral {T β : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (riemannLiouvilleIntegral β 0 f) (volume.restrict (Ioo 0 T)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → ℝ := S.indicator fun q ↦ ((q.1 - q.2) ^ (β - 1) / Real.Gamma β) • f q.2
  have hK_meas : AEStronglyMeasurable K (μ₀.prod μ₀) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    exact ((((measurable_fst.sub measurable_snd).pow_const (β - 1)).div_const
      _).aestronglyMeasurable).smul
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hprod : AEStronglyMeasurable (fun t ↦ ∫ s, K (t, s) ∂μ₀) μ₀ :=
    hK_meas.integral_prod_right'
  refine hprod.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [riemannLiouvilleIntegral_def]
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hcongr : (fun s ↦ K (t, s)) =ᵐ[μ₀]
      (Ioo 0 t).indicator fun s ↦ ((t - s) ^ (β - 1) / Real.Gamma β) • f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hst : s < t
    · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
      simp [K, S, hst, indicator_of_mem hmem]
    · simp [K, S, hst]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hsub]

private lemma riemannLiouvilleIntegrable_clamp {T β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    RiemannLiouvilleIntegrable β 0 (fun s ↦ max (-(k : ℝ)) (min (k : ℝ) (f s))) t := by
  rw [riemannLiouvilleIntegrable_iff]
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hclamp_meas : AEStronglyMeasurable
      (fun s ↦ max (-(k : ℝ)) (min (k : ℝ) (f s))) (volume.restrict (Ioo 0 t)) :=
    ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      (hf.mono_measure (Measure.restrict_mono hsub le_rfl)))
  have hdom : IntegrableOn (fun s ↦ ((t - s) ^ (β - 1) / Real.Gamma β) • (k : ℝ)) (Ioo 0 t) :=
    riemannLiouvilleIntegrable_iff.mp
      (ContinuousOn.riemannLiouvilleIntegrable hβ continuousOn_const)
  refine hdom.mono' ((((measurable_const.sub measurable_id).pow_const (β - 1)).div_const
    _).aestronglyMeasurable.smul hclamp_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hk_nonneg : 0 ≤ (t - s) ^ (β - 1) / Real.Gamma β :=
    div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.Gamma_pos_of_pos hβ).le
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ hk_nonneg
  rw [abs_le]
  exact ⟨le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (min_le_left _ _)⟩

private lemma tendsto_riemannLiouvilleIntegral_clamp {β t : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : RiemannLiouvilleIntegrable β 0 f t) :
    Tendsto (fun k : ℕ ↦
        riemannLiouvilleIntegral β 0 (fun s ↦ max (-(k : ℝ)) (min (k : ℝ) (f s))) t)
      atTop (𝓝 (riemannLiouvilleIntegral β 0 f t)) := by
  have hint := riemannLiouvilleIntegrable_iff.mp hf
  simp only [riemannLiouvilleIntegral_def]
  refine tendsto_integral_of_dominated_convergence
    (fun s ↦ ‖((t - s) ^ (β - 1) / Real.Gamma β) • f s‖)
    (fun k ↦ (((measurable_const.sub measurable_id).pow_const (β - 1)).div_const
      _).aestronglyMeasurable.smul
      ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
        (by
          have hpos : ∀ s ∈ Ioo 0 t, (t - s) ^ (β - 1) / Real.Gamma β ≠ 0 := fun s hs ↦
            div_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne'
              (Real.Gamma_pos_of_pos hβ).ne'
          have heq : f =ᵐ[volume.restrict (Ioo 0 t)]
              fun s ↦ ((t - s) ^ (β - 1) / Real.Gamma β)⁻¹ *
                (((t - s) ^ (β - 1) / Real.Gamma β) • f s) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [smul_eq_mul, inv_mul_cancel_left₀ (hpos s hs)]
          exact (((((measurable_const.sub measurable_id).pow_const (β - 1)).div_const
            _).inv).aestronglyMeasurable.mul hint.1).congr heq.symm)))
    hint.norm
    (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      simp only [smul_eq_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (f s)]) (neg_abs_le (f s))),
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg (f s)])
          ((min_le_right _ _).trans (le_abs_self (f s)))⟩)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
  have hev : ∀ᶠ k : ℕ in atTop,
      ((t - s) ^ (β - 1) / Real.Gamma β) • max (-(k : ℝ)) (min (k : ℝ) (f s)) =
        ((t - s) ^ (β - 1) / Real.Gamma β) • f s := by
    obtain ⟨N, hN⟩ := exists_nat_ge |f s|
    filter_upwards [eventually_ge_atTop N] with k hk
    have hle : |f s| ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
    rw [abs_le] at hle
    rw [min_eq_right hle.2, max_eq_right hle.1]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Proposition 1 (Boundedness of $D^\alpha$ on $W^{1,p}_\omega(0, T)$)**:
For $0 < \alpha < 1$, $1 < p < \infty$, $0 < T$, and an interval Muckenhoupt $A_p(0, T)$ weight
$\omega$, there exists a constant $C > 0$ (depending only on $\alpha$, $p$, $T$, and $\omega$) such
that for every $y \in W^{1,p}_\omega(0, T)$, $D^\alpha y \in L^p_\omega(0, T)$ and
$\|D^\alpha y\|_{L^p_\omega(0, T)} \le C \|y\|_{W^{1,p}_\omega(0, T)}$. -/
theorem weightedLpNorm_caputoDeriv_le {α T p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : ℝ → ℝ}, MemWeightedSobolev T 1 p ω y →
      MemWeightedLp T p ω (MeasureTheory.caputoDeriv α 0 y) ∧
        weightedLpNorm T p ω (MeasureTheory.caputoDeriv α 0 y) ≤
          C * weightedSobolevNorm T 1 p ω y := by
  have _ := hα0
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ : 0 < 1 - α := sub_pos.mpr hα1
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (ω t)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    MeasureTheory.lintegral_rpow_riemannLiouvilleIntegral_withDensity_le
      (E := ℝ) hT hβ hp hω.isMuckenhouptWeight_restrict
  refine ⟨(C₀ : ℝ), NNReal.coe_pos.mpr hC₀_pos, fun {y} hy ↦ ?_⟩
  have hdy_int : IntegrableOn (deriv y) (Ioo 0 T) := by
    have h0 := hy.integrableOn_iteratedDeriv_succ hT hp hω (k := 0) zero_lt_one
    rwa [iteratedDeriv_one] at h0
  have hcap_meas_Ioo : AEStronglyMeasurable (MeasureTheory.caputoDeriv α 0 y)
      (volume.restrict (Ioo 0 T)) := by
    have heq : MeasureTheory.caputoDeriv α 0 y =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv y) := by
      ext t; exact MeasureTheory.caputoDeriv_def α 0 y t
    rw [heq]
    exact aestronglyMeasurable_riemannLiouvilleIntegral hdy_int.1
  have hcap_meas : AEStronglyMeasurable (MeasureTheory.caputoDeriv α 0 y)
      (weightedIntervalMeasure T ω) := by
    rw [weightedIntervalMeasure_def]
    exact hcap_meas_Ioo.mono_ac (withDensity_absolutelyContinuous _ _)
  have hae_rl : ∀ᵐ t ∂(volume.withDensity w).restrict (Ioo 0 T),
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t := by
    rw [restrict_withDensity measurableSet_Ioo]
    exact (withDensity_absolutelyContinuous _ _)
      (hy.ae_riemannLiouvilleIntegrable_deriv hα1 hT hp hω le_rfl)
  let f_k : ℕ → ℝ → ℝ := fun k s ↦ max (-(k : ℝ)) (min (k : ℝ) (deriv y s))
  have hlint_le : (∫⁻ t in Ioo 0 T, ‖MeasureTheory.caputoDeriv α 0 y t‖ₑ ^ p
      ∂(volume.withDensity w)) ≤
      (C₀ : ℝ≥0∞) ^ p * ∫⁻ t in Ioo 0 T, ‖deriv y t‖ₑ ^ p ∂(volume.withDensity w) := by
    have hliminf : (∫⁻ t in Ioo 0 T, ‖MeasureTheory.caputoDeriv α 0 y t‖ₑ ^ p
        ∂(volume.withDensity w)) ≤
        liminf (fun k : ℕ ↦ ∫⁻ t in Ioo 0 T,
          ‖MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (f_k k) t‖ₑ ^ p
          ∂(volume.withDensity w)) atTop := by
      have hfatou := lintegral_liminf_le' (u := (atTop : Filter ℕ))
        (μ := (volume.withDensity w).restrict (Ioo 0 T))
        (f := fun k t ↦ ‖MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (f_k k) t‖ₑ ^ p)
        (fun k ↦ by
          have hm_k : AEStronglyMeasurable (f_k k) (volume.restrict (Ioo 0 T)) :=
            (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
              hdy_int.1
          have hm_rl : AEStronglyMeasurable
              (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (f_k k))
              ((volume.withDensity w).restrict (Ioo 0 T)) := by
            rw [restrict_withDensity measurableSet_Ioo]
            exact (aestronglyMeasurable_riemannLiouvilleIntegral hm_k).mono_ac
              (withDensity_absolutelyContinuous _ _)
          exact hm_rl.eNorm.pow_const p)
      refine (lintegral_mono_ae ?_).trans hfatou
      filter_upwards [hae_rl] with t ht
      have ht_tend : Tendsto (fun k : ℕ ↦
          ‖MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (f_k k) t‖ₑ ^ p)
          atTop (𝓝 (‖MeasureTheory.caputoDeriv α 0 y t‖ₑ ^ p)) := by
        rw [MeasureTheory.caputoDeriv_def]
        exact ((ENNReal.continuous_rpow_const.tendsto _).comp
          (continuous_eNorm.tendsto _)).comp (tendsto_riemannLiouvilleIntegral_clamp hβ ht)
      exact ht_tend.liminf_eq.ge
    refine hliminf.trans (sSup_le fun b hb ↦ ?_)
    obtain ⟨k, hk⟩ := eventually_atTop.mp hb
    refine (hk k le_rfl).trans ?_
    have hm_k : AEStronglyMeasurable (f_k k) (volume.restrict (Ioo 0 T)) :=
      (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
        hdy_int.1
    refine (hC₀ hm_k (fun t ht ↦ riemannLiouvilleIntegrable_clamp hβ hdy_int.1 k ht)).trans ?_
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_) _
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le]
    exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (deriv y t)])
      (neg_abs_le (deriv y t))),
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg (deriv y t)])
        ((min_le_right _ _).trans (le_abs_self (deriv y t)))⟩
  have hrest_w : (volume.withDensity w).restrict (Ioo 0 T) = weightedIntervalMeasure T ω := by
    rw [restrict_withDensity measurableSet_Ioo, weightedIntervalMeasure_def]
  rw [hrest_w] at hlint_le
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hdy_lp := memWeightedLp_iff.mp (hy.memWeightedLp_deriv le_rfl)
  have heLp_le : eLpNorm (MeasureTheory.caputoDeriv α 0 y) (ENNReal.ofReal p)
      (weightedIntervalMeasure T ω) ≤
      (C₀ : ℝ≥0∞) * eLpNorm (deriv y) (ENNReal.ofReal p) (weightedIntervalMeasure T ω) := by
    rw [eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top hcap_meas,
      eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top hdy_lp.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ t, ‖MeasureTheory.caputoDeriv α 0 y t‖ₑ ^ p ∂weightedIntervalMeasure T ω) ^ (1 / p)
      _ ≤ ((C₀ : ℝ≥0∞) ^ p *
            ∫⁻ t, ‖deriv y t‖ₑ ^ p ∂weightedIntervalMeasure T ω) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hlint_le (by positivity)
      _ = ((C₀ : ℝ≥0∞) ^ p) ^ (1 / p) *
            (∫⁻ t, ‖deriv y t‖ₑ ^ p ∂weightedIntervalMeasure T ω) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = (C₀ : ℝ≥0∞) *
            (∫⁻ t, ‖deriv y t‖ₑ ^ p ∂weightedIntervalMeasure T ω) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hcap_lp : MemWeightedLp T p ω (MeasureTheory.caputoDeriv α 0 y) := by
    rw [memWeightedLp_iff]
    exact heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hdy_lp.eLpNorm_lt_top)
  refine ⟨hcap_lp, ?_⟩
  rw [weightedLpNorm_def]
  have htoReal : (eLpNorm (MeasureTheory.caputoDeriv α 0 y) (ENNReal.ofReal p)
      (weightedIntervalMeasure T ω)).toReal ≤
      (C₀ : ℝ) * weightedLpNorm T p ω (deriv y) := by
    rw [weightedLpNorm_def]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hdy_lp.eLpNorm_lt_top.ne)
      heLp_le).trans_eq ENNReal.toReal_mul
  exact htoReal.trans (mul_le_mul_of_nonneg_left
    (weightedLpNorm_deriv_le_weightedSobolevNorm_one hp.le hω.nonneg_on
      hω.aemeasurable_ofReal hy) (NNReal.coe_nonneg C₀))

/-- **Proposition 1 (Membership in $L^p_\omega(0, T)$)**:
For $0 < \alpha < 1$, $1 < p < \infty$, $0 < T$, $\omega \in A_p(0, T)$, and
$y \in W^{1,p}_\omega(0, T)$, the Caputo derivative $D^\alpha y$ belongs to $L^p_\omega(0, T)$. -/
theorem caputoDeriv_memWeightedLp {α T p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 1 p ω y) :
    MemWeightedLp T p ω (MeasureTheory.caputoDeriv α 0 y) :=
  let ⟨_, _, h⟩ := weightedLpNorm_caputoDeriv_le hα0 hα1 hp hT hω
  (h hy).1

/-- **Proposition 1 (Additivity on $W^{1,p}_\omega(0, T)$)**:
For $y_1, y_2 \in W^{1,p}_\omega(0, T)$, $D^\alpha(y_1 + y_2) = D^\alpha y_1 + D^\alpha y_2$
almost everywhere on $(0, T)$ and with respect to $\omega(t)\,\mathrm{d}t$. -/
theorem caputoDeriv_add_ae {α T p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : MemWeightedSobolev T 1 p ω y₁) (hy₂ : MemWeightedSobolev T 1 p ω y₂) :
    MeasureTheory.caputoDeriv α 0 (y₁ + y₂) =ᵐ[weightedIntervalMeasure T ω]
      MeasureTheory.caputoDeriv α 0 y₁ + MeasureTheory.caputoDeriv α 0 y₂ := by
  have _ := hα0
  have hd_ae : deriv (y₁ + y₂) =ᵐ[volume.restrict (Ioo 0 T)] deriv y₁ + deriv y₂ := by
    have hd1 := hy₁.ae_hasDerivAt_iteratedDeriv hT zero_lt_one
    have hd2 := hy₂.ae_hasDerivAt_iteratedDeriv hT zero_lt_one
    simp only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] at hd1 hd2
    filter_upwards [hd1, hd2] with s hs1 hs2
    rw [Pi.add_apply, (hs1.add hs2).deriv]
  have hae_Ioo : MeasureTheory.caputoDeriv α 0 (y₁ + y₂) =ᵐ[volume.restrict (Ioo 0 T)]
      MeasureTheory.caputoDeriv α 0 y₁ + MeasureTheory.caputoDeriv α 0 y₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hy₁.ae_riemannLiouvilleIntegrable_deriv hα1 hT hp hω le_rfl,
      hy₂.ae_riemannLiouvilleIntegrable_deriv hα1 hT hp hω le_rfl] with t ht hrl1 hrl2
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv (y₁ + y₂)) t =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv y₁ + deriv y₂) t := by
      simp only [MeasureTheory.riemannLiouvilleIntegral_def]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hd_sub := ae_restrict_of_ae_restrict_of_subset hsub hd_ae
      rw [ae_restrict_iff' measurableSet_Ioo] at hd_sub
      filter_upwards [hd_sub] with s hs hst
      rw [hs hst]
    rw [Pi.add_apply, MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def,
      MeasureTheory.caputoDeriv_def, hcongr,
      MeasureTheory.riemannLiouvilleIntegral_add hrl1 hrl2]
  rw [weightedIntervalMeasure_def]
  exact (withDensity_absolutelyContinuous _ _) hae_Ioo

/-- **Proposition 1 (Scalar homogeneity on $W^{1,p}_\omega(0, T)$)**:
For $c \in \mathbb{R}$ and $y \in W^{1,p}_\omega(0, T)$, $D^\alpha(c y) = c D^\alpha y$
almost everywhere on $(0, T)$ and with respect to $\omega(t)\,\mathrm{d}t$. -/
theorem caputoDeriv_const_smul_ae {α T p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) (c : ℝ) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 1 p ω y) :
    MeasureTheory.caputoDeriv α 0 (c • y) =ᵐ[weightedIntervalMeasure T ω]
      c • MeasureTheory.caputoDeriv α 0 y := by
  have _ := hα0
  have hd_ae : deriv (c • y) =ᵐ[volume.restrict (Ioo 0 T)] c • deriv y := by
    have hd := hy.ae_hasDerivAt_iteratedDeriv hT zero_lt_one
    simp only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] at hd
    filter_upwards [hd] with s hs
    rw [Pi.smul_apply, (hs.const_smul c).deriv]
  have hae_Ioo : MeasureTheory.caputoDeriv α 0 (c • y) =ᵐ[volume.restrict (Ioo 0 T)]
      c • MeasureTheory.caputoDeriv α 0 y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      hy.ae_riemannLiouvilleIntegrable_deriv hα1 hT hp hω le_rfl] with t ht _
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv (c • y)) t =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (c • deriv y) t := by
      simp only [MeasureTheory.riemannLiouvilleIntegral_def]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hd_sub := ae_restrict_of_ae_restrict_of_subset hsub hd_ae
      rw [ae_restrict_iff' measurableSet_Ioo] at hd_sub
      filter_upwards [hd_sub] with s hs hst
      rw [hs hst]
    rw [Pi.smul_apply, MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def,
      hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul]
  rw [weightedIntervalMeasure_def]
  exact (withDensity_absolutelyContinuous _ _) hae_Ioo

end CaputoBoundedness

/-! ### 2. Cellwise Taylor and Hölder Estimates for the L1 Discretization -/

section CellEstimates

private lemma aemeasurable_of_isIntervalMuckenhouptWeight {T p : ℝ} {ω : ℝ → ℝ}
    (hω : IsIntervalMuckenhouptWeight T p ω) :
    AEMeasurable ω (volume.restrict (Ioo 0 T)) := by
  have heq : ω =ᵐ[volume.restrict (Ioo 0 T)] fun η ↦ (ENNReal.ofReal (ω η)).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    rw [ENNReal.toReal_ofReal (hω.nonneg_on η hη)]
  exact (ENNReal.measurable_toReal.comp_aemeasurable hω.aemeasurable_ofReal).congr heq.symm

private lemma integrableOn_secondDeriv_rpow_mul {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p ω y) :
    IntegrableOn (fun η ↦ |iteratedDeriv 2 y η| ^ p * ω η) (Ioo 0 T) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlp := memWeightedLp_iff.mp (hy.memWeightedLp_secondDeriv le_rfl)
  have hfin_lint : (∫⁻ η in Ioo 0 T, ENNReal.ofReal (|iteratedDeriv 2 y η| ^ p * ω η)) < ∞ := by
    have heq : (fun η ↦ ENNReal.ofReal (|iteratedDeriv 2 y η| ^ p * ω η)) =
        (fun η ↦ ENNReal.ofReal (ω η)) * fun η ↦ ‖iteratedDeriv 2 y η‖ₑ ^ p := by
      ext η; dsimp only [Pi.mul_apply]
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
        mul_comm (ENNReal.ofReal (ω η)), ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p)]
    rw [heq, ← lintegral_withDensity_eq_lintegral_mul₀' hω.aemeasurable_ofReal
      (by rw [← weightedIntervalMeasure_def]; exact hlp.aestronglyMeasurable.eNorm.pow_const p)]
    have he := hlp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hlp.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le,
      weightedIntervalMeasure_def] at he
    have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le he.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  have hy2_m := (hy.integrableOn_iteratedDeriv_succ hT hp hω (k := 1) one_lt_two).1
  refine ⟨((hy2_m.norm.aemeasurable.pow_const p).mul
    (aemeasurable_of_isIntervalMuckenhouptWeight hω)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hen : (fun η ↦ ‖|iteratedDeriv 2 y η| ^ p * ω η‖ₑ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun η ↦ ENNReal.ofReal (|iteratedDeriv 2 y η| ^ p * ω η) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hω.nonneg_on η hη))]
  rwa [lintegral_congr_ae hen]

private lemma integral_cell_secondDeriv_rpow_mul_le {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p ω y) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ η in a..b, |iteratedDeriv 2 y η| ^ p * ω η) ^ (1 / p) ≤
      weightedSobolevSeminorm2 T p ω y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hy2_int := integrableOn_secondDeriv_rpow_mul hT hp hω hy
  rw [weightedSobolevSeminorm2_def,
    weightedLpNorm_eq_rpow_integral hp.le hω.nonneg_on hω.aemeasurable_ofReal
      (hy.memWeightedLp_secondDeriv le_rfl),
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine Real.rpow_le_rpow ?_ ?_ (by positivity)
  · exact setIntegral_nonneg measurableSet_Ioo fun η hη ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (hω.nonneg_on η ⟨ha0.trans_lt hη.1, hη.2.trans_le hbT⟩)
  · refine setIntegral_mono_set hy2_int ?_ (ae_of_all _ fun _ hη ↦ Ioo_subset_Ioo ha0 hbT hη)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hω.nonneg_on η hη)

private lemma memLp_of_nonneg_integrable_rpow {μ : Measure ℝ} {p : ℝ} (hp : 0 < p)
    {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[μ] f) (hf_meas : AEStronglyMeasurable f μ)
    (hint : Integrable (fun η ↦ f η ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [MemLp, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf_meas,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hae : (fun η ↦ ‖f η‖ₑ ^ p) =ᵐ[μ] fun η ↦ ENNReal.ofReal (f η ^ p) := by
    filter_upwards [hf_nn] with η hη
    rw [Real.eNorm_of_nonneg hη, ENNReal.ofReal_rpow_of_nonneg hη hp.le]
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (hf_nn.mono fun η hη ↦ Real.rpow_nonneg hη p)]
  exact ENNReal.ofReal_ne_top

/-- **Cellwise Taylor remainder bound**: on each cell $[t_j, t_{j+1}]$, the difference between
$y'(s)$ and the backward difference quotient $u_j = (y(t_{j+1}) - y(t_j)) / \tau$ is bounded by
$\int_{t_j}^{t_{j+1}} |y''(\eta)|\,\mathrm{d}\eta$. -/
theorem abs_deriv_sub_diffQuot_le {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p ω y) {N j : ℕ} (hN : 0 < N) (hj : j < N) {s : ℝ}
    (hs : s ∈ Icc (gridPoint T N j) (gridPoint T N (j + 1))) :
    |deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / (T / (N : ℝ))| ≤
      ∫ η in gridPoint T N j..gridPoint T N (j + 1), |iteratedDeriv 2 y η| := by
  let a : ℝ := gridPoint T N j
  let b : ℝ := gridPoint T N (j + 1)
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hab : b - a = τ := gridPoint_sub_self_succ T N j
  have ha0 : 0 ≤ a := (gridPoint_mem_Icc hT.le (by omega : j ≤ N)).1
  have hbT : b ≤ T := (gridPoint_mem_Icc hT.le (by omega : j + 1 ≤ N)).2
  have hle : a ≤ b := hs.1.trans hs.2
  have hint_y'' : IntervalIntegrable (fun η ↦ |iteratedDeriv 2 y η|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    exact ((hy.integrableOn_iteratedDeriv_succ hT hp hω (k := 1) one_lt_two).mono_set
      (Ioo_subset_Ioo ha0 hbT)).norm
  have hftc1 : ∫ ξ in a..b, deriv y ξ = y b - y a :=
    hy.intervalIntegral_deriv_eq_sub hT hp hω (by omega : 1 ≤ 2) ha0 hle hbT
  have hdy_cont : ContinuousOn (deriv y) (Icc a b) := by
    have hc := ((memWeightedSobolev_iff.mp hy).2 1 (by omega : 1 < 2)).1
    rw [iteratedDeriv_one] at hc
    exact hc.mono (Icc_subset_Icc ha0 hbT)
  have hrepr : deriv y s - (y b - y a) / τ = (1 / τ) * ∫ ξ in a..b, (deriv y s - deriv y ξ) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hdy_cont.intervalIntegrable_of_Icc hle),
      intervalIntegral.integral_const, smul_eq_mul, hab, hftc1]
    field_simp [hτ.ne']
  rw [hrepr, abs_mul, abs_of_pos (one_div_pos.mpr hτ)]
  have hpt : ∀ ξ ∈ uIoc a b, ‖deriv y s - deriv y ξ‖ ≤ ∫ η in a..b, |iteratedDeriv 2 y η| := by
    intro ξ hξ
    rw [uIoc_of_le hle] at hξ
    rw [Real.norm_eq_abs]
    rcases le_or_gt ξ s with hξs | hsξ
    · have hftc2 : ∫ η in ξ..s, iteratedDeriv 2 y η = deriv y s - deriv y ξ :=
        hy.intervalIntegral_secondDeriv_eq_sub hT hp hω le_rfl
          (ha0.trans hξ.1.le) hξs (hs.2.trans hbT)
      rw [← hftc2]
      refine (intervalIntegral.abs_integral_le_integral_abs hξs).trans ?_
      rw [intervalIntegral.integral_of_le hξs, intervalIntegral.integral_of_le hle]
      exact setIntegral_mono_set hint_y''.1
        (ae_of_all _ fun _ ↦ abs_nonneg _)
        (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioc hξ.1.le hs.2 hx)
    · have hftc2 : ∫ η in s..ξ, iteratedDeriv 2 y η = deriv y ξ - deriv y s :=
        hy.intervalIntegral_secondDeriv_eq_sub hT hp hω le_rfl
          (ha0.trans hs.1) hsξ.le (hξ.2.trans hbT)
      rw [← neg_sub (deriv y ξ) (deriv y s), abs_neg, ← hftc2]
      refine (intervalIntegral.abs_integral_le_integral_abs hsξ.le).trans ?_
      rw [intervalIntegral.integral_of_le hsξ.le, intervalIntegral.integral_of_le hle]
      exact setIntegral_mono_set hint_y''.1
        (ae_of_all _ fun _ ↦ abs_nonneg _)
        (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioc hs.1 hξ.2 hx)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [hab, Real.norm_eq_abs, abs_of_pos hτ] at hint_norm
  calc (1 / τ) * |∫ ξ in a..b, (deriv y s - deriv y ξ)|
    _ ≤ (1 / τ) * ((∫ η in a..b, |iteratedDeriv 2 y η|) * τ) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = ∫ η in a..b, |iteratedDeriv 2 y η| := by field_simp [hτ.ne']

/-- **Cellwise Hölder inequality**:
$\int_{t_j}^{t_{j+1}} |y''(\eta)|\,\mathrm{d}\eta \le$
$W_j \left(\int_{t_j}^{t_{j+1}} |y''(\eta)|^p \omega(\eta)\,\mathrm{d}\eta\right)^{1/p}$. -/
theorem cell_l1_integral_le_holder {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p ω y) {N j : ℕ} (hj : j < N) :
    ∫ η in gridPoint T N j..gridPoint T N (j + 1), |iteratedDeriv 2 y η| ≤
      cellDualWeightNorm T p N ω j *
        (∫ η in gridPoint T N j..gridPoint T N (j + 1),
          |iteratedDeriv 2 y η| ^ p * ω η) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let a : ℝ := gridPoint T N j
  let b : ℝ := gridPoint T N (j + 1)
  have ha0 : 0 ≤ a := (gridPoint_mem_Icc hT.le (by omega : j ≤ N)).1
  have hbT : b ≤ T := (gridPoint_mem_Icc hT.le (by omega : j + 1 ≤ N)).2
  have hle : a ≤ b := by
    rw [show b = gridPoint T N (j + 1) from rfl, gridPoint_succ]
    linarith [show (0 : ℝ) ≤ T / (N : ℝ) by positivity]
  have hsub : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha0 hbT
  let μ_j : Measure ℝ := volume.restrict (Ioo a b)
  let f : ℝ → ℝ := fun η ↦ |iteratedDeriv 2 y η| * ω η ^ (1 / p)
  let g : ℝ → ℝ := fun η ↦ ω η ^ (-(1 / p))
  have hf_nn : 0 ≤ᵐ[μ_j] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hω.nonneg_on η (hsub hη)) _)
  have hg_nn : 0 ≤ᵐ[μ_j] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    exact Real.rpow_nonneg (hω.nonneg_on η (hsub hη)) _
  have hω_meas := aemeasurable_of_isIntervalMuckenhouptWeight hω
  have hf_pow_eq : (fun η ↦ f η ^ p) =ᵐ[μ_j] fun η ↦ |iteratedDeriv 2 y η| ^ p * ω η := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    dsimp only [f]
    rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (hω.nonneg_on η (hsub hη)) _),
      ← Real.rpow_mul (hω.nonneg_on η (hsub hη)), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hg_pow_eq : (fun η ↦ g η ^ q) =ᵐ[μ_j] fun η ↦ ω η ^ (-(1 / (p - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    dsimp only [g]
    rw [← Real.rpow_mul (hω.nonneg_on η (hsub hη))]
    congr 1; dsimp only [q]; field_simp [hp0.ne', hp1.ne']
  have hy2_int := integrableOn_secondDeriv_rpow_mul hT hp hω hy
  have hf_memLp : MemLp f (ENNReal.ofReal p) μ_j :=
    memLp_of_nonneg_integrable_rpow hp0 hf_nn
      (((hy.integrableOn_iteratedDeriv_succ hT hp hω (k := 1) one_lt_two).1.mono_set
        hsub).norm.aemeasurable.mul ((hω_meas.mono_set hsub).pow_const _)).aestronglyMeasurable
      ((hy2_int.mono_set hsub).congr hf_pow_eq.symm)
  have hg_memLp : MemLp g (ENNReal.ofReal q) μ_j :=
    memLp_of_nonneg_integrable_rpow (p := q) hpq.symm.pos hg_nn
      ((hω_meas.mono_set hsub).pow_const _).aestronglyMeasurable
      (((hω.integrableOn_rpow_neg hT hp).mono_set hsub).congr hg_pow_eq.symm)
  have hprod_eq : (fun η ↦ |iteratedDeriv 2 y η|) =ᵐ[μ_j] fun η ↦ f η * g η := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hω.ae_pos] with η _ hη_pos
    dsimp only [f, g]
    rw [mul_assoc, ← Real.rpow_add hη_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hholder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn hf_memLp hg_memLp
  have h1q : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp [hp0.ne', hp1.ne']
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hprod_eq]
  refine hholder.trans ?_
  rw [integral_congr_ae hf_pow_eq, integral_congr_ae hg_pow_eq, h1q, mul_comm,
    cellDualWeightNorm_def, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

/-- **Singular cell estimate ($j = n - 1$)**:
the singular cell contribution
$\frac{1}{\Gamma(1-\alpha)} \left|\int_{t_{n-1}}^{t_n} (t_n - s)^{-\alpha}(y'(s) - u_{n-1})
\,\mathrm{d}s\right|$
is bounded above by
$\frac{1}{\Gamma(2-\alpha)} \tau^{2-\alpha-1/p} \Lambda(\omega, \tau)
[y]_{W^{2,p}_\omega(0, T)}$. -/
theorem abs_singular_cell_le {α T p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p ω y) {N n : ℕ} (hN : 0 < N) (hn1 : 1 ≤ n) (hn : n ≤ N) :
    |(1 / Real.Gamma (1 - α)) * ∫ s in gridPoint T N (n - 1)..gridPoint T N n,
        (gridPoint T N n - s) ^ (-α) *
          (deriv y s - (y (gridPoint T N n) - y (gridPoint T N (n - 1))) / (T / (N : ℝ)))| ≤
      (1 / Real.Gamma (2 - α)) * (T / (N : ℝ)) ^ (2 - α - 1 / p) *
        weightModulus T p N ω * weightedSobolevSeminorm2 T p ω y := by
  have _ := hα0
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  let a : ℝ := gridPoint T N (n - 1)
  let b : ℝ := gridPoint T N n
  have hb_eq : b = gridPoint T N ((n - 1) + 1) := by dsimp only [b]; congr 1; omega
  have hab : b - a = τ := by rw [hb_eq]; exact gridPoint_sub_self_succ T N (n - 1)
  have ha0 : 0 ≤ a := (gridPoint_mem_Icc hT.le (by omega : n - 1 ≤ N)).1
  have hbT : b ≤ T := (gridPoint_mem_Icc hT.le hn).2
  have hle : a ≤ b := by linarith
  let Y : ℝ := ∫ η in a..b, |iteratedDeriv 2 y η|
  have hdy_cont : ContinuousOn (deriv y) (Icc a b) := by
    have hc := ((memWeightedSobolev_iff.mp hy).2 1 (by omega : 1 < 2)).1
    rw [iteratedDeriv_one] at hc
    exact hc.mono (Icc_subset_Icc ha0 hbT)
  obtain ⟨M_dy, hM_dy⟩ := isCompact_Icc.exists_bound_of_continuousOn hdy_cont
  let u : ℝ := (y b - y a) / τ
  have hkern_int : IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (-α)) volume a b := by
    have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (-α)) volume 0 τ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 := h0.comp_sub_left b
    simpa [sub_self, show b - τ = a by linarith] using h1.symm
  have hint_prod : IntervalIntegrable
      (fun s : ℝ ↦ (b - s) ^ (-α) * (deriv y s - u)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (b - s) ^ (-α) * (deriv y s - u))
        (volume.restrict (Ioo a b)) :=
      (((measurable_const.sub measurable_id).pow_const (-α)).aestronglyMeasurable).mul
        ((hdy_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.sub
          aestronglyMeasurable_const)
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp
      (hkern_int.const_mul (M_dy + |u|))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hdy_s : |deriv y s| ≤ M_dy := by
      simpa [Real.norm_eq_abs] using hM_dy s (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    exact (abs_sub _ _).trans (add_le_add_left hdy_s |u|)
  have hint_abs : |∫ s in a..b, (b - s) ^ (-α) * (deriv y s - u)| ≤
      Y * ∫ s in a..b, (b - s) ^ (-α) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle hint_prod.abs (hkern_int.const_mul Y) fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hsb
    · simp [Real.zero_rpow (by linarith : -α ≠ 0)]
    · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hsb) _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_pos.mpr hsb).le _)
      have hs_mem : s ∈ Icc (gridPoint T N (n - 1)) (gridPoint T N ((n - 1) + 1)) :=
        ⟨hs.1, hb_eq ▸ hs.2⟩
      simpa [a, b, u, Y, hb_eq] using
        abs_deriv_sub_diffQuot_le hT hp hω hy hN (by omega : n - 1 < N) hs_mem
  have hkern_val : ∫ s in a..b, (b - s) ^ (-α) = τ ^ (1 - α) / (1 - α) := by
    rw [intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (-α)) b, sub_self, hab,
      integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
      Real.zero_rpow h1α.ne', sub_zero]
  have hgamma : (1 / Real.Gamma (1 - α)) * (τ ^ (1 - α) / (1 - α)) =
      (1 / Real.Gamma (2 - α)) * τ ^ (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
    field_simp [h1α.ne', hG.ne']
  have hY_holder : Y ≤ cellDualWeightNorm T p N ω (n - 1) * weightedSobolevSeminorm2 T p ω y := by
    have h1 := cell_l1_integral_le_holder hT hp hω hy (N := N) (j := n - 1) (by omega)
    rw [← hb_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (integral_cell_secondDeriv_rpow_mul_le hT hp hω hy ha0 hle hbT)
      (cellDualWeightNorm_nonneg hT.le p N hω.nonneg_on (by omega)))
  have hsem_nn : 0 ≤ weightedSobolevSeminorm2 T p ω y :=
    (weightedSobolevSeminorm2_def T p ω y).symm ▸ weightedLpNorm_nonneg T p ω (iteratedDeriv 2 y)
  have hY_bound : Y ≤ τ ^ ((p - 1) / p) * weightModulus T p N ω *
      weightedSobolevSeminorm2 T p ω y :=
    hY_holder.trans (mul_le_mul_of_nonneg_right
      (cellDualWeightNorm_le_mul_weightModulus hT p hω.nonneg_on (by omega)) hsem_nn)
  have hexp : τ ^ (1 - α) * τ ^ ((p - 1) / p) = τ ^ (2 - α - 1 / p) := by
    rw [← Real.rpow_add hτ]; congr 1; field_simp [hp0.ne']; ring
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hG)]
  calc (1 / Real.Gamma (1 - α)) * |∫ s in a..b, (b - s) ^ (-α) * (deriv y s - u)|
    _ ≤ (1 / Real.Gamma (1 - α)) * (Y * (τ ^ (1 - α) / (1 - α))) := by
        rw [← hkern_val]
        exact mul_le_mul_of_nonneg_left hint_abs (one_div_nonneg.mpr hG.le)
    _ = ((1 / Real.Gamma (2 - α)) * τ ^ (1 - α)) * Y := by
        rw [← mul_assoc, mul_comm (1 / Real.Gamma (1 - α)) Y, mul_assoc, hgamma]; ring
    _ ≤ ((1 / Real.Gamma (2 - α)) * τ ^ (1 - α)) *
          (τ ^ ((p - 1) / p) * weightModulus T p N ω * weightedSobolevSeminorm2 T p ω y) :=
        mul_le_mul_of_nonneg_left hY_bound
          (mul_nonneg (one_div_nonneg.mpr hG2.le) (Real.rpow_nonneg hτ.le _))
    _ = (1 / Real.Gamma (2 - α)) * τ ^ (2 - α - 1 / p) *
          weightModulus T p N ω * weightedSobolevSeminorm2 T p ω y := by
        rw [← hexp]; ring

/-- **Interior cell estimate ($0 \le j \le n - 2$)**: using orthogonality
$\int_{t_j}^{t_{j+1}} (y'(s) - u_j)\,\mathrm{d}s = 0$ and the mean value theorem on
$s \mapsto (t_n - s)^{-\alpha}$,
$\left|\int_{t_j}^{t_{j+1}} (t_n - s)^{-\alpha}(y'(s) - u_j)\,\mathrm{d}s\right| \le
\alpha \tau^2 (t_n - t_{j+1})^{-\alpha - 1} \int_{t_j}^{t_{j+1}} |y''(\eta)|\,\mathrm{d}\eta$. -/
theorem abs_interior_cell_le {α T p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p ω y) {N n j : ℕ} (hN : 0 < N) (hn : n ≤ N) (hj : j + 1 < n) :
    |∫ s in gridPoint T N j..gridPoint T N (j + 1),
        (gridPoint T N n - s) ^ (-α) *
          (deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / (T / (N : ℝ)))| ≤
      α * (T / (N : ℝ)) ^ 2 * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) *
        ∫ η in gridPoint T N j..gridPoint T N (j + 1), |iteratedDeriv 2 y η| := by
  have _ := hα1
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  let a : ℝ := gridPoint T N j
  let b : ℝ := gridPoint T N (j + 1)
  let tn : ℝ := gridPoint T N n
  have hab : b - a = τ := gridPoint_sub_self_succ T N j
  have ha0 : 0 ≤ a := (gridPoint_mem_Icc hT.le (by omega : j ≤ N)).1
  have hbT : b ≤ T := (gridPoint_mem_Icc hT.le (by omega : j + 1 ≤ N)).2
  have hle : a ≤ b := by linarith
  have hbtn : b < tn := gridPoint_strictMono hT hN hj
  let u : ℝ := (y b - y a) / τ
  let Y : ℝ := ∫ η in a..b, |iteratedDeriv 2 y η|
  have hY_nn : 0 ≤ Y := by
    dsimp only [Y]; rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  have hdy_cont : ContinuousOn (deriv y) (Icc a b) := by
    have hc := ((memWeightedSobolev_iff.mp hy).2 1 (by omega : 1 < 2)).1
    rw [iteratedDeriv_one] at hc
    exact hc.mono (Icc_subset_Icc ha0 hbT)
  have hzero : ∫ s in a..b, (tn - b) ^ (-α) * (deriv y s - u) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hdy_cont.intervalIntegrable_of_Icc hle)
        intervalIntegrable_const,
      hy.intervalIntegral_deriv_eq_sub hT hp hω (by omega : 1 ≤ 2) ha0 hle hbT,
      intervalIntegral.integral_const, smul_eq_mul, hab]
    have hc : τ * u = y b - y a := by dsimp only [u]; field_simp [hτ.ne']
    rw [hc, sub_self, mul_zero]
  have hk_cont : ContinuousOn (fun s : ℝ ↦ (tn - s) ^ (-α)) (Icc a b) :=
    ((continuous_const.sub continuous_id).continuousOn.rpow_const
      fun s hs ↦ Or.inl (sub_pos.mpr (hs.2.trans_lt hbtn)).ne')
  have hint_prod1 : IntervalIntegrable
      (fun s : ℝ ↦ (tn - s) ^ (-α) * (deriv y s - u)) volume a b :=
    (hk_cont.mul (hdy_cont.sub continuousOn_const)).intervalIntegrable_of_Icc hle
  have hint_prod2 : IntervalIntegrable
      (fun s : ℝ ↦ (tn - b) ^ (-α) * (deriv y s - u)) volume a b :=
    (continuousOn_const.mul (hdy_cont.sub continuousOn_const)).intervalIntegrable_of_Icc hle
  have hsub_int : (∫ s in a..b, (tn - s) ^ (-α) * (deriv y s - u)) =
      ∫ s in a..b, ((tn - s) ^ (-α) - (tn - b) ^ (-α)) * (deriv y s - u) := by
    rw [← sub_zero (∫ s in a..b, (tn - s) ^ (-α) * (deriv y s - u)), ← hzero,
      ← intervalIntegral.integral_sub hint_prod1 hint_prod2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hmvt : ∀ s ∈ uIoc a b,
      ‖((tn - s) ^ (-α) - (tn - b) ^ (-α)) * (deriv y s - u)‖ ≤
        α * τ * (tn - b) ^ (-α - 1) * Y := by
    intro s hs
    rw [uIoc_of_le hle] at hs
    rw [Real.norm_eq_abs, abs_mul]
    rcases eq_or_lt_of_le hs.2 with rfl | hsb
    · simp only [sub_self, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hα0.le hτ.le)
        (Real.rpow_nonneg (sub_pos.mpr hbtn).le _)) hY_nn
    · have hk_deriv : ∀ x ∈ Ioo s b,
          HasDerivAt (fun z : ℝ ↦ (tn - z) ^ (-α)) (α * (tn - x) ^ (-α - 1)) x := by
        intro x hx
        have hxtn : 0 < tn - x := sub_pos.mpr (hx.2.trans hbtn)
        have h1 : HasDerivAt (fun z : ℝ ↦ tn - z) (-1) x := by
          simpa using (hasDerivAt_id' x).const_sub tn
        have h2 := h1.rpow_const (p := -α) (Or.inl hxtn.ne')
        convert h2 using 1; ring
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ (tn - z) ^ (-α))
        (fun x : ℝ ↦ α * (tn - x) ^ (-α - 1)) hsb
        (hk_cont.mono (Icc_subset_Icc hs.1.le le_rfl)) hk_deriv
      have hdiff_eq : (tn - s) ^ (-α) - (tn - b) ^ (-α) =
          -(α * (tn - ξ) ^ (-α - 1) * (b - s)) := by
        have h1 : (tn - b) ^ (-α) - (tn - s) ^ (-α) =
            (α * (tn - ξ) ^ (-α - 1)) * (b - s) :=
          (div_eq_iff (sub_ne_zero.mpr hsb.ne')).mp hslope.symm
        linarith
      have hξ_pos : 0 < tn - ξ := sub_pos.mpr (hξ.2.trans hbtn)
      have hb_pos : 0 < tn - b := sub_pos.mpr hbtn
      have hpow_le : (tn - ξ) ^ (-α - 1) ≤ (tn - b) ^ (-α - 1) :=
        Real.rpow_le_rpow_of_nonpos hb_pos (by linarith [hξ.2]) (by linarith)
      have hk_bound : |(tn - s) ^ (-α) - (tn - b) ^ (-α)| ≤
          α * τ * (tn - b) ^ (-α - 1) := by
        rw [hdiff_eq, abs_neg, abs_of_pos (mul_pos (mul_pos hα0
          (Real.rpow_pos_of_pos hξ_pos _)) (sub_pos.mpr hsb))]
        calc α * (tn - ξ) ^ (-α - 1) * (b - s)
          _ ≤ α * (tn - b) ^ (-α - 1) * τ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hα0.le)
                (by linarith [hs.1, hab]) (sub_nonneg.mpr hsb.le) (by positivity)
          _ = α * τ * (tn - b) ^ (-α - 1) := by ring
      have hdu_bound : |deriv y s - u| ≤ Y :=
        abs_deriv_sub_diffQuot_le hT hp hω hy hN (by omega : j < N) ⟨hs.1.le, hsb.le⟩
      exact mul_le_mul hk_bound hdu_bound (abs_nonneg _) (by positivity)
  rw [hsub_int]
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hmvt
  rw [hab, Real.norm_eq_abs, abs_of_pos hτ] at hint_norm
  refine hint_norm.trans_eq ?_
  dsimp only [Y]; ring

private lemma sum_interior_kernel_rpow_le {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    {N n : ℕ} (hN : 0 < N) (hn : n ≤ N) {q : ℝ} (hq : 1 < q) :
    (∑ j ∈ Finset.range (n - 1),
        (gridPoint T N n - gridPoint T N (j + 1)) ^ (-(α + 1) * q)) ≤
      (((α + 1) * q) / ((α + 1) * q - 1)) * (T / (N : ℝ)) ^ (-(α + 1) * q) := by
  have _ := hn
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hαq1 : 1 < (α + 1) * q := by nlinarith
  have hαq_pos : 0 < (α + 1) * q - 1 := sub_pos.mpr hαq1
  have hαq_neg : -(α + 1) * q < 0 := by nlinarith
  rcases le_or_gt n 1 with hn1 | hn2
  · have h0 : n - 1 = 0 := by omega
    rw [h0, Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (div_nonneg (by positivity) hαq_pos.le) (Real.rpow_nonneg hτ.le _)
  · have hm_eq : n - 1 = (n - 2) + 1 := by omega
    rw [hm_eq, Finset.sum_range_succ]
    have hlast_diff : gridPoint T N n - gridPoint T N ((n - 2) + 1) = τ := by
      have hidx1 : (n - 2) + 1 = n - 1 := by omega
      have hidx2 : (n - 1) + 1 = n := by omega
      conv_lhs => rw [hidx1, ← hidx2]
      exact gridPoint_sub_self_succ T N (n - 1)
    have hlast_eq : (gridPoint T N n - gridPoint T N ((n - 2) + 1)) ^ (-(α + 1) * q) =
        τ ^ (-(α + 1) * q) := by rw [hlast_diff]
    have hprev_sum : (∑ j ∈ Finset.range (n - 2),
        (gridPoint T N n - gridPoint T N (j + 1)) ^ (-(α + 1) * q)) ≤
        (1 / ((α + 1) * q - 1)) * τ ^ (-(α + 1) * q) := by
      rcases le_or_gt n 2 with hn2' | hn3
      · have h0 : n - 2 = 0 := by omega
        rw [h0, Finset.range_zero, Finset.sum_empty]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg hτ.le _)
      · have hcell_le : ∀ j ∈ Finset.range (n - 2),
            τ * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-(α + 1) * q) ≤
              ∫ s in gridPoint T N (j + 1)..gridPoint T N (j + 2),
                (gridPoint T N n - s) ^ (-(α + 1) * q) := by
          intro j hj
          have hj_lt : j < n - 2 := Finset.mem_range.mp hj
          let c : ℝ := gridPoint T N (j + 1)
          let d : ℝ := gridPoint T N (j + 2)
          let tn : ℝ := gridPoint T N n
          have hcd : d - c = τ := gridPoint_sub_self_succ T N (j + 1)
          have hle : c ≤ d := by linarith
          have hdtn : d < tn := gridPoint_strictMono hT hN (by omega)
          have hcont : ContinuousOn (fun s : ℝ ↦ (tn - s) ^ (-(α + 1) * q)) (Icc c d) :=
            ((continuous_const.sub continuous_id).continuousOn.rpow_const
              fun s hs ↦ Or.inl (sub_pos.mpr (hs.2.trans_lt hdtn)).ne')
          have hconst_int : ∫ _ in c..d, (tn - c) ^ (-(α + 1) * q) =
              τ * (tn - c) ^ (-(α + 1) * q) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hcd]
          rw [← hconst_int]
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
            (hcont.intervalIntegrable_of_Icc hle) fun s hs ↦ ?_
          exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hs.2.trans_lt hdtn))
            (by linarith [hs.1]) hαq_neg.le
        have hsum_cells : τ * (∑ j ∈ Finset.range (n - 2),
            (gridPoint T N n - gridPoint T N (j + 1)) ^ (-(α + 1) * q)) ≤
            ∫ s in gridPoint T N 1..gridPoint T N (n - 1),
              (gridPoint T N n - s) ^ (-(α + 1) * q) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum hcell_le).trans ?_
          have hadj := intervalIntegral.sum_integral_adjacent_intervals
            (μ := volume) (f := fun s : ℝ ↦ (gridPoint T N n - s) ^ (-(α + 1) * q))
            (a := fun k : ℕ ↦ gridPoint T N (k + 1)) (n := n - 2) fun k hk ↦ by
              have hck : gridPoint T N (k + 1 + 1) < gridPoint T N n :=
                gridPoint_strictMono hT hN (by omega)
              have hcont : ContinuousOn (fun s : ℝ ↦ (gridPoint T N n - s) ^ (-(α + 1) * q))
                  (Icc (gridPoint T N (k + 1)) (gridPoint T N (k + 1 + 1))) :=
                ((continuous_const.sub continuous_id).continuousOn.rpow_const
                  fun s hs ↦ Or.inl (sub_pos.mpr (hs.2.trans_lt hck)).ne')
              exact hcont.intervalIntegrable_of_Icc
                (gridPoint_strictMono hT hN (by omega : k + 1 < k + 1 + 1)).le
          have hidx : (n - 2) + 1 = n - 1 := by omega
          simpa [hidx] using hadj.le
        have hint_val : (∫ s in gridPoint T N 1..gridPoint T N (n - 1),
            (gridPoint T N n - s) ^ (-(α + 1) * q)) ≤
            τ ^ (1 - (α + 1) * q) / ((α + 1) * q - 1) := by
          let tn : ℝ := gridPoint T N n
          let t1 : ℝ := gridPoint T N 1
          let tm : ℝ := gridPoint T N (n - 1)
          have hdiff_m : tn - tm = τ := by
            have hidx : (n - 1) + 1 = n := by omega
            have h1 := gridPoint_sub_self_succ T N (n - 1)
            rwa [hidx] at h1
          have hdiff_1 : tn - t1 = ((n - 1 : ℕ) : ℝ) * τ := by
            dsimp only [tn, t1, τ]
            rw [gridPoint_def, gridPoint_def, Nat.cast_one, one_mul, Nat.cast_sub (by omega)]
            ring
          have h0_not_mem : (0 : ℝ) ∉ uIcc (tn - tm) (tn - t1) := by
            have hle_u : tn - tm ≤ tn - t1 := by
              rw [hdiff_m, hdiff_1]
              have hn1_ge : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
              nlinarith
            rw [uIcc_of_le hle_u, mem_Icc]
            intro h0; linarith [h0.1, hdiff_m]
          rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(α + 1) * q)) tn,
            integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩),
            show -(α + 1) * q + 1 = 1 - (α + 1) * q by ring, hdiff_m, hdiff_1]
          have hneg_denom : 1 - (α + 1) * q = -((α + 1) * q - 1) := by ring
          rw [hneg_denom, div_neg, sub_div]
          have hnonpos :
              0 ≤ (((n - 1 : ℕ) : ℝ) * τ) ^ (-((α + 1) * q - 1)) / ((α + 1) * q - 1) :=
            div_nonneg (Real.rpow_nonneg (by positivity) _) hαq_pos.le
          linarith
        have hτ_div : τ ^ (1 - (α + 1) * q) / ((α + 1) * q - 1) / τ =
            (1 / ((α + 1) * q - 1)) * τ ^ (-(α + 1) * q) := by
          have hrpow : τ ^ (1 - (α + 1) * q) / τ = τ ^ (-(α + 1) * q) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hτ,
              show 1 - (α + 1) * q + -1 = -(α + 1) * q by ring]
          calc τ ^ (1 - (α + 1) * q) / ((α + 1) * q - 1) / τ
            _ = (1 / ((α + 1) * q - 1)) * (τ ^ (1 - (α + 1) * q) / τ) := by ring
            _ = (1 / ((α + 1) * q - 1)) * τ ^ (-(α + 1) * q) := by rw [hrpow]
        have hle_div := (le_div_iff₀' hτ).mpr (hsum_cells.trans hint_val)
        rwa [hτ_div] at hle_div
    rw [hlast_eq]
    have hcoeff : 1 / ((α + 1) * q - 1) + 1 = ((α + 1) * q) / ((α + 1) * q - 1) := by
      field_simp [hαq_pos.ne']; ring
    calc (∑ j ∈ Finset.range (n - 2),
          (gridPoint T N n - gridPoint T N (j + 1)) ^ (-(α + 1) * q)) + τ ^ (-(α + 1) * q)
      _ ≤ (1 / ((α + 1) * q - 1)) * τ ^ (-(α + 1) * q) + τ ^ (-(α + 1) * q) :=
          add_le_add_left hprev_sum _
      _ = (1 / ((α + 1) * q - 1) + 1) * τ ^ (-(α + 1) * q) := by ring
      _ = (((α + 1) * q) / ((α + 1) * q - 1)) * τ ^ (-(α + 1) * q) := by rw [hcoeff]

/-- **Discrete Hölder bound on interior cells ($0 \le j \le n - 2$)**:
$\sum_{j=0}^{n-2} \alpha \tau^2 (t_n - t_{j+1})^{-\alpha - 1}
\int_{t_j}^{t_{j+1}} |y''(\eta)|\,\mathrm{d}\eta$
is bounded above by
$\alpha \left(\frac{(\alpha+1)q}{(\alpha+1)q - 1}\right)^{1/q}
\tau^{2-\alpha-1/p} \Lambda(\omega, \tau) [y]_{W^{2,p}_\omega(0, T)}$
with $q = p/(p-1)$. -/
theorem sum_interior_cells_le {α T p : ℝ} (hα0 : 0 < α) (hp : 1 < p)
    (hT : 0 < T) {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p ω y) {N n : ℕ} (hN : 0 < N) (hn : n ≤ N) :
    (∑ j ∈ Finset.range (n - 1),
        α * (T / (N : ℝ)) ^ 2 * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) *
          ∫ η in gridPoint T N j..gridPoint T N (j + 1), |iteratedDeriv 2 y η|) ≤
      α * (((α + 1) * (p / (p - 1))) / ((α + 1) * (p / (p - 1)) - 1)) ^ ((p - 1) / p) *
        (T / (N : ℝ)) ^ (2 - α - 1 / p) * weightModulus T p N ω *
        weightedSobolevSeminorm2 T p ω y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have h1q : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp [hp0.ne', hp1.ne']
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  let A : ℕ → ℝ := fun j ↦ α * τ ^ 2 * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) *
    cellDualWeightNorm T p N ω j
  let B : ℕ → ℝ := fun j ↦ (∫ η in gridPoint T N j..gridPoint T N (j + 1),
    |iteratedDeriv 2 y η| ^ p * ω η) ^ (1 / p)
  have hA_nn : ∀ j ∈ Finset.range (n - 1), 0 ≤ A j := by
    intro j hj
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    have hdiff_pos : 0 < gridPoint T N n - gridPoint T N (j + 1) :=
      sub_pos.mpr (gridPoint_strictMono hT hN (by omega))
    exact mul_nonneg (mul_nonneg (mul_nonneg hα0.le (sq_nonneg τ))
      (Real.rpow_nonneg hdiff_pos.le _))
      (cellDualWeightNorm_nonneg hT.le p N hω.nonneg_on (by omega))
  have hB_int_nn : ∀ j ∈ Finset.range (n - 1),
      0 ≤ ∫ η in gridPoint T N j..gridPoint T N (j + 1), |iteratedDeriv 2 y η| ^ p * ω η := by
    intro j hj
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    have ha0 : 0 ≤ gridPoint T N j := (gridPoint_mem_Icc hT.le (by omega : j ≤ N)).1
    have hbT : gridPoint T N (j + 1) ≤ T := (gridPoint_mem_Icc hT.le (by omega : j + 1 ≤ N)).2
    have hle : gridPoint T N j ≤ gridPoint T N (j + 1) :=
      (gridPoint_strictMono hT hN (Nat.lt_succ_self j)).le
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun η hη ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (hω.nonneg_on η ⟨ha0.trans_lt hη.1, hη.2.trans_le hbT⟩)
  have hB_nn : ∀ j ∈ Finset.range (n - 1), 0 ≤ B j := fun j hj ↦
    Real.rpow_nonneg (hB_int_nn j hj) _
  have hstep1 : (∑ j ∈ Finset.range (n - 1),
      α * τ ^ 2 * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) *
        ∫ η in gridPoint T N j..gridPoint T N (j + 1), |iteratedDeriv 2 y η|) ≤
      ∑ j ∈ Finset.range (n - 1), A j * B j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    have hdiff_pos : 0 < gridPoint T N n - gridPoint T N (j + 1) :=
      sub_pos.mpr (gridPoint_strictMono hT hN (by omega))
    dsimp only [A, B]
    rw [mul_assoc (α * τ ^ 2 * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1))]
    exact mul_le_mul_of_nonneg_left
      (cell_l1_integral_le_holder hT hp hω hy (by omega : j < N))
      (mul_nonneg (mul_nonneg hα0.le (sq_nonneg τ)) (Real.rpow_nonneg hdiff_pos.le _))
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range (n - 1)) hpq.symm hA_nn hB_nn
  have hB_sum_le : (∑ j ∈ Finset.range (n - 1), B j ^ p) ^ (1 / p) ≤
      weightedSobolevSeminorm2 T p ω y := by
    have hB_pow : ∀ j ∈ Finset.range (n - 1), B j ^ p =
        ∫ η in gridPoint T N j..gridPoint T N (j + 1), |iteratedDeriv 2 y η| ^ p * ω η := by
      intro j hj
      dsimp only [B]
      rw [← Real.rpow_mul (hB_int_nn j hj), one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [Finset.sum_congr rfl hB_pow]
    have hy2_int := integrableOn_secondDeriv_rpow_mul hT hp hω hy
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (f := fun η ↦ |iteratedDeriv 2 y η| ^ p * ω η)
      (a := gridPoint T N) (n := n - 1) fun k hk ↦
        (intervalIntegrable_iff_integrableOn_Ioo_of_le
          (gridPoint_strictMono hT hN (Nat.lt_succ_self k)).le).mpr
          (hy2_int.mono_set (Ioo_subset_Ioo
            (gridPoint_mem_Icc hT.le (by omega : k ≤ N)).1
            (gridPoint_mem_Icc hT.le (by omega : k + 1 ≤ N)).2))
    rw [hadj]
    have h0m : gridPoint T N 0 ≤ gridPoint T N (n - 1) := by
      rw [gridPoint_zero]; exact (gridPoint_mem_Icc hT.le (by omega : n - 1 ≤ N)).1
    exact integral_cell_secondDeriv_rpow_mul_le hT hp hω hy
      (gridPoint_mem_Icc hT.le (by omega : 0 ≤ N)).1 h0m
      (gridPoint_mem_Icc hT.le (by omega : n - 1 ≤ N)).2
  let K : ℝ := α * τ ^ 2 * τ ^ ((p - 1) / p) * weightModulus T p N ω
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg (mul_nonneg hα0.le (sq_nonneg τ)) (Real.rpow_nonneg hτ.le _))
      (weightModulus_nonneg hT.le p N hω.nonneg_on)
  have hA_sum_le : (∑ j ∈ Finset.range (n - 1), A j ^ q) ^ ((p - 1) / p) ≤
      α * (((α + 1) * q) / ((α + 1) * q - 1)) ^ ((p - 1) / p) * τ ^ (2 - α - 1 / p) *
        weightModulus T p N ω := by
    rw [← h1q]
    have hA_pow : ∀ j ∈ Finset.range (n - 1),
        A j ^ q ≤ K ^ q * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-(α + 1) * q) := by
      intro j hj
      have hj_lt : j < n - 1 := Finset.mem_range.mp hj
      have hdiff_pos : 0 < gridPoint T N n - gridPoint T N (j + 1) :=
        sub_pos.mpr (gridPoint_strictMono hT hN (by omega))
      have hAj_le : A j ≤ K * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) := by
        dsimp only [A, K]
        calc α * τ ^ 2 * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) *
              cellDualWeightNorm T p N ω j
          _ ≤ α * τ ^ 2 * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) *
                (τ ^ ((p - 1) / p) * weightModulus T p N ω) :=
              mul_le_mul_of_nonneg_left
                (cellDualWeightNorm_le_mul_weightModulus hT p hω.nonneg_on (by omega))
                (mul_nonneg (mul_nonneg hα0.le (sq_nonneg τ)) (Real.rpow_nonneg hdiff_pos.le _))
          _ = (α * τ ^ 2 * τ ^ ((p - 1) / p) * weightModulus T p N ω) *
                (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) := by ring
      calc A j ^ q
        _ ≤ (K * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1)) ^ q :=
            Real.rpow_le_rpow (hA_nn j hj) hAj_le hpq.symm.pos.le
        _ = K ^ q * ((gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1)) ^ q :=
            Real.mul_rpow hK_nn (Real.rpow_nonneg hdiff_pos.le _)
        _ = K ^ q * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-(α + 1) * q) := by
            rw [← Real.rpow_mul hdiff_pos.le]; congr 2; ring
    have hsum_q : (∑ j ∈ Finset.range (n - 1), A j ^ q) ≤
        K ^ q * ((((α + 1) * q) / ((α + 1) * q - 1)) * τ ^ (-(α + 1) * q)) := by
      refine (Finset.sum_le_sum hA_pow).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_interior_kernel_rpow_le hα0 hT hN hn hq1)
        (Real.rpow_nonneg hK_nn _)
    have hαq_pos : 0 < (α + 1) * q - 1 := by nlinarith
    have hratio_nn : 0 ≤ ((α + 1) * q) / ((α + 1) * q - 1) :=
      div_nonneg (by positivity) hαq_pos.le
    calc (∑ j ∈ Finset.range (n - 1), A j ^ q) ^ (1 / q)
      _ ≤ (K ^ q * ((((α + 1) * q) / ((α + 1) * q - 1)) * τ ^ (-(α + 1) * q))) ^ (1 / q) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hA_nn j hj) _)
            hsum_q (by positivity)
      _ = (K ^ q) ^ (1 / q) *
            ((((α + 1) * q) / ((α + 1) * q - 1)) * τ ^ (-(α + 1) * q)) ^ (1 / q) :=
          Real.mul_rpow (Real.rpow_nonneg hK_nn _)
            (mul_nonneg hratio_nn (Real.rpow_nonneg hτ.le _))
      _ = K * ((((α + 1) * q) / ((α + 1) * q - 1)) ^ (1 / q) * (τ ^ (-(α + 1) * q)) ^ (1 / q)) := by
          rw [← Real.rpow_mul hK_nn, mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one,
            Real.mul_rpow hratio_nn (Real.rpow_nonneg hτ.le _)]
      _ = α * (((α + 1) * q) / ((α + 1) * q - 1)) ^ (1 / q) * τ ^ (2 - α - 1 / p) *
            weightModulus T p N ω := by
          rw [← Real.rpow_mul hτ.le,
            show -(α + 1) * q * (1 / q) = -(α + 1) by field_simp [hpq.symm.pos.ne']]
          dsimp only [K]
          have hexp : τ ^ 2 * τ ^ ((p - 1) / p) * τ ^ (-(α + 1)) = τ ^ (2 - α - 1 / p) := by
            have h2 : τ ^ (2 : ℝ) = τ ^ 2 := Real.rpow_two τ
            rw [← h2, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
            congr 1; field_simp [hp0.ne']; ring
          calc α * τ ^ 2 * τ ^ ((p - 1) / p) * weightModulus T p N ω *
                ((((α + 1) * q) / ((α + 1) * q - 1)) ^ (1 / q) * τ ^ (-(α + 1)))
            _ = α * (((α + 1) * q) / ((α + 1) * q - 1)) ^ (1 / q) *
                  (τ ^ 2 * τ ^ ((p - 1) / p) * τ ^ (-(α + 1))) * weightModulus T p N ω := by ring
            _ = α * (((α + 1) * q) / ((α + 1) * q - 1)) ^ (1 / q) * τ ^ (2 - α - 1 / p) *
                  weightModulus T p N ω := by rw [hexp]
  refine hstep1.trans (hholder.trans ?_)
  rw [h1q]
  exact mul_le_mul hA_sum_le hB_sum_le
    (Real.rpow_nonneg (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hB_nn j hj) _) _)
    (by
      have hαq_pos : 0 < (α + 1) * (p / (p - 1)) - 1 := by nlinarith
      exact mul_nonneg (mul_nonneg (mul_nonneg hα0.le
        (Real.rpow_nonneg (div_nonneg (by positivity) hαq_pos.le) _))
        (Real.rpow_nonneg hτ.le _)) (weightModulus_nonneg hT.le p N hω.nonneg_on))

end CellEstimates

/-! ### 3. Theorem 1: Uniform Truncation Error Bound for the L1 Scheme -/

section MainTheorem

/-- **Theorem 1 (Seminorm form, `th1`)**:
For $0 < \alpha < 1$, $1 < p < \infty$, $0 < T$, and $\omega \in A_p(0, T)$, there exists a constant
$C > 0$ depending only on $\alpha$ and $p$ (independent of $T$, $N$, $n$, $\omega$, and $y$) such
that for every $N \ge 1$, every $n \le N$, and every $y \in W^{2,p}_\omega(0, T)$,
$R_n(y) \le C \tau^{2 - \alpha - 1/p} \Lambda(\omega, \tau) [y]_{W^{2,p}_\omega(0, T)}$. -/
theorem l1_truncation_error_seminorm_bound {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → ∀ {ω : ℝ → ℝ}, IsIntervalMuckenhouptWeight T p ω →
      ∀ {N n : ℕ}, 0 < N → n ≤ N → ∀ {y : ℝ → ℝ}, MemWeightedSobolev T 2 p ω y →
        truncationError α T N y n ≤
          C * (T / (N : ℝ)) ^ (2 - α - 1 / p) * weightModulus T p N ω *
            weightedSobolevSeminorm2 T p ω y := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hαq_pos : 0 < (α + 1) * q - 1 := by nlinarith
  let C : ℝ := (1 / Real.Gamma (2 - α)) +
    (1 / Real.Gamma (1 - α)) * α * (((α + 1) * q) / ((α + 1) * q - 1)) ^ ((p - 1) / p)
  have hC_pos : 0 < C := by
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {T} hT {ω} hω {N n} hN hn {y} hy ↦ ?_⟩
  have hsem_nn : 0 ≤ weightedSobolevSeminorm2 T p ω y :=
    (weightedSobolevSeminorm2_def T p ω y).symm ▸ weightedLpNorm_nonneg T p ω (iteratedDeriv 2 y)
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [truncationError_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le
      (Real.rpow_nonneg (div_nonneg hT.le (Nat.cast_nonneg N)) _))
      (weightModulus_nonneg hT.le p N hω.nonneg_on)) hsem_nn
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let τ : ℝ := T / (N : ℝ)
    have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
    let tn : ℝ := gridPoint T N n
    have htn_mem : tn ∈ Icc 0 T := gridPoint_mem_Icc hT.le hn
    have hrl_int : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) tn :=
      hy.riemannLiouvilleIntegrable_deriv_of_two hα1 le_rfl htn_mem
    have hsub_int : IntegrableOn (fun s : ℝ ↦ (tn - s) ^ (-α) * deriv y s) (Ioo 0 tn) := by
      have h1 := (riemannLiouvilleIntegrable_iff.mp hrl_int).const_mul (Real.Gamma (1 - α))
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      rw [smul_eq_mul, show (1 - α) - 1 = -α by ring]
      field_simp [hG1.ne']
    have hcap_eq : MeasureTheory.caputoDeriv α 0 y tn =
        (1 / Real.Gamma (1 - α)) * ∑ j ∈ Finset.range n,
          ∫ s in gridPoint T N j..gridPoint T N (j + 1), (tn - s) ^ (-α) * deriv y s := by
      rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def]
      have hcap_0_tn :
          (∫ s in Ioo 0 tn, ((tn - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv y s) =
          (1 / Real.Gamma (1 - α)) * ∫ s in (0 : ℝ)..tn, (tn - s) ^ (-α) * deriv y s := by
        rw [intervalIntegral.integral_of_le htn_mem.1, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [smul_eq_mul, show (1 - α) - 1 = -α by ring]; ring
      rw [hcap_0_tn]
      congr 1
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (μ := volume) (f := fun s : ℝ ↦ (tn - s) ^ (-α) * deriv y s)
        (a := gridPoint T N) (n := n) fun k hk ↦
          (intervalIntegrable_iff_integrableOn_Ioo_of_le
            (gridPoint_strictMono hT hN (Nat.lt_succ_self k)).le).mpr
            (hsub_int.mono_set (Ioo_subset_Ioo
              (gridPoint_mem_Icc hT.le (by omega : k ≤ N)).1
              ((gridPoint_strictMono hT hN).monotone (by omega : k + 1 ≤ n))))
      rw [gridPoint_zero] at hadj
      exact hadj.symm
    have hl1_eq : l1Scheme α T N y n =
        (1 / Real.Gamma (1 - α)) * ∑ j ∈ Finset.range n,
          ∫ s in gridPoint T N j..gridPoint T N (j + 1),
            (tn - s) ^ (-α) * ((y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ) := by
      rw [l1Scheme_eq_piecewise_integral hα0 hα1 hT hN y n]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, ← intervalIntegral.integral_mul_const]
    have hdiff_eq : MeasureTheory.caputoDeriv α 0 y tn - l1Scheme α T N y n =
        (1 / Real.Gamma (1 - α)) * ∑ j ∈ Finset.range n,
          ∫ s in gridPoint T N j..gridPoint T N (j + 1),
            (tn - s) ^ (-α) *
              (deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ) := by
      rw [hcap_eq, hl1_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hle_j : gridPoint T N j ≤ gridPoint T N (j + 1) :=
        (gridPoint_strictMono hT hN (Nat.lt_succ_self j)).le
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ (tn - s) ^ (-α) * deriv y s) volume
          (gridPoint T N j) (gridPoint T N (j + 1)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hle_j).mpr
          (hsub_int.mono_set (Ioo_subset_Ioo
            (gridPoint_mem_Icc hT.le (by omega : j ≤ N)).1
            ((gridPoint_strictMono hT hN).monotone (by omega : j + 1 ≤ n))))
      have hint2 : IntervalIntegrable
          (fun s : ℝ ↦ (tn - s) ^ (-α) *
            ((y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ)) volume
          (gridPoint T N j) (gridPoint T N (j + 1)) := by
        have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (-α)) volume
            (tn - gridPoint T N (j + 1)) (tn - gridPoint T N j) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h1 := (h0.comp_sub_left tn).symm
        simpa [sub_sub_cancel] using
          h1.mul_const ((y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ)
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have hsplit_last : (∑ j ∈ Finset.range n,
        ∫ s in gridPoint T N j..gridPoint T N (j + 1),
          (tn - s) ^ (-α) *
            (deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ)) =
        (∑ j ∈ Finset.range (n - 1),
          ∫ s in gridPoint T N j..gridPoint T N (j + 1),
            (tn - s) ^ (-α) *
              (deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ)) +
        ∫ s in gridPoint T N (n - 1)..gridPoint T N n,
          (tn - s) ^ (-α) *
            (deriv y s - (y (gridPoint T N n) - y (gridPoint T N (n - 1))) / τ) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, Finset.sum_range_succ]
      simp only [← hn_eq]
    have h_sing := abs_singular_cell_le hα0 hα1 hp hT hω hy hN hn1 hn
    have h_int_sum : (1 / Real.Gamma (1 - α)) * |∑ j ∈ Finset.range (n - 1),
        ∫ s in gridPoint T N j..gridPoint T N (j + 1),
          (tn - s) ^ (-α) *
            (deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ)| ≤
        ((1 / Real.Gamma (1 - α)) * α *
          (((α + 1) * q) / ((α + 1) * q - 1)) ^ ((p - 1) / p)) *
          τ ^ (2 - α - 1 / p) * weightModulus T p N ω * weightedSobolevSeminorm2 T p ω y := by
      have h1 : |∑ j ∈ Finset.range (n - 1),
          ∫ s in gridPoint T N j..gridPoint T N (j + 1),
            (tn - s) ^ (-α) *
              (deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ)| ≤
          ∑ j ∈ Finset.range (n - 1),
            α * τ ^ 2 * (gridPoint T N n - gridPoint T N (j + 1)) ^ (-α - 1) *
              ∫ η in gridPoint T N j..gridPoint T N (j + 1), |iteratedDeriv 2 y η| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hj_lt : j + 1 < n := by have := Finset.mem_range.mp hj; omega
        exact abs_interior_cell_le hα0 hα1 hp hT hω hy hN hn hj_lt
      calc (1 / Real.Gamma (1 - α)) * |∑ j ∈ Finset.range (n - 1),
            ∫ s in gridPoint T N j..gridPoint T N (j + 1),
              (tn - s) ^ (-α) *
                (deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ)|
        _ ≤ (1 / Real.Gamma (1 - α)) *
              (α * (((α + 1) * q) / ((α + 1) * q - 1)) ^ ((p - 1) / p) *
                τ ^ (2 - α - 1 / p) * weightModulus T p N ω *
                weightedSobolevSeminorm2 T p ω y) :=
            mul_le_mul_of_nonneg_left (h1.trans (sum_interior_cells_le hα0 hp hT hω hy hN hn))
              (one_div_nonneg.mpr hG1.le)
        _ = ((1 / Real.Gamma (1 - α)) * α *
              (((α + 1) * q) / ((α + 1) * q - 1)) ^ ((p - 1) / p)) *
              τ ^ (2 - α - 1 / p) * weightModulus T p N ω *
              weightedSobolevSeminorm2 T p ω y := by ring
    rw [truncationError_def]
    change |MeasureTheory.caputoDeriv α 0 y tn - l1Scheme α T N y n| ≤ _
    rw [hdiff_eq, hsplit_last, mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hG1)]
    calc (1 / Real.Gamma (1 - α)) * |∑ j ∈ Finset.range (n - 1),
          ∫ s in gridPoint T N j..gridPoint T N (j + 1),
            (tn - s) ^ (-α) *
              (deriv y s - (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ)| +
        |(1 / Real.Gamma (1 - α)) *
          ∫ s in gridPoint T N (n - 1)..gridPoint T N n,
            (tn - s) ^ (-α) *
              (deriv y s - (y (gridPoint T N n) - y (gridPoint T N (n - 1))) / τ)|
      _ ≤ ((1 / Real.Gamma (1 - α)) * α *
            (((α + 1) * q) / ((α + 1) * q - 1)) ^ ((p - 1) / p)) *
            τ ^ (2 - α - 1 / p) * weightModulus T p N ω *
            weightedSobolevSeminorm2 T p ω y +
          (1 / Real.Gamma (2 - α)) * τ ^ (2 - α - 1 / p) *
            weightModulus T p N ω * weightedSobolevSeminorm2 T p ω y :=
          add_le_add h_int_sum h_sing
      _ = C * τ ^ (2 - α - 1 / p) * weightModulus T p N ω *
            weightedSobolevSeminorm2 T p ω y := by
          dsimp only [C]; ring

/-- **Theorem 1 (Weighted Sobolev norm form, `th1`)**:
For $0 < \alpha < 1$, $1 < p < \infty$, $0 < T$, and $\omega \in A_p(0, T)$, there exists a constant
$C > 0$ depending only on $\alpha$ and $p$ (independent of $T$, $N$, $n$, $\omega$, and $y$) such
that for every $N \ge 1$, every $n \le N$, and every $y \in W^{2,p}_\omega(0, T)$,
$R_n(y) \le C \tau^{2 - \alpha - 1/p} \Lambda(\omega, \tau) \|y\|_{W^{2,p}_\omega(0, T)}$. -/
theorem l1_truncation_error_bound {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → ∀ {ω : ℝ → ℝ}, IsIntervalMuckenhouptWeight T p ω →
      ∀ {N n : ℕ}, 0 < N → n ≤ N → ∀ {y : ℝ → ℝ}, MemWeightedSobolev T 2 p ω y →
        truncationError α T N y n ≤
          C * (T / (N : ℝ)) ^ (2 - α - 1 / p) * weightModulus T p N ω *
            weightedSobolevNorm T 2 p ω y := by
  obtain ⟨C, hC_pos, hsem⟩ := l1_truncation_error_seminorm_bound hα0 hα1 hp
  refine ⟨C, hC_pos, fun {T} hT {ω} hω {N n} hN hn {y} hy ↦ ?_⟩
  refine (hsem hT hω hN hn hy).trans ?_
  exact mul_le_mul_of_nonneg_left
    (weightedSobolevSeminorm2_le_weightedSobolevNorm_two hp.le hω.nonneg_on
      hω.aemeasurable_ofReal hy)
    (mul_nonneg (mul_nonneg hC_pos.le
      (Real.rpow_nonneg (div_nonneg hT.le (Nat.cast_nonneg N)) _))
      (weightModulus_nonneg hT.le p N hω.nonneg_on))

end MainTheorem

end Papers.arxiv_2604_22470

end
