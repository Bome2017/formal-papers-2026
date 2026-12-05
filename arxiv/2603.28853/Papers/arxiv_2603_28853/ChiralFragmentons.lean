module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28853.ChiralProduct
public import Papers.arxiv_2603_28853.ChiralProductFixedDeltaPhi
public import Papers.arxiv_2603_28853.ChiralProductLimits
public import Papers.arxiv_2603_28853.ClassicalMeasures
public import Papers.arxiv_2603_28853.ClassicalMoments
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.Fragmentons
public import Papers.arxiv_2603_28853.LocalMatching

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Chiral Product Fragmenton Heavying Limits

Formalizes the chiral product quasi-local "fragmenton" three-regime $\alpha$-local rate function
transition of Section 4.2 (`\label{eq:fragmenton_alpha_local}`, `main.tex:1498-1506`, and
Section 4.4 summary `main.tex:1691-1695`) of Poland and Rogelberg, `arXiv:2603.28853v1`, under
standard Lean axioms.

## Main declarations

- `chiralFragmentonHeavying`: `HeavyingSequence` realized by `chiralProductCrossingCorrelator`
  along the fragmenton parameter sequence $L_n = \lfloor M_n^{1 - \alpha_c} / \kappa \rfloor$,
  $\Delta_{\phi, n} = \kappa M_n^{\alpha_c}$, and total dimension
  $\Delta_n = L_n \Delta_{\phi, n} \sim M_n$.
- `chiralFragmenton_rescaledMeasure_tendsto`, `chiralFragmenton_nuChiralFixedL_tendsto`: weak
  convergence of the rescaled OPE measures and fixed-$L$ product measures
  $\nu_{\mathcal{H}}^{(L_n)}$ to `nuZero` $= \delta_{(1/\sqrt{2}, 1/\sqrt{2})}$.
- `chiralFragmenton_hasSuperExpTightness_of_gt`,
  `chiralFragmenton_alphaLocalFreeEnergyReg_tendsto_of_gt`: super-exponential tightness `$(\star)$`
  at every speed $\beta \in (\alpha_c, 1)$ outside $\mathrm{supp}(\nu^{(0)})$ and the resulting
  coherent-state rate function matching for all $\alpha \in (\alpha_c, 1)$.
- `chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_lt`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto_critical`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_gt_lt_one`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto_one`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_gt`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto`: three-regime $\alpha$-local rate function limit
  on all of $\mathbb{R}^2$ for $\alpha \in [0, 1]$ (`main.tex:1500-1506, 1691-1695`).

## Source correspondence

- `\label{eq:fragmenton_alpha_local}` (`main.tex:1498-1506, 1691-1695`):
  `chiralFragmentonHeavying`, `chiralFragmenton_rescaledMeasure_tendsto`,
  `chiralFragmenton_nuChiralFixedL_tendsto`, `chiralFragmenton_hasSuperExpTightness_of_gt`,
  `chiralFragmenton_alphaLocalFreeEnergyReg_tendsto_of_gt`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_lt`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto_critical`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_gt_lt_one`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto_one`,
  `chiralFragmenton_alphaLocalFreeEnergy_tendsto`.
-/

public section

namespace Papers.arxiv_2603_28853

open BoundedContinuousFunction Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Chiral product fragmenton `HeavyingSequence` -/

/-- Chiral product fragmenton `HeavyingSequence` at parameters $\alpha_c \in (0, 1)$ and
$\kappa > 0$, realized by `chiralProductCrossingCorrelator (L n) _ (Δφ n) _` with total scaling
dimension $\Delta_n = L_n \Delta_{\phi, n}$. -/
@[expose] noncomputable def chiralFragmentonHeavying {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) : HeavyingSequence where
  dim n := (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n
  dim_mono _ _ h := mul_le_mul (Nat.cast_le.mpr (gffFragmentonL_mono hαc hκ h))
    ((gffFragmentonDeltaPhi_strictMono hαc hκ).monotone h)
    (gffFragmentonDeltaPhi_pos hκ _).le (Nat.cast_nonneg _)
  dim_tendsto := tendsto_atTop_mono (gffFragmenton_dim_ge_half_M hαc hκ)
    ((gffFragmentonM_tendsto αc κ).atTop_div_const two_pos)
  corr n := chiralProductCrossingCorrelator (gffFragmentonL αc κ n)
    (one_le_gffFragmentonL hαc hκ n) (Δφ := gffFragmentonDeltaPhi αc κ n)
    (gffFragmentonDeltaPhi_pos hκ n)

@[simp] theorem chiralFragmentonHeavying_dim {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    (n : ℕ) : (chiralFragmentonHeavying hαc hκ).dim n =
      (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n := by rfl

@[simp] theorem chiralFragmentonHeavying_corr {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    (n : ℕ) : (chiralFragmentonHeavying hαc hκ).corr n =
      chiralProductCrossingCorrelator (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
        (Δφ := gffFragmentonDeltaPhi αc κ n) (gffFragmentonDeltaPhi_pos hκ n) := by rfl

theorem chiralFragmentonHeavying_dim_div_M_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) : Tendsto (fun n ↦ (chiralFragmentonHeavying hαc hκ).dim n /
      gffFragmentonM αc κ n) atTop (𝓝 1) :=
  gffFragmentonHeavying_dim_div_M_tendsto hαc hκ

/-! ### 2. Weak convergence to $\nu^{(0)}$ and super-exponential tightness for $\beta > \alpha_c$ -/

private lemma chiralFragmenton_tail_exp_le {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ n ≥ N₀,
      ((gffFragmentonL αc κ n : ℝ) * (gffFragmentonDeltaPhi αc κ n /
        (gffFragmentonDeltaPhi αc κ n + 1)) * (min 1 δ) ^ 2 / 32) ≥
      c * gffFragmentonM αc κ n ^ (1 - αc) := by
  obtain ⟨N₀, hN₀⟩ := Eventually.exists_forall_of_atTop
    ((gffFragmentonDeltaPhi_tendsto hαc hκ).eventually_ge_atTop 1)
  set c : ℝ := (min 1 δ) ^ 2 / (128 * κ)
  refine ⟨N₀, c, by positivity, fun n hn ↦ ?_⟩
  have hΔ_ge : 1 ≤ gffFragmentonDeltaPhi αc κ n := hN₀ n hn
  have hfrac : (1 / 2 : ℝ) ≤ gffFragmentonDeltaPhi αc κ n / (gffFragmentonDeltaPhi αc κ n + 1) := by
    rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
  have hL := gffFragmentonL_real_ge_half_ratio hαc hκ n
  have hd_nn : 0 ≤ (min 1 δ) ^ 2 := sq_nonneg _
  calc c * gffFragmentonM αc κ n ^ (1 - αc)
      = (gffFragmentonM αc κ n ^ (1 - αc) / (2 * κ)) * (1 / 2) * (min 1 δ) ^ 2 / 32 := by
        dsimp [c]; field_simp [hκ.ne']; ring
    _ ≤ (gffFragmentonL αc κ n : ℝ) *
          (gffFragmentonDeltaPhi αc κ n / (gffFragmentonDeltaPhi αc κ n + 1)) *
          (min 1 δ) ^ 2 / 32 := by gcongr

private lemma chiralFragmenton_four_mul_L_add_one_pow_four_le {αc κ : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (n : ℕ) :
    4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4 ≤
      (64 / κ ^ 4) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 4 := by
  have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
    exact_mod_cast one_le_gffFragmentonL hαc hκ n
  have hL_le := gffFragmentonL_le_ratio (αc := αc) hκ n
  calc 4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4
      ≤ 4 * (2 * (gffFragmentonL αc κ n : ℝ)) ^ 4 := by gcongr; linarith
    _ = 64 * (gffFragmentonL αc κ n : ℝ) ^ 4 := by ring
    _ ≤ 64 * (gffFragmentonM αc κ n ^ (1 - αc) / κ) ^ 4 := by gcongr
    _ = (64 / κ ^ 4) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 4 := by ring

private lemma tendsto_log_M_rpow_div_four (αc κ : ℝ) {γ : ℝ} (hγ : 0 < γ) (A : ℝ) (hA : 0 < A) :
    Tendsto (fun n ↦ Real.log (A * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 4) /
      (gffFragmentonM αc κ n / 2) ^ γ) atTop (𝓝 0) := by
  have hM_atTop := gffFragmentonM_tendsto αc κ
  have h0 := (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero.comp hM_atTop
  have ht1 : Tendsto (fun n ↦ (4 * (1 - αc) * Real.log (gffFragmentonM αc κ n)) /
      (gffFragmentonM αc κ n / 2) ^ γ) atTop (𝓝 0) := by
    have hm := h0.const_mul (4 * (1 - αc) * (2 : ℝ) ^ γ)
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hM_atTop.eventually_gt_atTop 0] with n hMn
    dsimp [Function.comp_apply]
    rw [Real.div_rpow hMn.le zero_le_two]
    field_simp [(Real.rpow_pos_of_pos hMn γ).ne']
  have ht2 : Tendsto (fun n ↦ Real.log A / (gffFragmentonM αc κ n / 2) ^ γ) atTop (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := Real.log A * (2 : ℝ) ^ γ)).mul
      ((tendsto_rpow_neg_atTop hγ).comp hM_atTop)
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hM_atTop.eventually_gt_atTop 0] with n hMn
    dsimp [Function.comp_apply]
    rw [Real.div_rpow hMn.le zero_le_two, Real.rpow_neg hMn.le]
    field_simp [(Real.rpow_pos_of_pos hMn γ).ne']
  have hsum := ht1.add ht2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hM_atTop.eventually_gt_atTop 0] with n hMn
  rw [← add_div, Real.log_mul hA.ne' (by positivity), Real.log_pow, Nat.cast_ofNat,
    Real.log_rpow hMn]
  ring

private lemma chiralFragmenton_tail_prob_le {αc κ c : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hrate : ((gffFragmentonL αc κ n : ℝ) * (gffFragmentonDeltaPhi αc κ n /
        (gffFragmentonDeltaPhi αc κ n + 1)) * (min 1 δ) ^ 2 / 32) ≥
      c * gffFragmentonM αc κ n ^ (1 - αc)) :
    (((chiralFragmentonHeavying hαc hκ).corr n).rescaledMeasure : Measure R2).real
        {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))} ≤
      4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4 *
        Real.exp (-c * gffFragmentonM αc κ n ^ (1 - αc)) := by
  have htail := chiralCrossingCorrelator_rescaledMeasure_tail_le (gffFragmentonL αc κ n)
    (one_le_gffFragmentonL hαc hκ n) (gffFragmentonDeltaPhi_pos (αc := αc) hκ n) hδ
  have hexp : Real.exp (-((gffFragmentonL αc κ n : ℝ) *
      (gffFragmentonDeltaPhi αc κ n / (gffFragmentonDeltaPhi αc κ n + 1)) * (min 1 δ) ^ 2 / 32)) ≤
      Real.exp (-c * gffFragmentonM αc κ n ^ (1 - αc)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact htail.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Weak convergence of the chiral product fragmenton rescaled OPE measures to the Type 0 Dirac
measure `nuZero` $= \delta_{(1/\sqrt{2}, 1/\sqrt{2})}$. -/
theorem chiralFragmenton_rescaledMeasure_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) :
    Tendsto (fun n ↦ ((chiralFragmentonHeavying hαc hκ).corr n).rescaledMeasure)
      atTop (𝓝 nuZero) := by
  refine tendsto_nuZero_of_tail_tendsto fun {δ} hδ ↦ ?_
  obtain ⟨N₀, c, hc, hrate⟩ := chiralFragmenton_tail_exp_le hαc hκ hδ
  have hM_atTop : Tendsto (fun n ↦ gffFragmentonM αc κ n ^ (1 - αc)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hαc.2)).comp (gffFragmentonM_tendsto αc κ)
  have hpoly : Tendsto (fun n ↦ (64 / κ ^ 4) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 4 *
      Real.exp (-c * gffFragmentonM αc κ n ^ (1 - αc))) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (hM_atTop.const_mul_atTop hc)).const_mul ((64 / κ ^ 4) / c ^ 4)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    dsimp [Function.comp_apply]; field_simp [hc.ne', hκ.ne']
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hpoly
  filter_upwards [eventually_ge_atTop N₀] with n hn
  exact (chiralFragmenton_tail_prob_le hαc hκ hδ (hrate n hn)).trans
    (mul_le_mul_of_nonneg_right (chiralFragmenton_four_mul_L_add_one_pow_four_le hαc hκ n)
      (Real.exp_pos _).le)

private lemma nuZero_support' :
    (nuZero : Measure R2).support = {vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)} := by
  have hdirac : (nuZero : Measure R2) = Measure.dirac (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) :=
    by ext s hs; rw [nuZero_def, diracProba_toMeasure_apply' _ hs, Measure.dirac_apply' _ hs]
  rw [hdirac, Measure.support_dirac, closure_singleton]

private lemma convexHull_nuZero_support' :
    convexHull ℝ (nuZero : Measure R2).support = {vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)} := by
  rw [nuZero_support', convexHull_singleton]

/-- Super-exponential tightness `$(\star)$` holds for the chiral product fragmenton sequence at
every speed $\beta \in (\alpha_c, 1)$. -/
theorem chiralFragmenton_hasSuperExpTightness_of_gt {αc κ β : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) (hβ : β ∈ Set.Ioo αc 1) :
    HasSuperExpTightness (chiralFragmentonHeavying hαc hκ) (nuZero : Measure R2).support β := by
  rw [hasSuperExpTightness_def]; intro δ hδ
  obtain ⟨N₀, c, hc, hrate⟩ := chiralFragmenton_tail_exp_le hαc hκ hδ
  rw [EReal.tendsto_nhds_bot_iff_real]; intro B
  have hexp_atTop : Tendsto (fun n ↦ gffFragmentonM αc κ n ^ (β - αc)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ.1)).comp (gffFragmentonM_tendsto αc κ)
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ.2
  have hlog_div : Tendsto (fun n ↦ Real.log (4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4) /
      ((chiralFragmentonHeavying hαc hκ).dim n ^ (1 - β))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
      (tendsto_log_M_rpow_div_four αc κ h1mβ (64 / κ ^ 4) (by positivity))
    · have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
        exact_mod_cast one_le_gffFragmentonL hαc hκ n
      have h4ge : (1 : ℝ) ≤ 4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4 :=
        one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
      exact div_nonneg (Real.log_nonneg h4ge)
        (Real.rpow_nonneg ((chiralFragmentonHeavying hαc hκ).dim_pos n).le _)
    · have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
        exact_mod_cast one_le_gffFragmentonL hαc hκ n
      have hdim_pos := (chiralFragmentonHeavying hαc hκ).dim_pos n
      have hM_pos := gffFragmentonM_pos αc κ n
      have h1 : Real.log (4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4) ≤
          Real.log ((64 / κ ^ 4) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 4) :=
        Real.log_le_log (by positivity) (chiralFragmenton_four_mul_L_add_one_pow_four_le hαc hκ n)
      have h2 : (gffFragmentonM αc κ n / 2) ^ (1 - β) ≤
          (chiralFragmentonHeavying hαc hκ).dim n ^ (1 - β) :=
        Real.rpow_le_rpow (div_pos hM_pos two_pos).le
          (gffFragmenton_dim_ge_half_M hαc hκ n) h1mβ.le
      have h4ge : (1 : ℝ) ≤ 4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4 :=
        one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
      have hlog_nn : 0 ≤ Real.log ((64 / κ ^ 4) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 4) :=
        (Real.log_nonneg h4ge).trans h1
      gcongr
  filter_upwards [eventually_ge_atTop N₀, hlog_div.eventually (Iio_mem_nhds one_pos),
    hexp_atTop.eventually_gt_atTop ((1 - B) / c)] with n hn hlog1 hMgt
  set p := (((chiralFragmentonHeavying hαc hκ).corr n).rescaledMeasure : Measure R2)
    {η | δ < Metric.infDist η (nuZero : Measure R2).support}
  by_cases hp0 : p = 0
  · simp only [hp0, ENNReal.log_zero, EReal.coe_mul_bot_of_pos
      (inv_pos.mpr (Real.rpow_pos_of_pos ((chiralFragmentonHeavying hαc hκ).dim_pos n) _)),
      EReal.bot_lt_coe]
  have hp_top : p ≠ ∞ := measure_ne_top _ _
  have hp_le_real : p.toReal ≤
      4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4 *
        Real.exp (-c * gffFragmentonM αc κ n ^ (1 - αc)) := by
    have hset : {η : R2 | δ < Metric.infDist η (nuZero : Measure R2).support} ⊆
        {η : R2 | δ ≤ dist η (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2))} := fun η hη ↦ by
      rw [mem_ofPred_eq, nuZero_support', Metric.infDist_singleton] at hη; exact hη.le
    exact (measureReal_mono hset).trans (chiralFragmenton_tail_prob_le hαc hκ hδ (hrate n hn))
  rw [ENNReal.log_pos_real hp0 hp_top, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  have hlog_p : Real.log p.toReal ≤ Real.log (4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4) -
      c * gffFragmentonM αc κ n ^ (1 - αc) := by
    have hl := Real.log_le_log (ENNReal.toReal_pos hp0 hp_top) hp_le_real
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl; linarith
  have hdim_pos : 0 < (chiralFragmentonHeavying hαc hκ).dim n :=
    (chiralFragmentonHeavying hαc hκ).dim_pos n
  have hdim_rpow_pos : 0 < (chiralFragmentonHeavying hαc hκ).dim n ^ (1 - β) :=
    Real.rpow_pos_of_pos hdim_pos _
  have hdiv_rpow : gffFragmentonM αc κ n ^ (β - αc) ≤ gffFragmentonM αc κ n ^ (1 - αc) /
      (chiralFragmentonHeavying hαc hκ).dim n ^ (1 - β) := by
    have hMpos := gffFragmentonM_pos αc κ n
    calc gffFragmentonM αc κ n ^ (β - αc)
        = gffFragmentonM αc κ n ^ (1 - αc) / gffFragmentonM αc κ n ^ (1 - β) := by
          rw [← Real.rpow_sub hMpos]; congr 1; ring
      _ ≤ gffFragmentonM αc κ n ^ (1 - αc) /
            (chiralFragmentonHeavying hαc hκ).dim n ^ (1 - β) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hMpos.le _) hdim_rpow_pos
            (Real.rpow_le_rpow hdim_pos.le (gffFragmenton_dim_bounds hαc hκ n).2 h1mβ.le)
  have hbound : ((chiralFragmentonHeavying hαc hκ).dim n ^ (1 - β))⁻¹ * Real.log p.toReal ≤
      Real.log (4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4) /
        ((chiralFragmentonHeavying hαc hκ).dim n ^ (1 - β)) -
        c * gffFragmentonM αc κ n ^ (β - αc) := by
    rw [inv_mul_eq_div]
    refine (div_le_div_of_nonneg_right hlog_p hdim_rpow_pos.le).trans ?_
    rw [sub_div]; gcongr; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv_rpow hc.le
  have hcM : 1 - B < c * gffFragmentonM αc κ n ^ (β - αc) := by
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hMgt
  linarith

/-- Local matching on $C(\mathbb{R}^2, \mathbb{R})$ for the chiral product fragmenton sequence in
the supercritical regime $\alpha \in (\alpha_c, 1)$ (`main.tex:1502`). -/
theorem chiralFragmenton_alphaLocalFreeEnergyReg_tendsto_of_gt {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Ioo αc 1) :
    Tendsto ((alphaLocalFreeEnergyReg α (chiralFragmentonHeavying hαc hκ).dim).regulatedSeq
      (chiralFragmentonHeavying hαc hκ).corr) atTop
      (𝓝 ⟨fun x : R2 ↦ (x 0 + x 1) / 2, by fun_prop⟩) := by
  set β : ℝ := (αc + α) / 2
  have hβ_gt : αc < β := by dsimp [β]; linarith [hα.1]
  have hβ_lt_α : β < α := by dsimp [β]; linarith [hα.1]
  have hβ_lt1 : β < 1 := hβ_lt_α.trans hα.2
  have htight : HasSuperExpTightness (chiralFragmentonHeavying hαc hκ)
      (convexHull ℝ (nuZero : Measure R2).support) β := by
    rw [convexHull_nuZero_support', ← nuZero_support']
    exact chiralFragmenton_hasSuperExpTightness_of_gt hαc hκ ⟨hβ_gt, hβ_lt1⟩
  have hmatch := (matching_local_rate_functions (chiralFragmenton_rescaledMeasure_tendsto hαc hκ)
    ⟨hαc.1.trans hβ_gt, hβ_lt1⟩).mpr htight α ⟨hβ_lt_α.le, hα.2⟩
  exact hmatch.trans_eq (congrArg 𝓝 (ContinuousMap.ext coherentStateRateFn_nuZero))

/-! ### 3. Three-regime $\alpha$-local rate function limit on all of $\mathbb{R}^2$ -/

private lemma chiralFragmenton_exact_error_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    Tendsto (fun n ↦ (chiralFragmentonHeavying hαc hκ).dim n ^ α *
      (4 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / (chiralFragmentonHeavying hαc hκ).dim n))
      atTop (𝓝 0) := by
  have hdim_pos : ∀ n, 0 < (chiralFragmentonHeavying hαc hκ).dim n :=
    fun n ↦ (chiralFragmentonHeavying hαc hκ).dim_pos n
  have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
  have hlog_M : Tendsto (fun n ↦ 4 * Real.log ((2 / κ) * gffFragmentonM αc κ n ^ (1 - αc)) /
      (gffFragmentonM αc κ n / 2) ^ (1 - α)) atTop (𝓝 0) := by
    have ht := tendsto_log_M_rpow_div_four αc κ h1mα (16 / κ ^ 4) (by positivity)
    refine ht.congr' ?_
    filter_upwards [(gffFragmentonM_tendsto αc κ).eventually_gt_atTop 0] with n _
    rw [show (16 / κ ^ 4) * (gffFragmentonM αc κ n ^ (1 - αc)) ^ 4 =
      ((2 / κ) * gffFragmentonM αc κ n ^ (1 - αc)) ^ 4 by ring, Real.log_pow, Nat.cast_ofNat]
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hlog_M
  · have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
      exact_mod_cast one_le_gffFragmentonL hαc hκ n
    exact mul_nonneg (Real.rpow_nonneg (hdim_pos n).le _)
      (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (hdim_pos n).le)
  · have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by
      exact_mod_cast one_le_gffFragmentonL hαc hκ n
    have hL_le : (gffFragmentonL αc κ n : ℝ) + 1 ≤
        (2 / κ) * gffFragmentonM αc κ n ^ (1 - αc) := by
      have hr := gffFragmentonL_le_ratio (αc := αc) hκ n
      have hM1 : 1 ≤ gffFragmentonM αc κ n ^ (1 - αc) / κ := by
        have := gffFragmentonL_real_ge_half_ratio hαc hκ n
        linarith
      rw [show (2 / κ) * gffFragmentonM αc κ n ^ (1 - αc) =
        2 * (gffFragmentonM αc κ n ^ (1 - αc) / κ) by ring]; linarith
    have heq : (chiralFragmentonHeavying hαc hκ).dim n ^ α *
        (4 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) /
          (chiralFragmentonHeavying hαc hκ).dim n) =
        4 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) /
          (chiralFragmentonHeavying hαc hκ).dim n ^ (1 - α) := by
      set d := (chiralFragmentonHeavying hαc hκ).dim n
      have hp : d ^ (1 - α) * d ^ α = d := by
        rw [← Real.rpow_add (hdim_pos n), sub_add_cancel, Real.rpow_one]
      have ha_pos : d ^ α ≠ 0 := (Real.rpow_pos_of_pos (hdim_pos n) α).ne'
      have h1_pos : d ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos (hdim_pos n) _).ne'
      calc d ^ α * (4 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / d)
          = d ^ α * (4 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) /
              (d ^ (1 - α) * d ^ α)) := by rw [hp]
        _ = 4 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / d ^ (1 - α) := by
            field_simp [ha_pos, h1_pos]
    rw [heq]
    exact div_le_div₀ (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hL_le) (by norm_num))
      (Real.rpow_pos_of_pos (div_pos (gffFragmentonM_pos αc κ n) two_pos) _)
      (Real.rpow_le_rpow (div_pos (gffFragmentonM_pos αc κ n) two_pos).le
        (gffFragmenton_dim_ge_half_M hαc hκ n) h1mα.le)

private lemma chiralFragmenton_deltaPhi_div_dim_rpow_eq {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) (α : ℝ) (n : ℕ) :
    gffFragmentonDeltaPhi αc κ n / (chiralFragmentonHeavying hαc hκ).dim n ^ α =
      κ * (((chiralFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α)⁻¹ *
        gffFragmentonM αc κ n ^ (αc - α) := by
  have hM := gffFragmentonM_pos αc κ n
  have hd := (chiralFragmentonHeavying hαc hκ).dim_pos n
  have hdim_eq : (chiralFragmentonHeavying hαc hκ).dim n ^ α =
      ((chiralFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α *
        gffFragmentonM αc κ n ^ α := by
    rw [← Real.mul_rpow (div_pos hd hM).le hM.le, div_mul_cancel₀ _ hM.ne']
  have hpow : gffFragmentonM αc κ n ^ αc / gffFragmentonM αc κ n ^ α =
      gffFragmentonM αc κ n ^ (αc - α) := (Real.rpow_sub hM αc α).symm
  rw [hdim_eq, gffFragmentonDeltaPhi_def]
  calc κ * gffFragmentonM αc κ n ^ αc /
        (((chiralFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α *
          gffFragmentonM αc κ n ^ α)
      = κ * (((chiralFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α)⁻¹ *
          (gffFragmentonM αc κ n ^ αc / gffFragmentonM αc κ n ^ α) := by ring
    _ = _ := by rw [hpow]

private lemma chiralFragmenton_dim_div_M_inv_rpow_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) (α : ℝ) :
    Tendsto
      (fun n ↦ κ * (((chiralFragmentonHeavying hαc hκ).dim n / gffFragmentonM αc κ n) ^ α)⁻¹)
      atTop (𝓝 κ) := by
  have hpow := (chiralFragmentonHeavying_dim_div_M_tendsto hαc hκ).rpow
    (tendsto_const_nhds (x := α)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hpow
  simpa using (hpow.inv₀ one_ne_zero).const_mul κ

/-- Subcritical chiral product fragmenton $\alpha$-local rate function limit
($\alpha \in [0, \alpha_c)$): $\lambda_{\mathcal{H}}^{(M_*)}(\alpha; \boldsymbol{x}) =
\max(0, x_0) + \max(0, x_1)$ (`main.tex:1504`). -/
theorem chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_lt {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Ico 0 αc) (x : R2) :
    Tendsto (fun n ↦ ((chiralFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x)
      atTop (𝓝 (max 0 (x 0) + max 0 (x 1))) := by
  have herr1 := chiralFragmenton_exact_error_tendsto hαc hκ ⟨hα.1, hα.2.trans hαc.2⟩
  have hdiv_atTop : Tendsto (fun n ↦ gffFragmentonDeltaPhi αc κ n /
      (chiralFragmentonHeavying hαc hκ).dim n ^ α) atTop atTop := by
    simp_rw [chiralFragmenton_deltaPhi_div_dim_rpow_eq hαc hκ α]
    exact (chiralFragmenton_dim_div_M_inv_rpow_tendsto hαc hκ α).pos_mul_atTop hκ
      ((tendsto_rpow_atTop (sub_pos.mpr hα.2)).comp (gffFragmentonM_tendsto αc κ))
  have herr2 : Tendsto (fun n ↦ 4 * Real.log 3 /
      (gffFragmentonDeltaPhi αc κ n / (chiralFragmentonHeavying hαc hκ).dim n ^ α))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hdiv_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using herr1.add herr2)
  set Δ := (chiralFragmentonHeavying hαc hκ).dim n
  set y : R2 := (Δ ^ α)⁻¹ • x
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos ((chiralFragmentonHeavying hαc hκ).dim_pos n) α
  have hmax : Δ ^ α * (max 0 (y 0) + max 0 (y 1)) = max 0 (x 0) + max 0 (x 1) := by
    simp only [y, PiLp.smul_apply, smul_eq_mul, mul_add, mul_max_of_nonneg _ _ hΔα_pos.le,
      mul_zero, ← mul_assoc, mul_inv_cancel₀ hΔα_pos.ne', one_mul]
  have hb1 : |((chiralFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x -
      Δ ^ α * chiralExactRateFn (gffFragmentonDeltaPhi αc κ n) y| ≤
      Δ ^ α * (4 * Real.log ((gffFragmentonL αc κ n : ℝ) + 1) / Δ) := by
    rw [CrossingCorrelator.alphaLocalFreeEnergy_eq_rescale, ← mul_sub, abs_mul, abs_of_pos hΔα_pos]
    exact mul_le_mul_of_nonneg_left (abs_chiralProductCrossingCorrelator_dynFreeEnergy_sub_exact_le
      (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
      (gffFragmentonDeltaPhi_pos hκ n) y) hΔα_pos.le
  have hb2 : |Δ ^ α * chiralExactRateFn (gffFragmentonDeltaPhi αc κ n) y -
        (max 0 (x 0) + max 0 (x 1))| ≤
      4 * Real.log 3 / (gffFragmentonDeltaPhi αc κ n / Δ ^ α) := by
    rw [← hmax, ← mul_sub, abs_mul, abs_of_pos hΔα_pos,
      show 4 * Real.log 3 / (gffFragmentonDeltaPhi αc κ n / Δ ^ α) =
        Δ ^ α * (4 * Real.log 3 / gffFragmentonDeltaPhi αc κ n) by
        rw [div_div_eq_mul_div]; ring]
    exact mul_le_mul_of_nonneg_left
      (abs_chiralExactRateFn_sub_max_le (gffFragmentonDeltaPhi_pos hκ n) y) hΔα_pos.le
  rw [Real.norm_eq_abs]; exact (abs_sub_le _ _ _).trans (add_le_add hb1 hb2)

private lemma tendsto_base_rpow_atTop_nhds_zero {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) : Tendsto (fun n ↦ b ^ f n) atTop (𝓝 0) := by
  have hlog : 0 < -Real.log b := neg_pos.mpr (Real.log_neg hb0 hb1)
  have hatBot : Tendsto (fun n ↦ Real.log b * f n) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (hf.const_mul_atTop hlog)).congr fun n ↦ by dsimp; ring
  exact (Real.tendsto_exp_atBot.comp hatBot).congr fun n ↦ by
    rw [Function.comp_apply, Real.rpow_def_of_pos hb0, mul_comm]

/-- Critical chiral product fragmenton $\alpha$-local rate function limit ($\alpha = \alpha_c$):
$\lambda_{\mathcal{H}}^{(M_*)}(\alpha_c; \boldsymbol{x}) = \frac{2}{\kappa} \left(
\log\left(\frac{1 + e^{\kappa x_0 / 2}}{2}\right) +
\log\left(\frac{1 + e^{\kappa x_1 / 2}}{2}\right)\right)$ (`main.tex:1503`). -/
theorem chiralFragmenton_alphaLocalFreeEnergy_tendsto_critical {αc κ : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (x : R2) :
    Tendsto (fun n ↦ ((chiralFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy αc x)
      atTop (𝓝 ((2 / κ) * (Real.log ((1 + Real.exp (κ * x 0 / 2)) / 2) +
        Real.log ((1 + Real.exp (κ * x 1 / 2)) / 2)))) := by
  set H := chiralFragmentonHeavying hαc hκ
  set c : ℕ → ℝ := fun n ↦ gffFragmentonDeltaPhi αc κ n / H.dim n ^ αc
  set y : ℕ → R2 := fun n ↦ (H.dim n ^ αc)⁻¹ • x
  have herr := chiralFragmenton_exact_error_tendsto hαc hκ ⟨hαc.1.le, hαc.2⟩
  have hmain : Tendsto (fun n ↦ H.dim n ^ αc * chiralExactRateFn (gffFragmentonDeltaPhi αc κ n)
      (y n)) atTop (𝓝 ((2 / κ) * (Real.log ((1 + Real.exp (κ * x 0 / 2)) / 2) +
        Real.log ((1 + Real.exp (κ * x 1 / 2)) / 2)))) := by
    have hc_tend : Tendsto c atTop (𝓝 κ) := by
      have heq : c = fun n ↦ κ * ((H.dim n / gffFragmentonM αc κ n) ^ αc)⁻¹ := by
        ext n; dsimp [c]
        rw [chiralFragmenton_deltaPhi_div_dim_rpow_eq hαc hκ αc, sub_self, Real.rpow_zero, mul_one]
      rw [heq]; exact chiralFragmenton_dim_div_M_inv_rpow_tendsto hαc hκ αc
    have hy_tend (i : Fin 2) : Tendsto (fun n ↦ y n i) atTop (𝓝 0) := by
      simpa [y, PiLp.smul_apply, smul_eq_mul] using
        (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hαc.1).comp H.dim_tendsto)).mul_const
          (x i)
    have hz_cont : Continuous zOfX := (funext zOfX_apply).symm ▸ Real.continuous_exp.div
      (continuous_const.add Real.continuous_exp) fun t ↦ (add_pos one_pos (Real.exp_pos t)).ne'
    have h2neg : Tendsto (fun n ↦ (2 : ℝ) ^ (-(gffFragmentonDeltaPhi αc κ n / 2))) atTop (𝓝 0) :=
      (tendsto_base_rpow_atTop_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        ((gffFragmentonDeltaPhi_tendsto hαc hκ).atTop_div_const two_pos)).congr fun n ↦ by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    have hlog_coord (i : Fin 2) : Tendsto (fun n ↦
        Real.log ((1 + zOfX (y n i) ^ (gffFragmentonDeltaPhi αc κ n / 2) +
            Real.exp (gffFragmentonDeltaPhi αc κ n * y n i / 2)) /
          (2 + (2 : ℝ) ^ (-(gffFragmentonDeltaPhi αc κ n / 2))))) atTop
        (𝓝 (Real.log ((1 + Real.exp (κ * x i / 2)) / 2))) := by
      have hz_i : Tendsto (fun n ↦ zOfX (y n i)) atTop (𝓝 (1 / 2 : ℝ)) :=
        ((hz_cont.continuousAt.tendsto.comp (hy_tend i)).congr fun _ ↦ rfl).trans_eq
          (congrArg 𝓝 zOfX_zero)
      have hz_rpow : Tendsto (fun n ↦ zOfX (y n i) ^ (gffFragmentonDeltaPhi αc κ n / 2))
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun n ↦
          Real.rpow_nonneg (zOfX_pos _).le _) ?_
          (tendsto_base_rpow_atTop_nhds_zero (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
            ((gffFragmentonDeltaPhi_tendsto hαc hκ).atTop_div_const two_pos))
        filter_upwards [hz_i.eventually_le_const (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with n hn
        exact Real.rpow_le_rpow (zOfX_pos _).le hn
          (div_nonneg (gffFragmentonDeltaPhi_pos hκ n).le two_pos.le)
      have hexp_tend : Tendsto (fun n ↦ Real.exp (c n * x i / 2)) atTop
          (𝓝 (Real.exp (κ * x i / 2))) :=
        Real.continuous_exp.continuousAt.tendsto.comp ((hc_tend.mul_const (x i)).div_const 2)
      have harg : Tendsto (fun n ↦ (1 + zOfX (y n i) ^ (gffFragmentonDeltaPhi αc κ n / 2) +
          Real.exp (c n * x i / 2)) / (2 + (2 : ℝ) ^ (-(gffFragmentonDeltaPhi αc κ n / 2))))
          atTop (𝓝 ((1 + Real.exp (κ * x i / 2)) / 2)) := by
        have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add hz_rpow).add hexp_tend
        have hden := (tendsto_const_nhds (x := (2 : ℝ))).add h2neg
        rw [add_zero] at hnum hden; exact hnum.div hden two_ne_zero
      refine ((Real.continuousAt_log (by positivity)).tendsto.comp harg).congr fun n ↦ ?_
      have hdα_pos : 0 < H.dim n ^ αc := Real.rpow_pos_of_pos (H.dim_pos n) αc
      have hexp_eq : gffFragmentonDeltaPhi αc κ n * y n i / 2 = c n * x i / 2 := by
        have hsub : y n i = (H.dim n ^ αc)⁻¹ * x i := by simp [y]
        dsimp [c]; rw [hsub]; field_simp [hdα_pos.ne']
      dsimp [Function.comp_apply]; rw [hexp_eq]
    refine ((tendsto_const_nhds.div hc_tend hκ.ne').mul
      ((hlog_coord 0).add (hlog_coord 1))).congr fun n ↦ ?_
    have hΔφ_pos := gffFragmentonDeltaPhi_pos (αc := αc) hκ n
    have hdα_pos : 0 < H.dim n ^ αc := Real.rpow_pos_of_pos (H.dim_pos n) αc
    have hpref_eq : H.dim n ^ αc * (2 / gffFragmentonDeltaPhi αc κ n) = 2 / c n := by
      dsimp [c]; field_simp [hdα_pos.ne', hΔφ_pos.ne']
    dsimp only [Pi.div_apply]
    rw [chiralExactRateFn_def, ← mul_assoc, hpref_eq]
  have hdiff : Tendsto (fun n ↦ (H.corr n).alphaLocalFreeEnergy αc x -
      H.dim n ^ αc * chiralExactRateFn (gffFragmentonDeltaPhi αc κ n) (y n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) herr
    rw [Real.norm_eq_abs, CrossingCorrelator.alphaLocalFreeEnergy_eq_rescale, ← mul_sub, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (H.dim_pos n) αc)]
    exact mul_le_mul_of_nonneg_left (abs_chiralProductCrossingCorrelator_dynFreeEnergy_sub_exact_le
      (gffFragmentonL αc κ n) (one_le_gffFragmentonL hαc hκ n)
      (gffFragmentonDeltaPhi_pos hκ n) (y n)) (Real.rpow_nonneg (H.dim_pos n).le αc)
  simpa using hmain.add hdiff

/-- Supercritical chiral product fragmenton $\alpha$-local rate function limit for
$\alpha \in (\alpha_c, 1)$: $\lambda_{\mathcal{H}}^{(M_*)}(\alpha; \boldsymbol{x}) =
\frac{x_0 + x_1}{2}$ (`main.tex:1502`). -/
theorem chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_gt_lt_one {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Ioo αc 1) (x : R2) :
    Tendsto (fun n ↦ ((chiralFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x)
      atTop (𝓝 ((x 0 + x 1) / 2)) := by
  simpa only [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map, ContinuousMap.coe_mk]
    using (chiralFragmenton_alphaLocalFreeEnergyReg_tendsto_of_gt hαc hκ hα).eval_const x

private lemma nuChiralFixedL_tail_le (L : ℕ) (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    (nuChiralFixedL L : Measure R2).real {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))} ≤
      4 * (L + 1 : ℝ) ^ 4 * Real.exp (-((L : ℝ) * (min 1 δ) ^ 2 / 32)) := by
  set p0 : R2 := vec2 (1 / √2) (1 / √2)
  have hstep {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'lt : δ' < δ) :
      (nuChiralFixedL L : Measure R2).real {η : R2 | δ ≤ dist η p0} ≤
        4 * (L + 1 : ℝ) ^ 4 * Real.exp (-((L : ℝ) * (min 1 δ') ^ 2 / 32)) := by
    set U : Set R2 := {η : R2 | δ' < dist η p0}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hsub : {η : R2 | δ ≤ dist η p0} ⊆ U := fun _ hη ↦ lt_of_lt_of_le hδ'lt hη
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (chiralFixedL_rescaledMeasure_tendsto L hL) hU_open
    let b : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (4 * (L + 1 : ℝ) ^ 4 * Real.exp
      (-((L : ℝ) * (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) * (min 1 δ') ^ 2 / 32)))
    let B : ℝ≥0∞ := ENNReal.ofReal (4 * (L + 1 : ℝ) ^ 4 *
      Real.exp (-((L : ℝ) * (min 1 δ') ^ 2 / 32)))
    have hratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))
        atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      have hsub1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv
      rw [sub_zero] at hsub1
      refine hsub1.congr fun m ↦ ?_
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; field_simp [hm2]; push_cast; ring
    have hb_tend : Tendsto b atTop (𝓝 B) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp ?_))
      simpa [mul_one] using
        ((hratio.const_mul (L : ℝ)).mul_const ((min 1 δ') ^ 2) |>.div_const 32 |>.neg)
    have hle_b : ∀ m : ℕ,
        (((chiralFixedLHeavying L hL).corr m).rescaledMeasure : Measure R2) U ≤ b m := fun m ↦ by
      have htail := chiralCrossingCorrelator_rescaledMeasure_tail_le L hL
        (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hδ'0
      have hm1 : ((((chiralFixedLHeavying L hL).corr m).rescaledMeasure : Measure R2) U) ≤
          (((chiralFixedLHeavying L hL).corr m).rescaledMeasure : Measure R2)
            {η : R2 | δ' ≤ dist η p0} :=
        measure_mono fun _ hη ↦ le_of_lt (show δ' < _ from hη)
      refine hm1.trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal htail
    have hmeas_le : (nuChiralFixedL L : Measure R2) {η : R2 | δ ≤ dist η p0} ≤ B :=
      (measure_mono hsub).trans (hliminf.trans ((liminf_le_liminf
        (Eventually.of_forall hle_b)).trans_eq hb_tend.liminf_eq))
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let δ' : ℕ → ℝ := fun m ↦ δ * ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)
  have hδ'_tend : Tendsto δ' atTop (𝓝 δ) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hr : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsub1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv
      rw [sub_zero] at hsub1
      refine hsub1.congr fun m ↦ ?_
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm2]; push_cast; ring
    simpa [δ', mul_div_assoc] using hr.const_mul δ
  have hbound_tend : Tendsto (fun m ↦ 4 * (L + 1 : ℝ) ^ 4 *
      Real.exp (-((L : ℝ) * (min 1 (δ' m)) ^ 2 / 32))) atTop
      (𝓝 (4 * (L + 1 : ℝ) ^ 4 * Real.exp (-((L : ℝ) * (min 1 δ) ^ 2 / 32)))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (((((tendsto_const_nhds.min hδ'_tend).pow 2).const_mul (L : ℝ)).div_const 32).neg))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hbound_tend
    (Eventually.of_forall fun m ↦ hstep (by dsimp [δ']; positivity) ?_)
  dsimp [δ']; rw [mul_div_assoc]
  exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).mpr
    (by exact_mod_cast Nat.lt_succ_self (m + 1)))

/-- Weak convergence of the fixed-$L$ chiral product measures $\nu_{\mathcal{H}}^{(L_n)}$ to
`nuZero`. -/
theorem chiralFragmenton_nuChiralFixedL_tendsto {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) :
    Tendsto (fun n ↦ nuChiralFixedL (gffFragmentonL αc κ n)) atTop (𝓝 nuZero) := by
  refine tendsto_nuZero_of_tail_tendsto fun {δ} hδ ↦ ?_
  set c : ℝ := (min 1 δ) ^ 2 / 32
  have hc : 0 < c := by positivity
  have hpoly : Tendsto (fun n ↦ 64 * (gffFragmentonL αc κ n : ℝ) ^ 4 *
      Real.exp (-c * (gffFragmentonL αc κ n : ℝ))) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      ((gffFragmentonL_tendsto hαc hκ).const_mul_atTop hc)).const_mul (64 / c ^ 4)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_; dsimp [Function.comp_apply]; field_simp [hc.ne']
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hpoly
  have hL := one_le_gffFragmentonL hαc hκ n
  have hL1 : (1 : ℝ) ≤ (gffFragmentonL αc κ n : ℝ) := by exact_mod_cast hL
  refine (nuChiralFixedL_tail_le (gffFragmentonL αc κ n) hL hδ).trans ?_
  have hpow4 : 4 * ((gffFragmentonL αc κ n : ℝ) + 1) ^ 4 ≤
      64 * (gffFragmentonL αc κ n : ℝ) ^ 4 := by
    have h2 : (gffFragmentonL αc κ n : ℝ) + 1 ≤ 2 * (gffFragmentonL αc κ n : ℝ) := by linarith
    have := pow_le_pow_left₀ (by positivity) h2 4
    linarith [show (2 * (gffFragmentonL αc κ n : ℝ)) ^ 4 =
      16 * (gffFragmentonL αc κ n : ℝ) ^ 4 by ring]
  rw [show Real.exp (-((gffFragmentonL αc κ n : ℝ) * (min 1 δ) ^ 2 / 32)) =
    Real.exp (-c * (gffFragmentonL αc κ n : ℝ)) by dsimp [c]; ring_nf]
  exact mul_le_mul_of_nonneg_right hpow4 (Real.exp_pos _).le

private lemma inner_binomial_sum_bounds' {v : ℝ} (hv : 0 < v) (Δφ : ℝ) {k L : ℕ}
    (hk : k ≤ L) :
    1 ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 * v ^ (Δφ * j) ∧
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 * v ^ (Δφ * j) ≤
      (1 + v ^ (Δφ / 2)) ^ (2 * L) := by
  refine ⟨le_trans (by simp) (Finset.single_le_sum (f := fun j : ℕ ↦ (k.choose j : ℝ) ^ 2 *
    v ^ (Δφ * j)) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos k))), ?_⟩
  set a : ℝ := v ^ (Δφ / 2)
  have hterm (j : ℕ) : (k.choose j : ℝ) ^ 2 * v ^ (Δφ * j) = ((k.choose j : ℝ) * a ^ j) ^ 2 := by
    have ha2 : (a ^ j) ^ 2 = v ^ (Δφ * j) := by
      dsimp [a]
      rw [← pow_mul, ← Real.rpow_natCast (v ^ (Δφ / 2)) (j * 2), ← Real.rpow_mul hv.le]
      congr 1; push_cast; ring
    rw [mul_pow, ha2]
  have hsum_eq : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a ^ j = (1 + a) ^ k := by
    simpa [add_comm, one_pow, mul_one, mul_comm] using (add_pow a 1 k).symm
  simp_rw [hterm]
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ by positivity).trans ?_
  rw [hsum_eq, ← pow_mul, mul_comm k 2]
  exact pow_le_pow_right₀ (by linarith [Real.rpow_nonneg hv.le (Δφ / 2)]) (by omega)

private lemma gffFragmentonL_mul_base_rpow_tendsto {αc κ b : ℝ} (hαc : αc ∈ Set.Ioo 0 1)
    (hκ : 0 < κ) (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (fun n ↦ (gffFragmentonL αc κ n : ℝ) *
      b ^ (gffFragmentonDeltaPhi αc κ n / 2)) atTop (𝓝 0) := by
  set k : ℕ := Nat.ceil ((1 - αc) / αc)
  have hk_mul : 1 - αc ≤ αc * (k : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hαc.1).mp (Nat.le_ceil ((1 - αc) / αc))
  set c : ℝ := κ * (-Real.log b) / 2
  have hc : 0 < c := mul_pos (mul_pos hκ (neg_pos.mpr (Real.log_neg hb0 hb1))) (by norm_num)
  have hM_αc : Tendsto (fun n ↦ gffFragmentonM αc κ n ^ αc) atTop atTop :=
    (tendsto_rpow_atTop hαc.1).comp (gffFragmentonM_tendsto αc κ)
  have hpoly : Tendsto (fun n ↦ κ⁻¹ * ((gffFragmentonM αc κ n ^ αc) ^ k *
      Real.exp (-c * gffFragmentonM αc κ n ^ αc))) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (hM_αc.const_mul_atTop hc)).const_mul (κ⁻¹ / c ^ k)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    dsimp [Function.comp_apply]
    have hexp : -(c * gffFragmentonM αc κ n ^ αc) = -c * gffFragmentonM αc κ n ^ αc := by ring
    rw [mul_pow, hexp]; field_simp [hc.ne']
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hpoly
  have hM_ge1 : 1 ≤ gffFragmentonM αc κ n := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [gffFragmentonM_def]
    exact one_le_mul_of_one_le_of_one_le (one_le_gffFragmentonThreshold αc κ) hn1
  have hM_pow : gffFragmentonM αc κ n ^ (1 - αc) ≤ (gffFragmentonM αc κ n ^ αc) ^ k := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (gffFragmentonM_pos αc κ n).le]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 hk_mul
  have hL_le : (gffFragmentonL αc κ n : ℝ) ≤ κ⁻¹ * (gffFragmentonM αc κ n ^ αc) ^ k :=
    (gffFragmentonL_le_ratio hκ n).trans
      ((div_eq_inv_mul _ _).trans_le (mul_le_mul_of_nonneg_left hM_pow (inv_nonneg.mpr hκ.le)))
  have hexp_eq : b ^ (gffFragmentonDeltaPhi αc κ n / 2) =
      Real.exp (-c * gffFragmentonM αc κ n ^ αc) := by
    rw [Real.rpow_def_of_pos hb0, gffFragmentonDeltaPhi_def]
    congr 1; dsimp [c]; ring
  rw [hexp_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL_le (Real.exp_pos _).le

private lemma tendsto_one_add_rpow_two_mul_L_one' {αc κ : ℝ} (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ)
    {v : ℕ → ℝ} (hv : ∀ᶠ n in atTop, v n ∈ Set.Icc (0 : ℝ) (3 / 4)) :
    Tendsto (fun n ↦ (1 + v n ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^
      (2 * gffFragmentonL αc κ n)) atTop (𝓝 1) := by
  have hmul : Tendsto (fun n ↦ (gffFragmentonL αc κ n : ℝ) *
      v n ^ (gffFragmentonDeltaPhi αc κ n / 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (gffFragmentonL_mul_base_rpow_tendsto hαc hκ
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1))
    · filter_upwards [hv] with n hvn
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hvn.1 _)
    · filter_upwards [hv] with n hvn
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hvn.1 hvn.2
        (div_nonneg (gffFragmentonDeltaPhi_pos hκ n).le two_pos.le)) (Nat.cast_nonneg _)
  have hexp : Tendsto (fun n ↦ Real.exp (2 * ((gffFragmentonL αc κ n : ℝ) *
      v n ^ (gffFragmentonDeltaPhi αc κ n / 2)))) atTop (𝓝 1) := by
    have h0 := Real.continuous_exp.continuousAt.tendsto.comp (hmul.const_mul 2)
    rwa [mul_zero, Real.exp_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [hv] with n hvn
    exact one_le_pow₀ (by linarith [Real.rpow_nonneg hvn.1 (gffFragmentonDeltaPhi αc κ n / 2)])
  · filter_upwards [hv] with n hvn
    have h1 := Real.add_one_le_exp (v n ^ (gffFragmentonDeltaPhi αc κ n / 2))
    rw [add_comm] at h1
    calc (1 + v n ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^ (2 * gffFragmentonL αc κ n)
        ≤ (Real.exp (v n ^ (gffFragmentonDeltaPhi αc κ n / 2))) ^ (2 * gffFragmentonL αc κ n) :=
          pow_le_pow_left₀ (by linarith [Real.rpow_nonneg hvn.1 (gffFragmentonDeltaPhi αc κ n / 2)])
            h1 _
      _ = Real.exp (2 * ((gffFragmentonL αc κ n : ℝ) *
            v n ^ (gffFragmentonDeltaPhi αc κ n / 2))) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma integral_nuChiralFixedL_exp_clamped (L : ℕ) (hL : 1 ≤ L) (s₀ s₁ : ℝ) :
    (∫ η : R2, Real.exp (max 0 (min (Real.sqrt 2) (η 0)) * s₀ / Real.sqrt 2 +
        max 0 (min (Real.sqrt 2) (η 1)) * s₁ / Real.sqrt 2)
      ∂(nuChiralFixedL L : Measure R2)) =
      ((Nat.centralBinom L : ℝ)⁻¹ * ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 *
          Real.exp ((k : ℝ) / L * s₀)) *
        ((Nat.centralBinom L : ℝ)⁻¹ * ∑ j ∈ Finset.range (L + 1), (L.choose j : ℝ) ^ 2 *
          Real.exp ((j : ℝ) / L * s₁)) := by
  have hcont : Continuous (fun η : R2 ↦
      Real.exp (max 0 (min (Real.sqrt 2) (η 0)) * s₀ / Real.sqrt 2 +
        max 0 (min (Real.sqrt 2) (η 1)) * s₁ / Real.sqrt 2)) := by fun_prop
  rw [integral_nuChiralFixedL L hcont]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hcoord (m : ℕ) (hm : m ≤ L) (s : ℝ) :
      max 0 (min √2 (√2 * (m : ℝ) / L)) * s / √2 = (m : ℝ) / L * s := by
    have hle : √2 * (m : ℝ) / L ≤ √2 := (div_le_iff₀ hLpos).mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Real.sqrt_nonneg 2))
    rw [min_eq_right hle, max_eq_right (by positivity)]
    field_simp [h2ne]
  have hsum : (∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
      ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
        Real.exp (max 0 (min √2 (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L) 0)) * s₀ / √2 +
          max 0 (min √2 (vec2 (√2 * (k : ℝ) / L) (√2 * (j : ℝ) / L) 1)) * s₁ / √2)) =
      (∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 * Real.exp ((k : ℝ) / L * s₀)) *
        (∑ j ∈ Finset.range (L + 1), (L.choose j : ℝ) ^ 2 * Real.exp ((j : ℝ) / L * s₁)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hjL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [vec2_zero, vec2_one, hcoord k hkL s₀, hcoord j hjL s₁, Real.exp_add]
    ring
  rw [hsum, ← inv_pow, sq]; ring

private lemma chiralFactor_eval_sandwich (L : ℕ) (Δφ t s : ℝ)
    (ht_pow : ∀ k : ℕ, (zOfX t / (1 - zOfX t)) ^ (Δφ * k) = Real.exp ((k : ℝ) / L * s))
    (E : ℝ) (hE : E = (Nat.centralBinom L : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 * Real.exp ((k : ℝ) / L * s)) :
    ((1 + (1 / 2 : ℝ) ^ (Δφ / 2)) ^ (2 * L))⁻¹ * E ≤
        chiralFactor L Δφ (zOfX t) / chiralFactor L Δφ (1 / 2) ∧
      chiralFactor L Δφ (zOfX t) / chiralFactor L Δφ (1 / 2) ≤
        (1 + (1 - zOfX t) ^ (Δφ / 2)) ^ (2 * L) * E := by
  have hcb_pos : (0 : ℝ) < Nat.centralBinom L := Nat.cast_pos.mpr (Nat.centralBinom_pos L)
  have hsum_cb : ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 = (Nat.centralBinom L : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose_sq L).trans (Nat.centralBinom_eq_two_mul_choose L).symm
  have hv_pos : 0 < 1 - zOfX t := sub_pos.mpr (zOfX_lt_one t)
  have hnum_ge : (Nat.centralBinom L : ℝ) * E ≤ chiralFactor L Δφ (zOfX t) := by
    rw [hE, mul_inv_cancel_left₀ hcb_pos.ne', chiralFactor_apply]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [ht_pow k]
    exact le_mul_of_one_le_right (by positivity)
      (inner_binomial_sum_bounds' hv_pos Δφ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
  have hnum_le : chiralFactor L Δφ (zOfX t) ≤
      (1 + (1 - zOfX t) ^ (Δφ / 2)) ^ (2 * L) * ((Nat.centralBinom L : ℝ) * E) := by
    rw [hE, mul_inv_cancel_left₀ hcb_pos.ne', chiralFactor_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [ht_pow k, mul_comm ((1 + _) ^ _)]
    exact mul_le_mul_of_nonneg_left (inner_binomial_sum_bounds' hv_pos Δφ
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2 (by positivity)
  have hhalf_ratio : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hden_ge : (Nat.centralBinom L : ℝ) ≤ chiralFactor L Δφ (1 / 2) := by
    rw [chiralFactor_apply, ← hsum_cb]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hhalf_ratio, Real.one_rpow, mul_one, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    exact le_mul_of_one_le_right (by positivity)
      (inner_binomial_sum_bounds' (by norm_num) Δφ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
  have hden_le : chiralFactor L Δφ (1 / 2) ≤
      (Nat.centralBinom L : ℝ) * (1 + (1 / 2 : ℝ) ^ (Δφ / 2)) ^ (2 * L) := by
    rw [chiralFactor_apply, ← hsum_cb, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hhalf_ratio, Real.one_rpow, mul_one, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (inner_binomial_sum_bounds' (by norm_num) Δφ
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2 (by positivity)
  have hE_nn : 0 ≤ E := hE ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hcf_pos : 0 < chiralFactor L Δφ (zOfX t) := chiralFactor_pos L Δφ (zOfX_mem_Ioo t)
  have hhalf_pos : 0 < chiralFactor L Δφ (1 / 2) :=
    chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩
  have hpow_nn : 0 ≤ (1 + (1 - zOfX t) ^ (Δφ / 2)) ^ (2 * L) :=
    pow_nonneg (by linarith [Real.rpow_nonneg hv_pos.le (Δφ / 2)]) _
  refine ⟨?_, ?_⟩
  · rw [inv_mul_eq_div]
    calc E / (1 + (1 / 2 : ℝ) ^ (Δφ / 2)) ^ (2 * L)
        = ((Nat.centralBinom L : ℝ) * E) /
            ((Nat.centralBinom L : ℝ) * (1 + (1 / 2 : ℝ) ^ (Δφ / 2)) ^ (2 * L)) := by
          field_simp [hcb_pos.ne']
      _ ≤ chiralFactor L Δφ (zOfX t) / chiralFactor L Δφ (1 / 2) :=
          div_le_div₀ hcf_pos.le hnum_ge hhalf_pos hden_le
  · calc chiralFactor L Δφ (zOfX t) / chiralFactor L Δφ (1 / 2)
        ≤ ((1 + (1 - zOfX t) ^ (Δφ / 2)) ^ (2 * L) * ((Nat.centralBinom L : ℝ) * E)) /
            (Nat.centralBinom L : ℝ) :=
          div_le_div₀ (mul_nonneg hpow_nn (mul_nonneg hcb_pos.le hE_nn)) hnum_le hcb_pos hden_ge
      _ = (1 + (1 - zOfX t) ^ (Δφ / 2)) ^ (2 * L) * E := by field_simp [hcb_pos.ne']

/-- Boundary $\alpha = 1$ chiral product fragmenton rate function limit:
$\lambda_{\mathcal{H}}^{(M_*)}(1; \boldsymbol{x}) = \frac{x_0 + x_1}{2}$ (`main.tex:1502`). -/
theorem chiralFragmenton_alphaLocalFreeEnergy_tendsto_one {αc κ : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (x : R2) :
    Tendsto (fun n ↦ ((chiralFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy 1 x)
      atTop (𝓝 ((x 0 + x 1) / 2)) := by
  set H := chiralFragmentonHeavying hαc hκ
  let g : R2 → ℝ := fun η ↦ Real.exp
    (max 0 (min (Real.sqrt 2) (η 0)) * x 0 / Real.sqrt 2 +
      max 0 (min (Real.sqrt 2) (η 1)) * x 1 / Real.sqrt 2)
  have hg_bd (η : R2) : g η ≤ Real.exp (|x 0| + |x 1|) := by
    have hcoord (i : Fin 2) : max 0 (min (Real.sqrt 2) (η i)) * x i / Real.sqrt 2 ≤ |x i| := by
      have h0 : 0 ≤ max 0 (min (Real.sqrt 2) (η i)) := le_max_left _ _
      have h2 : max 0 (min (Real.sqrt 2) (η i)) ≤ Real.sqrt 2 :=
        max_le (Real.sqrt_nonneg 2) (min_le_left _ _)
      have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      calc max 0 (min (Real.sqrt 2) (η i)) * x i / Real.sqrt 2
          ≤ max 0 (min (Real.sqrt 2) (η i)) * |x i| / Real.sqrt 2 := by
            gcongr; exact le_abs_self (x i)
        _ ≤ Real.sqrt 2 * |x i| / Real.sqrt 2 := by gcongr
        _ = |x i| := mul_div_cancel_left₀ _ h2pos.ne'
    exact Real.exp_le_exp.mpr (add_le_add (hcoord 0) (hcoord 1))
  let f : R2 →ᵇ ℝ :=
    { toFun := g, continuous_toFun := by dsimp [g]; fun_prop
      map_bounded' := ⟨2 * Real.exp (|x 0| + |x 1|), fun η₁ η₂ ↦ by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [Real.exp_pos (max 0 (min (Real.sqrt 2) (η₁ 0)) * x 0 /
          Real.sqrt 2 + max 0 (min (Real.sqrt 2) (η₁ 1)) * x 1 / Real.sqrt 2),
          Real.exp_pos (max 0 (min (Real.sqrt 2) (η₂ 0)) * x 0 / Real.sqrt 2 +
            max 0 (min (Real.sqrt 2) (η₂ 1)) * x 1 / Real.sqrt 2), hg_bd η₁, hg_bd η₂]⟩ }
  let E : ℕ → ℝ := fun n ↦
    ∫ η : R2, f η ∂(nuChiralFixedL (gffFragmentonL αc κ n) : Measure R2)
  have hE_tend : Tendsto E atTop (𝓝 (Real.exp ((x 0 + x 1) / 2))) := by
    have hf_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (chiralFragmenton_nuChiralFixedL_tendsto hαc hκ)) f
    have hdirac : (nuZero : Measure R2) =
        Measure.dirac (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) := by
      ext t ht; rw [nuZero_def, diracProba_toMeasure_apply' _ ht, Measure.dirac_apply' _ ht]
    have hnu0_val : (∫ η : R2, f η ∂(nuZero : Measure R2)) =
        Real.exp ((x 0 + x 1) / 2) := by
      rw [hdirac, integral_dirac' _ _ f.continuous.stronglyMeasurable]; dsimp [f, g]
      have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have h1le : 1 / Real.sqrt 2 ≤ Real.sqrt 2 := by
        rw [div_le_iff₀ h2pos, Real.mul_self_sqrt two_pos.le]; norm_num
      rw [vec2_zero, vec2_one, min_eq_right h1le, max_eq_right (by positivity)]
      congr 1; field_simp [h2pos.ne']; rw [Real.sq_sqrt two_pos.le]; ring
    simpa [E, hnu0_val] using hf_int
  let y : ℕ → R2 := fun n ↦ (H.dim n)⁻¹ • x
  have hy_tend (i : Fin 2) : Tendsto (fun n ↦ y n i) atTop (𝓝 0) := by
    simpa [y, PiLp.smul_apply, smul_eq_mul] using
      (tendsto_inv_atTop_zero.comp H.dim_tendsto).mul_const (x i)
  have hz_cont : Continuous zOfX := (funext zOfX_apply).symm ▸ Real.continuous_exp.div
    (continuous_const.add Real.continuous_exp) fun t ↦ (add_pos one_pos (Real.exp_pos t)).ne'
  have hv_mem (i : Fin 2) : ∀ᶠ n in atTop, 1 - zOfX (y n i) ∈ Set.Icc (0 : ℝ) (3 / 4) := by
    have hz_i : Tendsto (fun n ↦ zOfX (y n i)) atTop (𝓝 (1 / 2 : ℝ)) :=
      ((hz_cont.continuousAt.tendsto.comp (hy_tend i)).congr fun _ ↦ rfl).trans_eq
        (congrArg 𝓝 zOfX_zero)
    have ht : Tendsto (fun n ↦ 1 - zOfX (y n i)) atTop (𝓝 (1 / 2 : ℝ)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hz_i).trans_eq (by norm_num)
    exact ht.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  have hden_pow := tendsto_one_add_rpow_two_mul_L_one' hαc hκ
    (v := fun _ ↦ (1 / 2 : ℝ)) (Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩)
  have hnum0_pow := tendsto_one_add_rpow_two_mul_L_one' hαc hκ (hv_mem 0)
  have hnum1_pow := tendsto_one_add_rpow_two_mul_L_one' hαc hκ (hv_mem 1)
  have hlo_tend : Tendsto (fun n ↦
      (((1 + (1 / 2 : ℝ) ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^
          (2 * gffFragmentonL αc κ n))⁻¹ *
        ((1 + (1 / 2 : ℝ) ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^
          (2 * gffFragmentonL αc κ n))⁻¹) * E n)
      atTop (𝓝 (Real.exp ((x 0 + x 1) / 2))) := by
    simpa using ((hden_pow.inv₀ one_ne_zero).mul (hden_pow.inv₀ one_ne_zero)).mul hE_tend
  have hhi_tend : Tendsto (fun n ↦
      ((1 + (1 - zOfX (y n 0)) ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^
          (2 * gffFragmentonL αc κ n) *
        (1 + (1 - zOfX (y n 1)) ^ (gffFragmentonDeltaPhi αc κ n / 2)) ^
          (2 * gffFragmentonL αc κ n)) * E n)
      atTop (𝓝 (Real.exp ((x 0 + x 1) / 2))) := by
    simpa using (hnum0_pow.mul hnum1_pow).mul hE_tend
  have hz_pow (n : ℕ) (i : Fin 2) (k : ℕ) :
      (zOfX (y n i) / (1 - zOfX (y n i))) ^ (gffFragmentonDeltaPhi αc κ n * k) =
        Real.exp ((k : ℝ) / gffFragmentonL αc κ n * x i) := by
    have hz_eq : zOfX (y n i) / (1 - zOfX (y n i)) = Real.exp (y n i) := by
      rw [one_sub_zOfX, zOfX_apply]; field_simp [(by positivity : 1 + Real.exp (y n i) ≠ 0)]
    rw [hz_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    have hL0 : (gffFragmentonL αc κ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.succ_le_iff.mp (one_le_gffFragmentonL hαc hκ n)).ne'
    have hΔφ0 : gffFragmentonDeltaPhi αc κ n ≠ 0 := (gffFragmentonDeltaPhi_pos hκ n).ne'
    have hyi : y n i = (H.dim n)⁻¹ * x i := by simp [y]
    rw [hyi, show H.dim n = (gffFragmentonL αc κ n : ℝ) * gffFragmentonDeltaPhi αc κ n from rfl]
    field_simp [hL0, hΔφ0]
  have hev_eq (n : ℕ) : (H.corr n).evalX (y n) =
      (chiralFactor (gffFragmentonL αc κ n) (gffFragmentonDeltaPhi αc κ n) (zOfX (y n 0)) /
          chiralFactor (gffFragmentonL αc κ n) (gffFragmentonDeltaPhi αc κ n) (1 / 2)) *
        (chiralFactor (gffFragmentonL αc κ n) (gffFragmentonDeltaPhi αc κ n) (zOfX (y n 1)) /
          chiralFactor (gffFragmentonL αc κ n) (gffFragmentonDeltaPhi αc κ n) (1 / 2)) := by
    change (chiralProductCrossingCorrelator (gffFragmentonL αc κ n)
        (one_le_gffFragmentonL hαc hκ n) (Δφ := gffFragmentonDeltaPhi αc κ n)
        (gffFragmentonDeltaPhi_pos hκ n)).evalX (y n) = _
    rw [chiralProductCrossingCorrelator_evalX, chiralProductCorrelator_apply,
      chiralProductCorrelator_apply]; ring
  have heval_tend : Tendsto (fun n ↦ (H.corr n).evalX (y n)) atTop
      (𝓝 (Real.exp ((x 0 + x 1) / 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tend hhi_tend (fun n ↦ ?_) (fun n ↦ ?_)
    · set L := gffFragmentonL αc κ n
      set Δφ := gffFragmentonDeltaPhi αc κ n
      set E0 := (Nat.centralBinom L : ℝ)⁻¹ * ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 *
        Real.exp ((k : ℝ) / L * x 0)
      set E1 := (Nat.centralBinom L : ℝ)⁻¹ * ∑ j ∈ Finset.range (L + 1), (L.choose j : ℝ) ^ 2 *
        Real.exp ((j : ℝ) / L * x 1)
      have hE_eq : E n = E0 * E1 :=
        integral_nuChiralFixedL_exp_clamped L (one_le_gffFragmentonL hαc hκ n) (x 0) (x 1)
      have h0 := (chiralFactor_eval_sandwich L Δφ (y n 0) (x 0) (hz_pow n 0) E0 rfl).1
      have h1 := (chiralFactor_eval_sandwich L Δφ (y n 1) (x 1) (hz_pow n 1) E1 rfl).1
      have hE0_nn : 0 ≤ E0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hE1_nn : 0 ≤ E1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      rw [hev_eq n, hE_eq]
      exact (mul_le_mul h0 h1 (by positivity) (div_nonneg
        (chiralFactor_pos L Δφ (zOfX_mem_Ioo _)).le
        (chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩).le)).trans_eq' (by ring)
    · set L := gffFragmentonL αc κ n
      set Δφ := gffFragmentonDeltaPhi αc κ n
      set E0 := (Nat.centralBinom L : ℝ)⁻¹ * ∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 *
        Real.exp ((k : ℝ) / L * x 0)
      set E1 := (Nat.centralBinom L : ℝ)⁻¹ * ∑ j ∈ Finset.range (L + 1), (L.choose j : ℝ) ^ 2 *
        Real.exp ((j : ℝ) / L * x 1)
      have hE_eq : E n = E0 * E1 :=
        integral_nuChiralFixedL_exp_clamped L (one_le_gffFragmentonL hαc hκ n) (x 0) (x 1)
      have h0 := (chiralFactor_eval_sandwich L Δφ (y n 0) (x 0) (hz_pow n 0) E0 rfl).2
      have h1 := (chiralFactor_eval_sandwich L Δφ (y n 1) (x 1) (hz_pow n 1) E1 rfl).2
      have hE0_nn : 0 ≤ E0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hpow0_nn : 0 ≤ (1 + (1 - zOfX (y n 0)) ^ (Δφ / 2)) ^ (2 * L) := by
        have hz0 : 0 ≤ (1 - zOfX (y n 0)) ^ (Δφ / 2) :=
          Real.rpow_nonneg (sub_pos.mpr (zOfX_lt_one (y n 0))).le _
        exact pow_nonneg (by linarith) _
      rw [hev_eq n, hE_eq]
      exact (mul_le_mul h0 h1 (div_nonneg (chiralFactor_pos L Δφ (zOfX_mem_Ioo _)).le
        (chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩).le)
        (mul_nonneg hpow0_nn hE0_nn)).trans_eq (by ring)
  have hlog_tend : Tendsto (fun n ↦ Real.log ((H.corr n).evalX (y n))) atTop
      (𝓝 ((x 0 + x 1) / 2)) := by
    have h0 := (Real.continuousAt_log (Real.exp_pos ((x 0 + x 1) / 2)).ne').tendsto.comp
      heval_tend
    rwa [Real.log_exp] at h0
  refine hlog_tend.congr fun n ↦ ?_
  rw [CrossingCorrelator.alphaLocalFreeEnergy_def, sub_self, Real.rpow_zero, inv_one, one_mul,
    Real.rpow_one]

/-- Supercritical chiral product fragmenton $\alpha$-local rate function limit for all
$\alpha \in (\alpha_c, 1]$: $\lambda_{\mathcal{H}}^{(M_*)}(\alpha; \boldsymbol{x}) =
\frac{x_0 + x_1}{2}$ (`main.tex:1502`). -/
theorem chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_gt {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Ioc αc 1) (x : R2) :
    Tendsto (fun n ↦ ((chiralFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x)
      atTop (𝓝 ((x 0 + x 1) / 2)) := by
  rcases lt_or_eq_of_le hα.2 with hlt | rfl
  · exact chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_gt_lt_one hαc hκ ⟨hα.1, hlt⟩ x
  · exact chiralFragmenton_alphaLocalFreeEnergy_tendsto_one hαc hκ x

/-- Three-regime $\alpha$-local rate function limit for the chiral product fragmenton sequence
across all $\alpha \in [0, 1]$ and $\boldsymbol{x} \in \mathbb{R}^2$
(`main.tex:1500-1506, 1691-1695`). -/
theorem chiralFragmenton_alphaLocalFreeEnergy_tendsto {αc κ α : ℝ}
    (hαc : αc ∈ Set.Ioo 0 1) (hκ : 0 < κ) (hα : α ∈ Set.Icc 0 1) (x : R2) :
    Tendsto (fun n ↦ ((chiralFragmentonHeavying hαc hκ).corr n).alphaLocalFreeEnergy α x)
      atTop (𝓝 (if α < αc then max 0 (x 0) + max 0 (x 1)
        else if α = αc then (2 / κ) * (Real.log ((1 + Real.exp (κ * x 0 / 2)) / 2) +
          Real.log ((1 + Real.exp (κ * x 1 / 2)) / 2))
        else (x 0 + x 1) / 2)) := by
  rcases lt_trichotomy α αc with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    exact chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_lt hαc hκ ⟨hα.1, hlt⟩ x
  · simp only [lt_irrefl, ↓reduceIte]
    exact chiralFragmenton_alphaLocalFreeEnergy_tendsto_critical hαc hκ x
  · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
    exact chiralFragmenton_alphaLocalFreeEnergy_tendsto_of_gt hαc hκ ⟨hgt, hα.2⟩ x

end Papers.arxiv_2603_28853
