module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_15042.MediumPrimeFactor

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2604_15042.MediumPrimeSeries

/-!
# Medium-Prime Singleton Sum Bound at Shift $k = 1$

This module establishes the uniform singleton medium-prime sum bound for `sieveMainTerm` at shift
$k_\ast = 1$, providing the medium-prime first-moment control needed for `cor:826divisor` and the
Tao--Teräväinen $O(k)$ bound, matching `arXiv:2604.15042v3`.

## Main declarations

- `Papers.arxiv_2604_15042.eventually_sum_sieveMainTerm_medium_one_le`: uniform singleton
  medium-prime sum bound $\sum_{w(x) < p \le R_1(x, A)} |M_1(p)| \le C_{\mathrm{one}}\,\Pi(x, A)$
  at shift $k_\ast = 1$ with $C_{\mathrm{one}}$ independent of $A \ge 0$.

## Source correspondence

- `main__1_.tex` (v3), Sections 1, 5, and 6 ($k = 1$ shift
  extension for `cor:826divisor` and first-moment medium-prime control):
  `Papers.arxiv_2604_15042.eventually_sum_sieveMainTerm_medium_one_le`.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

private lemma eventually_box_error_small {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 (KParam x), ∀ t t' : ℝ,
        |t| ≤ (Real.log x) ^ (1 / 5 : ℝ) → |t'| ≤ (Real.log x) ^ (1 / 5 : ℝ) →
          ‖coordKernel x A k t t'‖ ≤
            2 * ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
              ‖gevreySieveKernel t t'‖ := by
  obtain ⟨C_R, _, hbox⟩ := eventually_norm_coordKernel_box_approx hA
  have ht : Tendsto (fun x : ℝ ↦ C_R * (Real.log x) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        Real.tendsto_log_atTop).const_mul C_R
  filter_upwards [hbox, ht.eventually (Iio_mem_nhds zero_lt_one),
    eventually_log_x_setup hA] with x hx hCR ⟨_, _, _, _, _, hlog⟩
  have hW : (0 : ℝ) < modulusW x := by exact_mod_cast modulusW_pos x
  have hφ : (0 : ℝ) < Nat.totient (modulusW x) := by
    exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x)
  intro k hk t t' ht1 ht2
  have hlk : 0 < Real.log (RParam x A k) := hlog k hk
  have hM0 : 0 ≤ (modulusW x : ℝ) /
      ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) := by positivity
  have h1 := hx k hk t t' ht1 ht2
  have h2 := norm_le_norm_sub_add (coordKernel x A k t t')
    ((((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) : ℝ) : ℂ) *
      gevreySieveKernel t t')
  rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hM0] at h2
  have h3 : (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) *
      ‖gevreySieveKernel t t'‖ * (C_R * (Real.log x) ^ (-(3 / 4 : ℝ))) ≤
      (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k)) *
        ‖gevreySieveKernel t t'‖ * 1 := by
    gcongr
  linarith

private lemma integrable_one_add_abs_mul_exp_neg_sqrt_mp {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ (1 + |t|) * Real.exp (-a * Real.sqrt |t|)) := by
  refine (integrable_inv_one_add_sq.const_mul (4 * (1 + 720 / a ^ 6))).mono'
    (by fun_prop : Continuous fun t : ℝ ↦
      (1 + |t|) * Real.exp (-a * Real.sqrt |t|)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  have hpoly : (1 + |t|) * (1 + t ^ 2) ≤ 4 * (1 + |t| ^ 3) := by
    have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    by_cases h1 : |t| ≤ 1 <;> [nlinarith [pow_nonneg (abs_nonneg t) 3]; nlinarith]
  have h2 : |t| ^ 3 * Real.exp (-a * Real.sqrt |t|) ≤ 720 / a ^ 6 := by
    have hser := Real.pow_div_factorial_le_exp (a * Real.sqrt |t|) (by positivity) 6
    rw [show ((Nat.factorial 6 : ℕ) : ℝ) = 720 by norm_num [Nat.factorial], mul_pow,
      show (Real.sqrt |t|) ^ 6 = |t| ^ 3 by
        rw [show 6 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (abs_nonneg t)],
      div_le_iff₀ (by norm_num : (0 : ℝ) < 720)] at hser
    rw [show -a * Real.sqrt |t| = -(a * Real.sqrt |t|) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg |t|] :
    -a * Real.sqrt |t| ≤ 0), Real.exp_pos (-a * Real.sqrt |t|)]

private lemma eventually_mediumPrimeAbsIntegral_one_empty_le :
    ∃ C_abs > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop,
      mediumPrimeAbsIntegral x A 1 ∅ ≤
        C_abs * ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))
          := by
  obtain ⟨C_η, hC_η, c, hc0, _, hdecay⟩ := exists_gevreyAutoconvFourier_decay
  have hint_g := integrable_one_add_abs_mul_exp_neg_sqrt_mp (half_pos hc0)
  let I₀ : ℝ := ∫ t : ℝ, gevreyAutoconvFourier t
  let J₀ : ℝ := ∫ t : ℝ, (1 + |t|) * Real.exp (-(c / 2) * Real.sqrt |t|)
  let I_G : ℝ := ∫ q : ℝ × ℝ, ‖gevreySieveKernel q.1 q.2‖
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg gevreyAutoconvFourier_nonneg
  have hJ₀_nn : 0 ≤ J₀ := integral_nonneg fun _ ↦ by positivity
  have hI_G_nn : 0 ≤ I_G := integral_nonneg fun _ ↦ norm_nonneg _
  have hW_tot : ∀ᶠ x : ℝ in atTop,
      (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) ≤ Real.log x := by
    filter_upwards [eventually_totient_ratio_pow_KParam_le, eventually_one_le_KParam,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hpow hK1 hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    rw [Real.exp_nat_mul, Real.exp_log hL0] at hpow
    exact le_of_pow_le_pow_left₀ (by omega) hL0.le hpow
  have htail_exp : ∀ᶠ x : ℝ in atTop,
      16 * (I₀ + 1) * (C_η * (J₀ + 1)) * (Real.log x) ^ 8 *
        Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ)) ≤ 1 := by
    let a : ℝ := c / 2
    let C : ℝ := 16 * (I₀ + 1) * (C_η * (J₀ + 1))
    have ha : 0 < a := half_pos hc0
    have ht_u : Tendsto (fun x : ℝ ↦ a * (Real.log x) ^ (1 / 10 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop ha
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp Real.tendsto_log_atTop)
    have hC0 : Tendsto (fun x : ℝ ↦ (max C 1 / a ^ 80) *
        ((a * (Real.log x) ^ (1 / 10 : ℝ)) ^ 80 *
          Real.exp (-(a * (Real.log x) ^ (1 / 10 : ℝ))))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 80).comp ht_u).const_mul _
    filter_upwards [hC0.eventually (Iio_mem_nhds zero_lt_one),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    have hpow : ((Real.log x) ^ (1 / 10 : ℝ)) ^ 80 = (Real.log x) ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
    have hlt : max C 1 * (Real.log x) ^ 8 * Real.exp (-a * (Real.log x) ^ (1 / 10 : ℝ)) < 1 := by
      convert hx using 1
      rw [mul_pow, hpow, show -(a * (Real.log x) ^ (1 / 10 : ℝ)) =
        -a * (Real.log x) ^ (1 / 10 : ℝ) by ring]
      field_simp [pow_ne_zero 80 ha.ne']
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
      (by positivity)).trans hlt.le
  refine ⟨2 * I_G + 1, by positivity, fun {A} hA ↦ ?_⟩
  filter_upwards [eventually_box_error_small hA, eventually_log_x_setup hA, hW_tot, htail_exp,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (Real.exp 1)] with
    x hbox ⟨hK1, _, _, _, _, hlog⟩ hWlog htail hL1 hx_exp
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hk1 : (1 : ℕ) ∈ Finset.Icc 1 (KParam x) := Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩
  have hLk_pos : 0 < Real.log (RParam x A 1) := hlog 1 hk1
  have hLk_le : Real.log (RParam x A 1) ≤ Real.log x := by
    rw [RParam_of_le hK1, Real.log_rpow hx0]
    have hden : (1 : ℝ) ≤ 100 * (A + 1) * ((1 : ℕ) : ℝ) ^ 50 := by norm_num; linarith
    have hfrac : 1 / (100 * (A + 1) * ((1 : ℕ) : ℝ) ^ 50) ≤ 1 :=
      div_le_one_of_le₀ hden (by linarith)
    nlinarith
  have hW_pos : (0 : ℝ) < modulusW x := by exact_mod_cast modulusW_pos x
  have hφ_pos : (0 : ℝ) < Nat.totient (modulusW x) := by
    exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x)
  have h1W : 1 ≤ (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) := by
    rw [one_le_div hφ_pos]
    exact_mod_cast Nat.totient_le (modulusW x)
  let M₁ : ℝ := (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1))
  have hM₁_pos : 0 < M₁ := div_pos hW_pos (mul_pos hφ_pos hLk_pos)
  have hM₁_ge : (Real.log x)⁻¹ ≤ M₁ := by
    dsimp only [M₁]; rw [div_mul_eq_div_div, ← one_div]
    exact div_le_div₀ (by positivity) h1W hLk_pos hLk_le
  let B : ℝ := (Real.log x) ^ (1 / 5 : ℝ)
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ≤ B ∧ |q.2| ≤ B}
  let T : Set ℝ := {u : ℝ | B < |u|}
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
      (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  have hint_norm : Integrable (fun q : ℝ × ℝ ↦ ‖coordKernel x A 1 q.1 q.2‖) :=
    (integrable_coordKernel_of_log_pos hLk_pos).norm
  rw [mediumPrimeAbsIntegral_empty, ← integral_add_compl hQ_meas hint_norm]
  have hbox_int : ∫ q in Q, ‖coordKernel x A 1 q.1 q.2‖ ≤ 2 * M₁ * I_G := by
    have hmono := setIntegral_mono_on hint_norm.integrableOn
      (integrable_norm_gevreySieveKernel.const_mul (2 * M₁)).integrableOn hQ_meas
      fun q hq ↦ hbox 1 hk1 q.1 q.2 hq.1 hq.2
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral integrable_norm_gevreySieveKernel
        (Eventually.of_forall fun _ ↦ norm_nonneg _)) (by positivity))
  have htail_1d : ∫ t in T, gevreyAutoconvFourier t ≤
      (C_η * (J₀ + 1)) * Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ)) := by
    have hsqrtB : Real.sqrt B = (Real.log x) ^ (1 / 10 : ℝ) := by
      dsimp only [B]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]; norm_num
    have hpt : ∀ t ∈ T, gevreyAutoconvFourier t ≤
        (C_η * Real.exp (-(c / 2) * Real.sqrt B)) *
          ((1 + |t|) * Real.exp (-(c / 2) * Real.sqrt |t|)) := fun t ht ↦ by
      have hsq : Real.sqrt B ≤ Real.sqrt |t| := Real.sqrt_le_sqrt (le_of_lt ht)
      have hexp : Real.exp (-c * Real.sqrt |t|) =
          Real.exp (-(c / 2) * Real.sqrt |t|) * Real.exp (-(c / 2) * Real.sqrt |t|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hle_e : Real.exp (-(c / 2) * Real.sqrt |t|) ≤
          Real.exp (-(c / 2) * Real.sqrt B) := Real.exp_le_exp.mpr (by nlinarith)
      have hf := (abs_of_nonneg (gevreyAutoconvFourier_nonneg t)) ▸ hdecay t
      have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
      calc gevreyAutoconvFourier t
          ≤ C_η * Real.exp (-c * Real.sqrt |t|) := hf
        _ = (C_η * Real.exp (-(c / 2) * Real.sqrt |t|)) *
              Real.exp (-(c / 2) * Real.sqrt |t|) := by rw [hexp]; ring
        _ ≤ (C_η * Real.exp (-(c / 2) * Real.sqrt B)) *
              ((1 + |t|) * Real.exp (-(c / 2) * Real.sqrt |t|)) := by
            gcongr
            exact le_mul_of_one_le_left (Real.exp_nonneg _) h1t
    have hle := ((setIntegral_mono_on integrable_gevreyAutoconvFourier.integrableOn
      (hint_g.const_mul _).integrableOn hT_meas hpt).trans_eq (integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_g
          (Eventually.of_forall fun _ ↦ by positivity)) (by positivity))
    rw [hsqrtB] at hle
    nlinarith [Real.exp_pos (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ))]
  have hcompl_box : ∫ q in Qᶜ, gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2 ≤
      2 * I₀ * (∫ t in T, gevreyAutoconvFourier t) := by
    rw [← integral_indicator hQ_meas.compl]
    have hR1 := (integrable_gevreyAutoconvFourier.indicator hT_meas).mul_prod
      integrable_gevreyAutoconvFourier
    have hR2 := integrable_gevreyAutoconvFourier.mul_prod
      (integrable_gevreyAutoconvFourier.indicator hT_meas)
    have hT_nn : ∀ u : ℝ, 0 ≤ T.indicator gevreyAutoconvFourier u :=
      fun u ↦ Set.indicator_nonneg (fun w _ ↦ gevreyAutoconvFourier_nonneg w) u
    have hpt : ∀ p : ℝ × ℝ, Qᶜ.indicator (fun q : ℝ × ℝ ↦
        gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2) p ≤
        T.indicator gevreyAutoconvFourier p.1 * gevreyAutoconvFourier p.2 +
        gevreyAutoconvFourier p.1 * T.indicator gevreyAutoconvFourier p.2 := fun p ↦ by
      by_cases hp : p ∈ Qᶜ
      · rw [Set.indicator_of_mem hp]
        rcases not_and_or.mp (hp : ¬ (|p.1| ≤ B ∧ |p.2| ≤ B)) with h1 | h2
        · rw [Set.indicator_of_mem (a := p.1) (lt_of_not_ge h1) gevreyAutoconvFourier]
          linarith [mul_nonneg (gevreyAutoconvFourier_nonneg p.1) (hT_nn p.2)]
        · rw [Set.indicator_of_mem (a := p.2) (lt_of_not_ge h2) gevreyAutoconvFourier]
          linarith [mul_nonneg (hT_nn p.1) (gevreyAutoconvFourier_nonneg p.2)]
      · rw [Set.indicator_of_notMem hp]
        exact add_nonneg (mul_nonneg (hT_nn p.1) (gevreyAutoconvFourier_nonneg p.2))
          (mul_nonneg (gevreyAutoconvFourier_nonneg p.1) (hT_nn p.2))
    have hfint : Integrable (fun q : ℝ × ℝ ↦
        gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2) := by
      rw [Measure.volume_eq_prod]
      exact integrable_gevreyAutoconvFourier.mul_prod integrable_gevreyAutoconvFourier
    exact ((integral_mono (hfint.indicator hQ_meas.compl) (hR1.add hR2) hpt).trans_eq
      (integral_add hR1 hR2)).trans_eq (by
        rw [Measure.volume_eq_prod, integral_prod_mul, integral_prod_mul,
          integral_indicator hT_meas]
        dsimp only [I₀]; ring)
  have hcompl_int : ∫ q in Qᶜ, ‖coordKernel x A 1 q.1 q.2‖ ≤ M₁ := by
    have hdom : Integrable (fun q : ℝ × ℝ ↦
        8 * (Real.log x) ^ 6 * (gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2)) := by
      rw [Measure.volume_eq_prod]
      exact (integrable_gevreyAutoconvFourier.mul_prod integrable_gevreyAutoconvFourier).const_mul _
    have h1 : ∫ q in Qᶜ, ‖coordKernel x A 1 q.1 q.2‖ ≤
        8 * (Real.log x) ^ 6 *
          ∫ q in Qᶜ, gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_norm.integrableOn hdom.integrableOn hQ_meas.compl fun q _ ↦
        (norm_coordKernel_le hLk_pos q.1 q.2).trans ?_
      have hmul : ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) ^ 3 *
          (1 + Real.log (RParam x A 1)) ^ 3 ≤ 8 * (Real.log x) ^ 6 :=
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hWlog 3)
          (pow_le_pow_left₀ (by linarith)
            (by linarith : 1 + Real.log (RParam x A 1) ≤ 2 * Real.log x)
            3) (by positivity) (by positivity)).trans_eq (by ring)
      nlinarith [mul_nonneg (gevreyAutoconvFourier_nonneg q.1) (gevreyAutoconvFourier_nonneg q.2)]
    have hT_int_nn : 0 ≤ ∫ t in T, gevreyAutoconvFourier t :=
      setIntegral_nonneg hT_meas fun t _ ↦ gevreyAutoconvFourier_nonneg t
    have h2 : ∫ q in Qᶜ, ‖coordKernel x A 1 q.1 q.2‖ ≤
        16 * (I₀ + 1) * (C_η * (J₀ + 1)) * (Real.log x) ^ 6 *
          Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ)) := by
      have h12 : 2 * I₀ * (∫ t in T, gevreyAutoconvFourier t) ≤
          2 * (I₀ + 1) * ((C_η * (J₀ + 1)) * Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ))) :=
        mul_le_mul (by linarith) htail_1d hT_int_nn (by positivity)
      calc _ ≤ 8 * (Real.log x) ^ 6 * (2 * I₀ * (∫ t in T, gevreyAutoconvFourier t)) :=
            h1.trans (mul_le_mul_of_nonneg_left hcompl_box (by positivity))
        _ ≤ 8 * (Real.log x) ^ 6 * (2 * (I₀ + 1) *
              ((C_η * (J₀ + 1)) * Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ)))) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = _ := by ring
    have hinv_le : 16 * (I₀ + 1) * (C_η * (J₀ + 1)) * (Real.log x) ^ 6 *
        Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ)) ≤ (Real.log x)⁻¹ := by
      rw [← one_mul (Real.log x)⁻¹, le_mul_inv_iff₀ hL0]
      have hpow78 : (Real.log x) ^ 7 ≤ (Real.log x) ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
      calc 16 * (I₀ + 1) * (C_η * (J₀ + 1)) * (Real.log x) ^ 6 *
            Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ)) * Real.log x
          = 16 * (I₀ + 1) * (C_η * (J₀ + 1)) * (Real.log x) ^ 7 *
              Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ)) := by ring
        _ ≤ 16 * (I₀ + 1) * (C_η * (J₀ + 1)) * (Real.log x) ^ 8 *
              Real.exp (-(c / 2) * (Real.log x) ^ (1 / 10 : ℝ)) := by gcongr
        _ ≤ 1 := htail
    exact h2.trans (hinv_le.trans hM₁_ge)
  linarith

/-- Uniform singleton medium-prime sum bound at shift `kStar = 1`:
`∑_{w(x) < p ≤ R₁(x, A)} |M₁(p)| ≤ C_one * sieveMainProd x A`, with `C_one` independent of
`A ≥ 0`. -/
theorem eventually_sum_sieveMainTerm_medium_one_le :
    ∃ C_one > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop,
      ∑ p ∈ (Finset.Icc 1 ⌊RParam x A 1⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        |sieveMainTerm gevreyAutoconvBumpTilted x A 1 p| ≤
      C_one * sieveMainProd x A := by
  obtain ⟨C_one_ci, hC_ci, hci_one⟩ := eventually_sum_norm_mediumPrimeCoordIntegral_one_le
  obtain ⟨C_abs, hC_abs, habs_one⟩ := eventually_mediumPrimeAbsIntegral_one_empty_le
  obtain ⟨C₀, hC₀, hci_bd⟩ := eventually_norm_coordIntegral_le
  refine ⟨2 * (C_one_ci + C_abs), by positivity, fun {A} hA ↦ ?_⟩
  filter_upwards [eventually_log_x_setup hA, hci_one hA, habs_one hA, hci_bd hA,
    eventually_medium_error_factors hC₀.le (A := 1) le_rfl,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x ⟨hK1, hKw, hw2, h8Kw, hR2, hlog⟩ hci1 habs1 hbd_x ⟨_, hmid, hδ_le, hw_exp⟩ hL1
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hW_pos : (0 : ℝ) < modulusW x := by exact_mod_cast modulusW_pos x
  have hφ_pos : (0 : ℝ) < Nat.totient (modulusW x) := by
    exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x)
  have hk_mem1 : (1 : ℕ) ∈ Finset.Icc 1 (KParam x) := Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩
  have hlk1_pos : 0 < Real.log (RParam x A 1) := hlog 1 hk_mem1
  have hc_pos : 0 < gevreySieveConst := lt_of_lt_of_le zero_lt_one one_le_gevreySieveConst
  have hsp_nn : 0 ≤ sieveMainProd x A := (sieveMainProd_pos hlog).le
  have hlogw_pos : 0 < Real.log (wParam x) :=
    (Real.log_pos (Real.one_lt_exp_iff.mpr zero_lt_one)).trans
      (Real.log_lt_log (Real.exp_pos 1) hw_exp)
  have hw_pos : 0 < wParam x := (Real.exp_pos 1).trans hw_exp
  let S : Finset ℕ := (Finset.Icc 1 ⌊RParam x A 1⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  have hS : ∀ p ∈ S, p.Prime ∧ wParam x < (p : ℝ) := fun p hp ↦ (Finset.mem_filter.mp hp).2
  obtain ⟨D, hD_pos, hD_sum, hD_le, hD_eval⟩ :=
    exists_dirichletSeries_normEuler_medium_subset (K := KParam x) (kStar := 1) hK1 h8Kw hS
  let i₀ : Fin (KParam x) := ⟨0, hK1⟩
  have hi₀_eq : i₀.1 + 1 = 1 := rfl
  have hcmf_pos (i : Fin (KParam x)) :
      0 < (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
        gevreySieveConst := by
    have hl := hlog (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
    positivity
  let B_rest : ℝ := (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) *
    (sieveMainProd x A / ((modulusW x : ℝ) /
      ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)) * gevreySieveConst))
  have hB_rest_eq :
      (∏ i ∈ Finset.univ.erase i₀,
        ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
          gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)))) = B_rest := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin (KParam x)))
      (fun i ↦ (modulusW x : ℝ) /
        ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
          gevreySieveConst) (Finset.mem_univ i₀)
    have hprod_full : (∏ i : Fin (KParam x),
        (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
          gevreySieveConst) = sieveMainProd x A := by
      rw [sieveMainProd_def]
      exact Finset.prod_bij (fun i _ ↦ i.1 + 1) (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
        (fun _ _ _ _ hij ↦ Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨k - 1, by
          have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
          Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hprod_full, hi₀_eq] at hsplit
    have hrest :
        (∏ i ∈ Finset.univ.erase i₀,
          (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
            gevreySieveConst) =
        sieveMainProd x A / ((modulusW x : ℝ) /
          ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)) * gevreySieveConst) := by
      rw [← hsplit, mul_div_cancel_left₀ _ (hi₀_eq ▸ hcmf_pos i₀).ne']
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, hrest, mul_comm]
  have hB_rest_nn : 0 ≤ B_rest := by dsimp only [B_rest]; positivity
  have hM_div : B_rest * ((modulusW x : ℝ) /
      ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1))) ≤
      (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A := by
    dsimp only [B_rest]
    have hpos : 0 < (modulusW x : ℝ) /
        ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)) := by positivity
    have hdiv_le : ((modulusW x : ℝ) /
        ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1))) /
        ((modulusW x : ℝ) /
          ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)) * gevreySieveConst) ≤ 1 := by
      rw [div_mul_eq_div_div, div_self hpos.ne', one_div]
      exact inv_le_one_of_one_le₀ one_le_gevreySieveConst
    calc _ = (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A *
            (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1))) /
              ((modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)) *
                gevreySieveConst)) := by ring
      _ ≤ (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A * 1 :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = _ := mul_one _
  have hpt_p : ∀ p ∈ S,
      |sieveMainTerm gevreyAutoconvBumpTilted x A 1 p| ≤
        B_rest * ∑' mm',
          ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖ +
        B_rest * mediumPrimeAbsIntegral x A 1 {p} * ∑' mm', ‖D {p} mm'‖ := fun p hp ↦ by
    have hPp : ∀ q ∈ ({p} : Finset ℕ), q.Prime ∧ wParam x < (q : ℝ) := by
      intro q hq; rw [Finset.mem_singleton.mp hq]; exact hS p hp
    have hsub : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hp
    have hfac := coord_sieveMainTerm_medium_factor_eq x A hK1 hKw hw2 h8Kw hR2 hlog
      1 le_rfl hK1 {p} hPp (fun Q hQ ↦ hD_pos Q ((Finset.mem_powerset.mp hQ).trans hsub))
      (fun Q hQ ↦ hD_sum Q ((Finset.mem_powerset.mp hQ).trans hsub))
      (fun w w' hw ↦ hD_eval {p} hsub w w' hw)
    rw [Finset.prod_singleton] at hfac
    have hps : ({p} : Finset ℕ).powerset = {∅, {p}} := by
      ext Q; simp [Finset.subset_singleton_iff]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hfac, hps,
      Finset.sum_pair (Finset.empty_ne_singleton p)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hD0 := hD_sum ∅ (Finset.empty_subset S)
      have hterm_le (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) :
          ‖D ∅ mm' * ∏ i : Fin (KParam x),
            if i.1 + 1 = 1 then mediumPrimeCoordIntegral x A 1 (mm'.1 i) (mm'.2 i) {p}
            else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
            ‖D ∅ mm'‖ *
              (B_rest * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖) := by
        by_cases h0 : D ∅ mm' = 0
        · simp [h0]
        · have hm := hD_pos ∅ (Finset.empty_subset S) mm' h0
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hprod_le : ∏ i : Fin (KParam x),
              ‖if i.1 + 1 = 1 then mediumPrimeCoordIntegral x A 1 (mm'.1 i) (mm'.2 i) {p}
                else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
              ∏ i : Fin (KParam x),
                if i = i₀ then ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖
                else (modulusW x : ℝ) /
                  ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                    gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            by_cases his : i = i₀
            · subst his; rw [ite_eq_left hi₀_eq, ite_eq_left rfl]
            · have hneq : i.1 + 1 ≠ 1 := fun h ↦ his (Fin.ext (by dsimp [i₀]; omega))
              rw [ite_eq_right hneq, ite_eq_right his]
              exact hbd_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩) _ _ (hm i).1 (hm i).2
          refine hprod_le.trans_eq ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl]
          have heq : (∏ i ∈ Finset.univ.erase i₀,
              if i = i₀ then ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖ else
                (modulusW x : ℝ) /
                  ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                    gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) = B_rest := by
            rw [← hB_rest_eq]
            exact Finset.prod_congr rfl fun i hi ↦ ite_eq_right fun h ↦ (Finset.mem_erase.mp hi).1 h
          rw [heq]; ring
      have hmed_bd (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) :
          ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖ ≤
            ‖D ∅ mm'‖ * mediumPrimeAbsIntegral x A 1 {p} := by
        by_cases h0 : D ∅ mm' = 0
        · simp [h0]
        · have hm := hD_pos ∅ (Finset.empty_subset S) mm' h0
          exact mul_le_mul_of_nonneg_left
            (norm_mediumPrimeCoordIntegral_le_abs hlk1_pos
              (hm i₀).1 (hm i₀).2 {p} fun q hq ↦ (hPp q hq).1.one_le)
            (norm_nonneg _)
      have hs_med : Summable (fun mm' ↦
          ‖D ∅ mm'‖ * (B_rest * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖)) :=
        (hD0.mul_right (B_rest * mediumPrimeAbsIntegral x A 1 {p})).of_nonneg_of_le
          (fun _ ↦ by positivity) fun mm' ↦ by
            have := hmed_bd mm'
            nlinarith [norm_nonneg (D ∅ mm')]
      have hs_lhs : Summable (fun mm' ↦ ‖D ∅ mm' * ∏ i : Fin (KParam x),
          if i.1 + 1 = 1 then mediumPrimeCoordIntegral x A 1 (mm'.1 i) (mm'.2 i) {p}
          else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖) :=
        hs_med.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      calc _ ≤ ∑' mm', ‖D ∅ mm' * ∏ i : Fin (KParam x),
              if i.1 + 1 = 1 then mediumPrimeCoordIntegral x A 1 (mm'.1 i) (mm'.2 i) {p}
              else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ :=
            norm_tsum_le_tsum_norm hs_lhs
        _ ≤ ∑' mm', ‖D ∅ mm'‖ *
              (B_rest * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖) :=
            hs_lhs.tsum_le_tsum hterm_le hs_med
        _ = B_rest * ∑' mm',
              ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖ := by
            rw [← tsum_mul_left]
            exact tsum_congr fun mm' ↦ by ring
    · have hDp := hD_sum {p} hsub
      have hterm_le (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) :
          ‖D {p} mm' * ∏ i : Fin (KParam x),
            if i.1 + 1 = 1 then mediumPrimeCoordIntegral x A 1 (mm'.1 i) (mm'.2 i) {p}
            else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
            ‖D {p} mm'‖ * (B_rest * mediumPrimeAbsIntegral x A 1 {p}) := by
        by_cases h0 : D {p} mm' = 0
        · simp [h0]
        · have hm := hD_pos {p} hsub mm' h0
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hprod_le : ∏ i : Fin (KParam x),
              ‖if i.1 + 1 = 1 then mediumPrimeCoordIntegral x A 1 (mm'.1 i) (mm'.2 i) {p}
                else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
              ∏ i : Fin (KParam x),
                if i = i₀ then mediumPrimeAbsIntegral x A 1 {p}
                else (modulusW x : ℝ) /
                  ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                    gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            by_cases his : i = i₀
            · subst his
              rw [ite_eq_left hi₀_eq, ite_eq_left rfl]
              exact norm_mediumPrimeCoordIntegral_le_abs hlk1_pos
                (hm i₀).1 (hm i₀).2 {p} fun q hq ↦ (hPp q hq).1.one_le
            · have hneq : i.1 + 1 ≠ 1 := fun h ↦ his (Fin.ext (by dsimp [i₀]; omega))
              rw [ite_eq_right hneq, ite_eq_right his]
              exact hbd_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩) _ _ (hm i).1 (hm i).2
          refine hprod_le.trans_eq ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl]
          have heq : (∏ i ∈ Finset.univ.erase i₀,
              if i = i₀ then mediumPrimeAbsIntegral x A 1 {p} else
                (modulusW x : ℝ) /
                  ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                    gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) = B_rest := by
            rw [← hB_rest_eq]
            exact Finset.prod_congr rfl fun i hi ↦ ite_eq_right fun h ↦ (Finset.mem_erase.mp hi).1 h
          rw [heq]; ring
      have hs_lhs : Summable (fun mm' ↦ ‖D {p} mm' * ∏ i : Fin (KParam x),
          if i.1 + 1 = 1 then mediumPrimeCoordIntegral x A 1 (mm'.1 i) (mm'.2 i) {p}
          else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖) :=
        (hDp.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      calc _ ≤ ∑' mm', ‖D {p} mm' * ∏ i : Fin (KParam x),
              if i.1 + 1 = 1 then mediumPrimeCoordIntegral x A 1 (mm'.1 i) (mm'.2 i) {p}
              else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ :=
            norm_tsum_le_tsum_norm hs_lhs
        _ ≤ ∑' mm', ‖D {p} mm'‖ * (B_rest * mediumPrimeAbsIntegral x A 1 {p}) :=
            hs_lhs.tsum_le_tsum hterm_le (hDp.mul_right _)
        _ = B_rest * mediumPrimeAbsIntegral x A 1 {p} * ∑' mm', ‖D {p} mm'‖ := by
            rw [tsum_mul_right, mul_comm]
  have hs_sum_p : ∀ p ∈ S, Summable (fun mm' ↦
      ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖) := fun p hp ↦
    ((hD_sum ∅ (Finset.empty_subset S)).mul_right
        (mediumPrimeAbsIntegral x A 1 {p})).of_nonneg_of_le
      (fun _ ↦ by positivity) fun mm' ↦ by
        by_cases h0 : D ∅ mm' = 0
        · simp [h0]
        · have hm := hD_pos ∅ (Finset.empty_subset S) mm' h0
          exact mul_le_mul_of_nonneg_left
            (norm_mediumPrimeCoordIntegral_le_abs hlk1_pos (hm i₀).1 (hm i₀).2 {p}
              fun q hq ↦ (hS q (by rw [Finset.mem_singleton.mp hq]; exact hp)).1.one_le)
            (norm_nonneg _)
  have hQ0_sum :
      ∑ p ∈ S, B_rest * ∑' mm',
          ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖ ≤
        Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) *
          C_one_ci * sieveMainProd x A := by
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hs_sum_p]
    have hpt_mm : ∀ mm',
        (∑ p ∈ S, ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖) ≤
          ‖D ∅ mm'‖ * (C_one_ci *
            ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) :=
      fun mm' ↦ by
        by_cases h0 : D ∅ mm' = 0
        · simp [h0]
        · have hm := hD_pos ∅ (Finset.empty_subset S) mm' h0
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hci1 (mm'.1 i₀) (mm'.2 i₀) (hm i₀).1 (hm i₀).2)
            (norm_nonneg _)
    have hs_lhs : Summable (fun mm' ↦ ∑ p ∈ S,
        ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖) :=
      summable_sum hs_sum_p
    have hts_le := hs_lhs.tsum_le_tsum hpt_mm
      ((hD_sum ∅ (Finset.empty_subset S)).mul_right _)
    rw [tsum_mul_right] at hts_le
    have hD0_le := hD_le ∅ (Finset.empty_subset S)
    rw [Finset.prod_empty, one_mul] at hD0_le
    have hmul_c :
        (∑' mm', ‖D ∅ mm'‖) * (C_one_ci *
          ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) ≤
        Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) * (C_one_ci *
          ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) :=
      mul_le_mul_of_nonneg_right hD0_le (by positivity)
    have hmul_b :
        Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (B_rest * ((modulusW x : ℝ) /
            ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) * C_one_ci ≤
        Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          ((1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A) *
          C_one_ci :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_div (Real.exp_pos _).le) hC_ci.le
    calc B_rest * ∑' mm', ∑ p ∈ S,
            ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖
        ≤ B_rest * ((∑' mm', ‖D ∅ mm'‖) * (C_one_ci *
            ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1))))) :=
          mul_le_mul_of_nonneg_left hts_le hB_rest_nn
      _ ≤ B_rest * (Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) * (C_one_ci *
            ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1))))) :=
          mul_le_mul_of_nonneg_left hmul_c hB_rest_nn
      _ = Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            (B_rest * ((modulusW x : ℝ) /
              ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) * C_one_ci := by ring
      _ ≤ Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            ((1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A) *
            C_one_ci := hmul_b
      _ = _ := by ring
  have hQp_sum :
      ∑ p ∈ S, B_rest * mediumPrimeAbsIntegral x A 1 {p} * ∑' mm', ‖D {p} mm'‖ ≤
        Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) *
          C_abs * sieveMainProd x A := by
    have hpt_Qp : ∀ p ∈ S,
        B_rest * mediumPrimeAbsIntegral x A 1 {p} * ∑' mm', ‖D {p} mm'‖ ≤
          Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            (B_rest * ((modulusW x : ℝ) /
              ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) *
            C_abs * (24 * (KParam x : ℝ) / (p : ℝ) ^ 2) := fun p hp ↦ by
      have hmed : mediumPrimeAbsIntegral x A 1 {p} ≤
          (4 / (p : ℝ)) * mediumPrimeAbsIntegral x A 1 ∅ := by
        simpa using mediumPrimeAbsIntegral_union_le hlk1_pos (Finset.disjoint_empty_right {p})
          (fun q hq ↦ (hS q (by rw [Finset.mem_singleton.mp hq]; exact hp)).1.one_le) (by simp)
      have hmed2 : mediumPrimeAbsIntegral x A 1 {p} ≤
          (4 / (p : ℝ)) * (C_abs * ((modulusW x : ℝ) /
            ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) :=
        hmed.trans (mul_le_mul_of_nonneg_left habs1 (by positivity))
      have hDp_le : ∑' mm', ‖D {p} mm'‖ ≤
          (6 * (KParam x : ℝ) / (p : ℝ)) * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) := by
        simpa using hD_le {p} (Finset.singleton_subset_iff.mpr hp)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).1.pos
      calc B_rest * mediumPrimeAbsIntegral x A 1 {p} * ∑' mm', ‖D {p} mm'‖
          ≤ B_rest * ((4 / (p : ℝ)) * (C_abs * ((modulusW x : ℝ) /
              ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1))))) *
              ((6 * (KParam x : ℝ) / (p : ℝ)) *
                Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmed2 hB_rest_nn) hDp_le
              (tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hsum_inv : ∑ p ∈ S, 24 * (KParam x : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
      have hts := EulerProduct.tsum_prime_gt_one_div_sq_le hw_exp
      have hsum_1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤
          4 * Real.log 4 / (wParam x * Real.log (wParam x)) :=
        (Finset.sum_le_sum fun p hp ↦ by rw [ite_eq_left (hS p hp)]).trans
          ((EulerProduct.summable_prime_gt_one_div_sq (wParam x)).sum_le_tsum S
            (fun _ _ ↦ by split_ifs <;> positivity) |>.trans hts)
      calc ∑ p ∈ S, 24 * (KParam x : ℝ) / (p : ℝ) ^ 2
          = 24 * (KParam x : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x))) :=
            mul_le_mul_of_nonneg_left hsum_1 (by positivity)
        _ ≤ 1 := hδ_le
    have hsum_nn : 0 ≤ ∑ p ∈ S, 24 * (KParam x : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have houter_le :
        Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (B_rest * ((modulusW x : ℝ) /
            ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) * C_abs ≤
        Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          ((1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A) *
          C_abs :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_div (Real.exp_pos _).le) hC_abs.le
    calc ∑ p ∈ S, B_rest * mediumPrimeAbsIntegral x A 1 {p} * ∑' mm', ‖D {p} mm'‖
        ≤ Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            (B_rest * ((modulusW x : ℝ) /
              ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1)))) *
            C_abs * ∑ p ∈ S, 24 * (KParam x : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_Qp
      _ ≤ Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            ((1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A) *
            C_abs * 1 :=
          mul_le_mul houter_le hsum_inv hsum_nn (by positivity)
      _ = _ := by ring
  calc ∑ p ∈ S, |sieveMainTerm gevreyAutoconvBumpTilted x A 1 p|
      ≤ (∑ p ∈ S, B_rest * ∑' mm',
            ‖D ∅ mm'‖ * ‖mediumPrimeCoordIntegral x A 1 (mm'.1 i₀) (mm'.2 i₀) {p}‖) +
          ∑ p ∈ S, B_rest * mediumPrimeAbsIntegral x A 1 {p} * ∑' mm', ‖D {p} mm'‖ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt_p
    _ ≤ (Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1)) *
          (C_one_ci + C_abs) * sieveMainProd x A := by linarith [hQ0_sum, hQp_sum]
    _ ≤ 2 * (C_one_ci + C_abs) * sieveMainProd x A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmid (by positivity)) hsp_nn

end Papers.arxiv_2604_15042
