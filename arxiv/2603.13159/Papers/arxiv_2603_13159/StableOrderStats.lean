module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2603_13159.DegenerateVertices

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.InfinitePi

/-! # Stable Laplace Limit, Non-Self-Averaging, and Pareto Order Statistics

Formalizes the asymptotic stable Laplace limit, macroscopic non-self-averaging of `r_0`, and
rescaled Pareto order-statistic convergence from Supplementary Information Section IV
(`app:rzerouno`, eqs. `(S23)`–`(S31)`) of Catanzaro–van der Hofstad–Garlaschelli
(`arXiv:2603.13159`):

1. Laplace transform convergence `tendsto_rescaledTotalWeight_laplace` of `S_n` to
   `exp(-Γ(1 - α) a^α)` and the double-Laplace identity `pareto_stable_double_laplace`
   (eqs. `(S26)`–`(S27)`).
2. Strict anti-monotonicity `strictAntiOn_r0Approx` and non-self-averaging
   `r0Approx_non_self_averaging` (eq. `(S24)`).
3. Joint density `paretoOrderStatJointDensity`, convergence `tendsto_paretoOrderStatJointDensity`
   (eqs. `(S29)`–`(S31)`), and almost-sure summability `gammaJumpSeries_ae_summable` /
   `gammaJumpSeries_ae_summable_infinitePi` (eq. `(S30)`).

## Source correspondence

* Supplementary Information Section IV (`\label{app:rzerouno}`, lines 799–915, eqs. `(S23)`–`(S31)`)
  in `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped ENNReal NNReal Topology Function
open MeasureTheory Real Set Filter ProbabilityTheory

namespace Papers.arxiv_2603_13159

/-! ### 1. Stable Laplace Limit and Non-Self-Averaging of `r_0` -/

private lemma lowerIncompleteGamma_le_rpow_div {s a : ℝ} (hs0 : 0 < s) (ha : 0 ≤ a) :
    TauCeti.lowerIncompleteGamma s a ≤ a ^ s / s := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral ha]
  calc ∫ t in (0 : ℝ)..a, t ^ (s - 1) * Real.exp (-t)
      ≤ ∫ t in (0 : ℝ)..a, t ^ (s - 1) := by
        refine intervalIntegral.integral_mono_on ha
          (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < s - 1) 0 a)
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)) fun t ht ↦ ?_
        exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
    _ = (a ^ (s - 1 + 1) - (0 : ℝ) ^ (s - 1 + 1)) / (s - 1 + 1) :=
        integral_rpow (Or.inl (by linarith))
    _ = a ^ s / s := by
        have h1 : s - 1 + 1 = s := by ring
        rw [h1, Real.zero_rpow hs0.ne', sub_zero]

private lemma abs_r0Approx_sub_one_add_le {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    |r0Approx α a - (1 - Real.Gamma (1 - α) * a ^ α)| ≤ (1 + (1 - α)⁻¹) * a := by
  rw [r0Approx_def, upperIncompleteGamma_neg_eq hα0 hα1 ha]
  have hid : α * a ^ α * ((a ^ (-α) * Real.exp (-a) -
      (Real.Gamma (1 - α) - TauCeti.lowerIncompleteGamma (1 - α) a)) / α) -
      (1 - Real.Gamma (1 - α) * a ^ α) =
      (Real.exp (-a) - 1) + a ^ α * TauCeti.lowerIncompleteGamma (1 - α) a := by
    have hpow : a ^ α * a ^ (-α) = 1 := by
      rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
    field_simp [hα0.ne']
    linear_combination Real.exp (-a) * hpow
  rw [hid]
  have h1 : |Real.exp (-a) - 1| ≤ a := by
    rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)])]
    linarith [Real.add_one_le_exp (-a)]
  have h2 : |a ^ α * TauCeti.lowerIncompleteGamma (1 - α) a| ≤ (1 - α)⁻¹ * a := by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
      (TauCeti.lowerIncompleteGamma_nonneg _ _))]
    calc a ^ α * TauCeti.lowerIncompleteGamma (1 - α) a
        ≤ a ^ α * (a ^ (1 - α) / (1 - α)) :=
          mul_le_mul_of_nonneg_left
            (lowerIncompleteGamma_le_rpow_div (by linarith) ha.le)
            (Real.rpow_nonneg ha.le _)
      _ = (1 - α)⁻¹ * (a ^ α * a ^ (1 - α)) := by ring
      _ = (1 - α)⁻¹ * a := by
          rw [← Real.rpow_add ha, add_sub_cancel, Real.rpow_one]
  calc |(Real.exp (-a) - 1) + a ^ α * TauCeti.lowerIncompleteGamma (1 - α) a|
      ≤ |Real.exp (-a) - 1| + |a ^ α * TauCeti.lowerIncompleteGamma (1 - α) a| := abs_add_le _ _
    _ ≤ a + (1 - α)⁻¹ * a := add_le_add h1 h2
    _ = (1 + (1 - α)⁻¹) * a := by ring

/-- Convergence of the Laplace transform of the rescaled total weight `S_n = δ_n ∑_{j=1}^n w_j`
to the one-sided `α`-stable Laplace transform `exp(-Γ(1 - α) a^α)` (eq. `(S23)` / `(S27)`). -/
theorem tendsto_rescaledTotalWeight_laplace {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦
      ∫ w, Real.exp (-(a * rescaledTotalWeight n α w))
        ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α))
      atTop (𝓝 (Real.exp (-(Real.Gamma (1 - α) * a ^ α)))) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hfact : ∀ n : ℕ,
      (∫ w, Real.exp (-(a * rescaledTotalWeight n α w))
        ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α)) =
        (∫ x : ℝ, Real.exp (-(a * msmScale n α * x)) ∂(paretoMeasure 1 α)) ^ n := by
    intro n
    have hprod : (fun w : Fin n → ℝ ↦ Real.exp (-(a * rescaledTotalWeight n α w))) =
        fun w ↦ ∏ j : Fin n, Real.exp (-(a * msmScale n α * w j)) := by
      ext w; rw [rescaledTotalWeight_def, ← Real.exp_sum, Finset.sum_neg_distrib,
        ← Finset.mul_sum]; ring_nf
    rw [hprod, integral_fintype_prod_eq_prod (f := fun _ x ↦ Real.exp (-(a * msmScale n α * x)))]
    simp [Finset.prod_const]
  simp_rw [hfact]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow hα0.ne']
  · let c := Real.Gamma (1 - α) * a ^ α
    let I : ℕ → ℝ := fun n ↦ ∫ x : ℝ, Real.exp (-(a * msmScale n α * x)) ∂(paretoMeasure 1 α)
    have hI_eq : ∀ n : ℕ, 0 < n → I n = r0Approx α (a * msmScale n α) := by
      intro n hn
      have hb : 0 < a * msmScale n α := mul_pos ha_pos (msmScale_pos hn α)
      dsimp only [I]
      rw [TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα0.le,
        r0Approx_eq_pareto_laplace hb, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne (1 : ℝ)] with x hx1
      by_cases hx : 1 < x
      · simp [hx, smul_eq_mul, mul_comm]
      · have hlt : ¬ 1 ≤ x := fun hle ↦ hx1 (le_antisymm (not_lt.mp hx) hle)
        simp [hx, paretoPDFReal, hlt]
    have hI_bounds : ∀ n : ℕ, 0 < n → 0 < I n ∧ I n ≤ 1 := by
      intro n hn
      have hb : 0 < a * msmScale n α := mul_pos ha_pos (msmScale_pos hn α)
      rw [hI_eq n hn, r0Approx_eq_pareto_laplace hb]
      refine ⟨?_, r0Kernel_le_one hα0 hb.le⟩
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioi (1 : ℝ) ⊆ Function.support
            (fun u ↦ Real.exp (-(a * msmScale n α * u)) * paretoPDFReal 1 α u) := by
          intro u hu; rw [Function.mem_support]
          exact mul_ne_zero (Real.exp_pos _).ne'
            (paretoPDFReal_pos zero_lt_one hα0 hu.out.le).ne'
        calc (0 : ℝ≥0∞) < volume (Ioi (1 : ℝ)) := by simp
          _ ≤ volume (Function.support _ ∩ Ioi (1 : ℝ)) :=
            measure_mono (Set.subset_inter hsub Subset.rfl)
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u _ ↦
          mul_nonneg (Real.exp_pos _).le (paretoPDFReal_nonneg zero_le_one hα0.le u))
      · exact (integrableOn_paretoPDFReal_Ioi hα0).bdd_mul (c := 1) (by fun_prop)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg hb.le (zero_le_one.trans hu.le)))))
    have happrox : ∀ n : ℕ, 0 < n →
        |(n : ℝ) * (I n - 1) - (-c)| ≤ (1 + (1 - α)⁻¹) * a * (n : ℝ) ^ (1 - 1 / α) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hb : 0 < a * msmScale n α := mul_pos ha_pos (msmScale_pos hn α)
      have hb_pow : (a * msmScale n α) ^ α = a ^ α / (n : ℝ) := by
        rw [Real.mul_rpow ha_pos.le (msmScale_nonneg n α), msmScale_def,
          ← Real.rpow_mul hn_pos.le]
        have hexp : -(1 / α) * α = -1 := by field_simp [hα0.ne']
        rw [hexp, Real.rpow_neg_one, div_eq_mul_inv]
      have h1 := abs_r0Approx_sub_one_add_le hα0 hα1 hb
      rw [← hI_eq n hn, hb_pow] at h1
      have hrearr : (n : ℝ) * (I n - 1) - (-c) =
          (n : ℝ) * (I n - (1 - Real.Gamma (1 - α) * (a ^ α / (n : ℝ)))) := by
        dsimp only [c]; field_simp [hn_pos.ne']; ring
      rw [hrearr, abs_mul, abs_of_pos hn_pos]
      calc (n : ℝ) * |I n - (1 - Real.Gamma (1 - α) * (a ^ α / (n : ℝ)))|
          ≤ (n : ℝ) * ((1 + (1 - α)⁻¹) * (a * msmScale n α)) :=
            mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = (1 + (1 - α)⁻¹) * a * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / α))) := by
            rw [msmScale_def, Real.rpow_one]; ring
        _ = (1 + (1 - α)⁻¹) * a * (n : ℝ) ^ (1 - 1 / α) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    have h_err_tendsto : Tendsto
        (fun n : ℕ ↦ (1 + (1 - α)⁻¹) * a * (n : ℝ) ^ (1 - 1 / α)) atTop (𝓝 0) := by
      have h1_lt : 1 < 1 / α := (one_lt_div hα0).mpr hα1
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / α - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / α - 1)).comp tendsto_natCast_atTop_atTop
      simpa [neg_sub] using hpow.const_mul ((1 + (1 - α)⁻¹) * a)
    have hn_sub_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) * (I n - 1)) atTop (𝓝 (-c)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_err_tendsto
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs]; exact happrox n hn
    have hI_tendsto : Tendsto I atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (I n - 1)) * (n : ℝ)⁻¹) atTop (𝓝 ((-c) * 0)) :=
        hn_sub_tendsto.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at hdiv
      have hev : (fun n : ℕ ↦ ((n : ℝ) * (I n - 1)) * (n : ℝ)⁻¹ + 1) =ᶠ[atTop] I := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [mul_assoc, mul_comm (I n - 1) (n : ℝ)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hn_pos.ne', one_mul, sub_add_cancel]
      simpa using (hdiv.add tendsto_const_nhds).congr' hev
    have hlog_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (I n)) atTop (𝓝 (-c)) := by
      have hlow : Tendsto (fun n : ℕ ↦ (n : ℝ) * (I n - 1) * (I n)⁻¹) atTop (𝓝 (-c)) := by
        simpa using hn_sub_tendsto.mul (hI_tendsto.inv₀ one_ne_zero)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hn_sub_tendsto ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        obtain ⟨hpos, _⟩ := hI_bounds n hn
        have h1 := Real.one_sub_inv_le_log_of_pos hpos
        have hid : 1 - (I n)⁻¹ = (I n - 1) * (I n)⁻¹ := by field_simp [hpos.ne']
        rw [hid] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        obtain ⟨hpos, _⟩ := hI_bounds n hn
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (Nat.cast_nonneg n)
    refine ((Real.continuous_exp.tendsto (-c)).comp hlog_tendsto).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hpos, _⟩ := hI_bounds n hn
    dsimp only [Function.comp_apply]
    rw [mul_comm (n : ℝ) (Real.log (I n)), Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]

/-- Double-Laplace identity (eqs. `(S26)`–`(S27)`): integrating the limiting Laplace transform
`exp(-Γ(1 - α) w^α)` against `Pareto(1, α)` matches the `n → ∞` limit of `𝔼[exp(-W S_n)]`. -/
theorem pareto_stable_double_laplace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ w in Ioi (1 : ℝ), Real.exp (-(Real.Gamma (1 - α) * w ^ α)) * paretoPDFReal 1 α w =
      ∫ w in Ioi (1 : ℝ),
        (limUnder atTop fun n : ℕ ↦
          ∫ s, Real.exp (-(w * rescaledTotalWeight n α s))
            ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α)) *
        paretoPDFReal 1 α w := by
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  rw [(tendsto_rescaledTotalWeight_laplace hα0 hα1 (zero_le_one.trans hw.le)).limUnder_eq]

/-- `r0Approx α` is strictly decreasing on `(0, ∞)` for every `α > 0`. -/
theorem strictAntiOn_r0Approx {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (r0Approx α) (Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [r0Approx_eq_pareto_laplace hs₁, r0Approx_eq_pareto_laplace hs₂]
  have hint1 : IntegrableOn (fun w : ℝ ↦ Real.exp (-(s₁ * w)) * paretoPDFReal 1 α w)
      (Ioi (1 : ℝ)) :=
    (integrableOn_paretoPDFReal_Ioi hα).bdd_mul (c := 1) (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun w hw ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hs₁.out.le (zero_le_one.trans hw.le)))))
  have hint2 : IntegrableOn (fun w : ℝ ↦ Real.exp (-(s₂ * w)) * paretoPDFReal 1 α w)
      (Ioi (1 : ℝ)) :=
    (integrableOn_paretoPDFReal_Ioi hα).bdd_mul (c := 1) (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun w hw ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hs₂.out.le (zero_le_one.trans hw.le)))))
  have hpos : 0 < ∫ w in Ioi (1 : ℝ),
      (Real.exp (-(s₁ * w)) - Real.exp (-(s₂ * w))) * paretoPDFReal 1 α w := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (1 : ℝ) ⊆ Function.support
          (fun w ↦ (Real.exp (-(s₁ * w)) - Real.exp (-(s₂ * w))) * paretoPDFReal 1 α w) := by
        intro w hw; rw [Function.mem_support]
        have hw0 : 0 < w := zero_lt_one.trans hw
        have hexp_lt : Real.exp (-(s₂ * w)) < Real.exp (-(s₁ * w)) :=
          Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hlt hw0))
        exact mul_ne_zero (by linarith) (paretoPDFReal_pos zero_lt_one hα hw.out.le).ne'
      calc (0 : ℝ≥0∞) < volume (Ioi (1 : ℝ)) := by simp
        _ ≤ volume (Function.support _ ∩ Ioi (1 : ℝ)) :=
          measure_mono (Set.subset_inter hsub Subset.rfl)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun w hw ↦ ?_)
      have hw0 : 0 ≤ w := zero_le_one.trans hw.le
      refine mul_nonneg ?_ (paretoPDFReal_nonneg zero_le_one hα.le w)
      have hle : Real.exp (-(s₂ * w)) ≤ Real.exp (-(s₁ * w)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hlt.le hw0))
      linarith
    · have heq : EqOn
          (fun w ↦ (Real.exp (-(s₁ * w)) - Real.exp (-(s₂ * w))) * paretoPDFReal 1 α w)
          (fun w ↦ Real.exp (-(s₁ * w)) * paretoPDFReal 1 α w -
            Real.exp (-(s₂ * w)) * paretoPDFReal 1 α w)
          (Ioi (1 : ℝ)) := fun w _ ↦ by ring
      exact (hint1.sub hint2).congr_fun heq.symm measurableSet_Ioi
  have heq_sub : ∫ w in Ioi (1 : ℝ),
      (Real.exp (-(s₁ * w)) * paretoPDFReal 1 α w -
        Real.exp (-(s₂ * w)) * paretoPDFReal 1 α w) =
      ∫ w in Ioi (1 : ℝ),
        (Real.exp (-(s₁ * w)) - Real.exp (-(s₂ * w))) * paretoPDFReal 1 α w :=
    setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring
  rw [← heq_sub, integral_sub hint1 hint2] at hpos
  linarith

/-- Non-self-averaging of `r_0` (`\label{r0-computation-rep4}`, eq. `(S24)`): `r0Approx α`
takes strictly distinct values at distinct positive realizations of the limiting `α`-stable
total weight `𝒮`, so the limiting distribution of `r_0` does not concentrate on a constant. -/
theorem r0Approx_non_self_averaging {α : ℝ} (hα : 0 < α) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hne : s₁ ≠ s₂) :
    r0Approx α s₁ ≠ r0Approx α s₂ :=
  (strictAntiOn_r0Approx hα).injOn.ne hs₁ hs₂ hne

/-! ### 2. Rescaled Pareto Order Statistics and Gamma-Jump Series -/

/-- Joint density of the top `K` rescaled Pareto order statistics `(y_0, ..., y_{K-1})`
with `y_k = δ_n w_{(k)}` on the ordered positive cone `y_0 > y_1 > ... > y_{K-1} ≥ δ_n`
(`\label{conv-sum-Pareto-order-statistics}`, eqs. `(S29)`–`(S31)`). -/
@[expose] noncomputable def paretoOrderStatJointDensity (n K : ℕ) (α : ℝ) (y : ℕ → ℝ) : ℝ :=
  if 0 < K ∧ msmScale n α ≤ y (K - 1) then
    (∏ k ∈ Finset.range K, (((n : ℝ) - (k : ℝ)) / (n : ℝ))) *
      (∏ k ∈ Finset.range K, α * (y k) ^ (-(α + 1))) *
      (1 - (y (K - 1)) ^ (-α) / (n : ℝ)) ^ (n - K)
  else 0

theorem paretoOrderStatJointDensity_def (n K : ℕ) (α : ℝ) (y : ℕ → ℝ) :
    paretoOrderStatJointDensity n K α y =
      if 0 < K ∧ msmScale n α ≤ y (K - 1) then
        (∏ k ∈ Finset.range K, (((n : ℝ) - (k : ℝ)) / (n : ℝ))) *
          (∏ k ∈ Finset.range K, α * (y k) ^ (-(α + 1))) *
          (1 - (y (K - 1)) ^ (-α) / (n : ℝ)) ^ (n - K)
      else 0 := rfl

private lemma tendsto_one_sub_div_nat_pow (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c))) := by
  have hbase : Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
  have hn_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((1 - c / (n : ℝ)) - 1)) atTop (𝓝 (-c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']; ring
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - c / (n : ℝ))) atTop (𝓝 (-c)) := by
    have hlow : Tendsto (fun n : ℕ ↦
        (n : ℝ) * ((1 - c / (n : ℝ)) - 1) * (1 - c / (n : ℝ))⁻¹) atTop (𝓝 (-c)) := by
      simpa using hn_sub.mul (hbase.inv₀ one_ne_zero)
    have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 - c / (n : ℝ) :=
      hbase.eventually (Ioi_mem_nhds zero_lt_one)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hn_sub ?_ ?_
    · filter_upwards [hev_pos] with n hpos
      have h1 := Real.one_sub_inv_le_log_of_pos hpos
      have hid : 1 - (1 - c / (n : ℝ))⁻¹ =
          ((1 - c / (n : ℝ)) - 1) * (1 - c / (n : ℝ))⁻¹ := by
        field_simp [hpos.ne']
      rw [hid] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      linarith
    · filter_upwards [hev_pos] with n hpos
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (Nat.cast_nonneg n)
  refine ((Real.continuous_exp.tendsto (-c)).comp hlog).congr' ?_
  filter_upwards [hbase.eventually (Ioi_mem_nhds zero_lt_one)] with n hpos
  dsimp only [Function.comp_apply]
  rw [mul_comm (n : ℝ) (Real.log (1 - c / (n : ℝ))), Real.exp_mul, Real.exp_log hpos,
    Real.rpow_natCast]

private lemma tendsto_finset_range_prod {K : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ k ∈ Finset.range K, Tendsto (fun n ↦ f n k) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range K, f n k) atTop (𝓝 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.prod_range_succ]
    have h1 := ih fun k hk ↦
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have h2 := hf K (Finset.self_mem_range_succ K)
    simpa using h1.mul h2

/-- Convergence of the joint density of the top-`K` rescaled Pareto order statistics
`y_k^{(n)} = δ_n w_{(k)}` to the joint density of `(Γ_1^{-1/α}, ..., Γ_K^{-1/α})`
(`\label{conv-sum-Pareto-order-statistics}`, eqs. `(S29)`–`(S31)`). -/
theorem tendsto_paretoOrderStatJointDensity {K : ℕ} (hK : 0 < K) {α : ℝ} (hα : 0 < α)
    {y : ℕ → ℝ} (hy_pos : ∀ k < K, 0 < y k) :
    Tendsto (fun n : ℕ ↦ paretoOrderStatJointDensity n K α y) atTop
      (𝓝 ((∏ k ∈ Finset.range K, α * (y k) ^ (-(α + 1))) *
        Real.exp (-((y (K - 1)) ^ (-α))))) := by
  have hyK : 0 < y (K - 1) := hy_pos (K - 1) (Nat.sub_lt hK zero_lt_one)
  have hm_lim : Tendsto (fun n : ℕ ↦ msmScale n α) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
    simpa [msmScale_def] using hpow
  have hpref : Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range K, (((n : ℝ) - (k : ℝ)) / (n : ℝ)))
      atTop (𝓝 1) := by
    refine tendsto_finset_range_prod fun k _ ↦ ?_
    have hsub1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub1
    refine hsub1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  let c := (y (K - 1)) ^ (-α)
  have htail : Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ (n - K)) atTop (𝓝 (Real.exp (-c))) := by
    have hbase : Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
    have hpowK : Tendsto (fun n : ℕ ↦ ((1 - c / (n : ℝ)) ^ K)⁻¹) atTop (𝓝 1) := by
      simpa using (hbase.pow K).inv₀ (by norm_num : (1 : ℝ) ^ K ≠ 0)
    have hlim_mul : Tendsto
        (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ n * ((1 - c / (n : ℝ)) ^ K)⁻¹)
        atTop (𝓝 (Real.exp (-c))) := by
      simpa using (tendsto_one_sub_div_nat_pow c).mul hpowK
    refine hlim_mul.congr' ?_
    filter_upwards [eventually_ge_atTop K, hbase.eventually (Ioi_mem_nhds zero_lt_one)]
      with n hnK hpos
    have hpow_ne : (1 - c / (n : ℝ)) ^ K ≠ 0 := pow_ne_zero K hpos.ne'
    have hsplit : n = (n - K) + K := (Nat.sub_add_cancel hnK).symm
    conv_lhs => lhs; arg 2; rw [hsplit]
    rw [pow_add, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
  have hprod_all :=
    (hpref.mul (tendsto_const_nhds (x := ∏ k ∈ Finset.range K, α * (y k) ^ (-(α + 1))))).mul htail
  rw [one_mul] at hprod_all
  refine hprod_all.congr' ?_
  filter_upwards [hm_lim.eventually (Iic_mem_nhds hyK)] with n hn
  rw [paretoOrderStatJointDensity_def]
  simp only [hK, hn, and_self, ↓reduceIte, c]

/-- Almost-sure summability of the Poisson–Dirichlet / Gamma-jump series
`∑_{j ≥ 1} Γ_j^{-1/α}` for `0 < α < 1`, where `Γ_j = ∑_{i=1}^j E_i` are partial sums of
i.i.d. unit-rate exponential random variables (`\label{conv-sum-Pareto-order-statistics}`,
eq. `(S30)`). -/
theorem gammaJumpSeries_ae_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on E))
    (hlaw : ∀ i, Measure.map (E i) P = expMeasure 1)
    (hmeas : ∀ i, AEMeasurable (E i) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ ω ∂P, Summable (fun j : ℕ ↦ (∑ i ∈ Finset.range (j + 1), E i ω) ^ (-(1 / α))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint0 : Integrable (E 0) P := by
    change Integrable (id ∘ E 0) P
    rw [← integrable_map_measure aestronglyMeasurable_id (hmeas 0), hlaw 0]
    exact (TauCeti.Probability.memLp_id_expMeasure zero_lt_one).integrable one_le_two
  have hmean0 : P[E 0] = 1 := by
    change ∫ ω, id (E 0 ω) ∂P = 1
    rw [← integral_map (hmeas 0) aestronglyMeasurable_id, hlaw 0]
    simpa only [id_eq] using
      (TauCeti.Probability.integral_id_expMeasure zero_lt_one).trans inv_one
  have hident : ∀ i, IdentDistrib (E i) (E 0) P P := fun i ↦
    ⟨hmeas i, hmeas 0, by rw [hlaw i, hlaw 0]⟩
  have hslln := ProbabilityTheory.strong_law_ae E hint0 hindep hident
  rw [hmean0] at hslln
  filter_upwards [hslln] with ω hω
  have hev : ∀ᶠ j : ℕ in atTop,
      (1 / 2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (j + 1), E i ω :=
    (hω.comp (tendsto_add_atTop_nat 1)).eventually (Ici_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  have hdom_base :
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (1 / α) * ((j + N + 1 : ℕ) : ℝ) ^ (-(1 / α))) := by
    have hsum_nat : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (1 / α))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr ((one_lt_div hα0).mpr hα1)
    have hinj : Function.Injective (fun j : ℕ ↦ j + N + 1) := by
      intro a b h; dsimp only at h; omega
    have hsum_shift : Summable (fun j : ℕ ↦ (((j + N + 1 : ℕ) : ℝ) ^ (1 / α))⁻¹) :=
      hsum_nat.comp_injective hinj
    refine (Summable.mul_left ((2 : ℝ) ^ (1 / α)) hsum_shift).congr fun j ↦ ?_
    rw [← Real.rpow_neg (Nat.cast_nonneg _)]
  refine Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg ?_ _) (fun j ↦ ?_) hdom_base
  · by_cases hsum_nn : 0 ≤ ∑ i ∈ Finset.range (j + N + 1), E i ω
    · exact hsum_nn
    · exfalso
      have hge := hN (j + N) (Nat.le_add_left N j)
      have hpos_m : (0 : ℝ) < ((j + N + 1 : ℕ) : ℝ) := by positivity
      rw [inv_mul_eq_div, le_div_iff₀ hpos_m] at hge
      linarith
  · have hge := hN (j + N) (Nat.le_add_left N j)
    have hpos_m : (0 : ℝ) < ((j + N + 1 : ℕ) : ℝ) := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hpos_m] at hge
    have hlow : ((j + N + 1 : ℕ) : ℝ) / 2 ≤ ∑ i ∈ Finset.range (j + N + 1), E i ω := by linarith
    have hlow_pos : 0 < ((j + N + 1 : ℕ) : ℝ) / 2 := by positivity
    calc (∑ i ∈ Finset.range (j + N + 1), E i ω) ^ (-(1 / α))
        ≤ (((j + N + 1 : ℕ) : ℝ) / 2) ^ (-(1 / α)) :=
          Real.rpow_le_rpow_of_nonpos hlow_pos hlow (neg_nonpos.mpr (one_div_pos.mpr hα0).le)
      _ = (2 : ℝ) ^ (1 / α) * ((j + N + 1 : ℕ) : ℝ) ^ (-(1 / α)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
            Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity), inv_inv, mul_comm]

/-- Specialization of `gammaJumpSeries_ae_summable` to the canonical product measure
`Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`. -/
theorem gammaJumpSeries_ae_summable_infinitePi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ E : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ expMeasure 1),
      Summable (fun j : ℕ ↦ (∑ i ∈ Finset.range (j + 1), E i) ^ (-(1 / α))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact gammaJumpSeries_ae_summable
    (fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun hij)
    (fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) i)
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
    hα0 hα1

end Papers.arxiv_2603_13159
