module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CatalanConstant
public import Papers.arxiv_2602_14314.Foundations

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Non-Gauss `₃F₂(1)` Hypergeometric Evaluations

This module proves under standard Lean axioms every non-Gauss `${}_3F_2(a, b, 1; c, d \mid 1)`
series evaluation needed across the classical motivating identities and multiparameter
specializations of John M. Campbell's paper (`arXiv:2602.14314v1`), reusing Catalan's constant
`Real.catalanConstant` from `PaperLib.Analysis.SpecialFunctions.CatalanConstant`:

* `hasSum_catalan_hypergeom`: `${}_3F_2(1/2, 1, 1; 3/2, 3/2 \mid 1) = 2 G`.
* `hasSum_basel_hypergeom`: `${}_3F_2(1, 1, 1; 2, 2 \mid 1) = \pi^2 / 6`.
* `hasSum_odd_basel_hypergeom`: `${}_3F_2(1/2, 1/2, 1; 3/2, 3/2 \mid 1) = \pi^2 / 8`.
* `hasSum_ramanujan_quarter_hypergeom`: `${}_3F_2(1/2, 1/2, 1; 2, 2 \mid 1) = 16 / \pi - 4`.
* `hasSum_log_two_hypergeom`: `${}_3F_2(1/2, 1, 1; 3/2, 2 \mid 1) = 2 \log 2`.
* `hasSum_fabry_guillera_hypergeom`: `${}_3F_2(1, 1, 1; 3/2, 2 \mid 1) = \pi^2 / 4`.
* `hasSum_watson_quarter_hypergeom`:
  `${}_3F_2(3/4, 1, 1; 3/2, 3/2 \mid 1) = \Gamma(1/4)^4 / (16 \pi)`.

## Main declarations

* `Papers.arxiv_2602_14314.hasSum_catalan_hypergeom`,
  `Papers.arxiv_2602_14314.hasSum_basel_hypergeom`,
  `Papers.arxiv_2602_14314.hasSum_odd_basel_hypergeom`,
  `Papers.arxiv_2602_14314.hasSum_ramanujan_quarter_hypergeom`,
  `Papers.arxiv_2602_14314.hasSum_log_two_hypergeom`,
  `Papers.arxiv_2602_14314.hasSum_fabry_guillera_hypergeom`,
  `Papers.arxiv_2602_14314.hasSum_watson_quarter_hypergeom`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{subRamanujan}`: `hasSum_ramanujan_quarter_hypergeom`.
  - `\label{subFabryGuillera}`: `hasSum_odd_basel_hypergeom`, `hasSum_fabry_guillera_hypergeom`.
  - `\label{subApery}`, `\label{sectionZeilberger}`: `hasSum_basel_hypergeom`.
  - `\label{subquarter}`, `\label{inputfor27}`:
    `hasSum_catalan_hypergeom`, `hasSum_log_two_hypergeom`, `hasSum_watson_quarter_hypergeom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat Topology

section CatalanAndNonGauss3F2

private lemma ordinaryHypergeometric_half_half_three_halves_sq {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (u ^ 2) = Real.arcsin u := by
  let R : ℝ := (u + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  let g : ℕ → ℝ → ℝ := fun k w ↦
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) k * w ^ (2 * k + 1)
  let g' : ℕ → ℝ → ℝ := fun k w ↦
    (pochhammer (1 / 2 : ℝ) k / (k ! : ℝ)) * w ^ (2 * k)
  let bnd : ℕ → ℝ := fun k ↦
    ‖ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 : ℝ) (1 : ℝ) k‖ * (R ^ 2) ^ k
  have hbnd_sum : Summable bnd := by
    have hRsq : R ^ 2 < 1 := pow_lt_one₀ hR0.le hR1 two_ne_zero
    have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (1 : ℝ)
    have hmem : (R ^ 2 : ℝ) ∈
        Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (1 : ℝ)).radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg R)]
        exact ENNReal.ofReal_lt_one.mpr hRsq)
    refine ((ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 : ℝ) (1 : ℝ)).summable_norm_apply
      hmem).congr fun k ↦ ?_
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
      Real.norm_eq_abs (R ^ 2), abs_of_nonneg (sq_nonneg R)]
  have hcoeff_eq : ∀ k : ℕ,
      (2 * (k : ℝ) + 1) *
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) k =
        pochhammer (1 / 2 : ℝ) k / (k ! : ℝ) := fun k ↦ by
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hdiv := pochhammer_half_div_three_halves (K := ℝ) k
    simp only [ordinaryHypergeometricCoefficient, ← pochhammer_def]
    calc
      (2 * (k : ℝ) + 1) *
          ((k ! : ℝ)⁻¹ * pochhammer (1 / 2 : ℝ) k * pochhammer (1 / 2 : ℝ) k *
            (pochhammer (3 / 2 : ℝ) k)⁻¹)
          = (2 * (k : ℝ) + 1) * (pochhammer (1 / 2 : ℝ) k / pochhammer (3 / 2 : ℝ) k) *
              (pochhammer (1 / 2 : ℝ) k / (k ! : ℝ)) := by ring
      _ = pochhammer (1 / 2 : ℝ) k / (k ! : ℝ) := by rw [hdiv]; field_simp [h2k1]
  have hg_deriv : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℝ) R, HasDerivAt (g k) (g' k w) w := by
    intro k w _
    have hd := (hasDerivAt_pow (2 * k + 1) w).const_mul
      (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) k)
    refine hd.congr_deriv ?_
    dsimp only [g']
    rw [Nat.add_sub_cancel, ← hcoeff_eq k]
    push_cast
    ring
  have hg_bound : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℝ) R, ‖g' k w‖ ≤ bnd k := by
    intro k w hw
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    dsimp only [g', bnd]
    have hcoeff1 : pochhammer (1 / 2 : ℝ) k / (k ! : ℝ) =
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 : ℝ) (1 : ℝ) k := by
      simp only [ordinaryHypergeometricCoefficient, pochhammer_def, ascPochhammer_eval_one]
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      field_simp [hkf]
    rw [hcoeff1, norm_mul, norm_pow, pow_mul, Real.norm_eq_abs w]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact pow_le_pow_left₀ (by positivity)
      (sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hR0]; exact hw.le)) k
  have hg0 : Summable (fun k : ℕ ↦ g k 0) :=
    summable_of_ne_finset_zero (s := ∅) fun k _ ↦ by simp [g]
  have htsum_eq : ∀ w ∈ Metric.ball (0 : ℝ) R,
      (∑' k : ℕ, g k w) =
        w * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (w ^ 2) := by
    intro w hw
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    have hw2 : ‖w ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_lt_one₀ (abs_nonneg w) (hw.trans hR1) two_ne_zero
    have hs := (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) hw2).mul_left w
    refine (tsum_congr fun k ↦ ?_).trans hs.tsum_eq
    dsimp only [g]
    rw [pow_succ, pow_mul]
    ring
  have hderiv_diff : ∀ w ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt (fun y : ℝ ↦ (∑' k : ℕ, g k y) - Real.arcsin y) 0 w := by
    intro w hw
    have hwR : w ∈ Metric.ball (0 : ℝ) R := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw.1]
      dsimp only [R]; linarith [hw.2]
    have hd_sum := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) (y₀ := 0)
      hbnd_sum Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected hg_deriv hg_bound
      (Metric.mem_ball_self hR0) hg0 hwR
    have hw1 : w < 1 := hw.2.trans hu1
    have hw2_abs : |w ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg w)]
      exact pow_lt_one₀ hw.1.le hw1 two_ne_zero
    have hbinom : HasSum (fun k : ℕ ↦ g' k w) ((1 - w ^ 2) ^ (-1 / 2 : ℝ)) := by
      have hy_ball : -(w ^ 2) ∈ Metric.eball (0 : ℝ) 1 := by
        rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
        exact ENNReal.ofReal_lt_one.mpr hw2_abs
      have hb := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℝ))).hasSum hy_ball
      rw [zero_add, ← sub_eq_add_neg] at hb
      refine hb.congr_fun fun k ↦ ?_
      simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, g']
      have hrc : (-1 : ℝ) ^ k * Ring.choose (-1 / 2 : ℝ) k =
          pochhammer (1 / 2 : ℝ) k / (k ! : ℝ) := by
        induction k with
        | zero => simp
        | succ m ihm =>
          have hprev : (-1 : ℝ) ^ m * Ring.choose (-1 / 2 : ℝ) m * (m ! : ℝ) =
              pochhammer (1 / 2 : ℝ) m :=
            (eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)).mp ihm
          have hch : ((m + 1 : ℕ) : ℝ) * Ring.choose (-1 / 2 : ℝ) (m + 1) =
              Ring.choose (-1 / 2 : ℝ) m * (-1 / 2 - m) := by
            simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
              Ring.choose_one_right, nsmul_eq_mul] using
              Ring.choose_smul_choose (-1 / 2 : ℝ) (Nat.le_add_right m 1)
          rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
            pochhammer_succ, Nat.factorial_succ, Nat.cast_mul]
          linear_combination (-1 : ℝ) ^ m * (m ! : ℝ) * (-hch) +
            ((1 / 2 : ℝ) + m) * hprev
      rw [neg_eq_neg_one_mul (w ^ 2), mul_pow, ← mul_assoc,
        mul_comm (Ring.choose (-1 / 2 : ℝ) k), hrc, pow_mul]
    have hval_sum : (∑' k : ℕ, g' k w) = 1 / Real.sqrt (1 - w ^ 2) := by
      rw [hbinom.tsum_eq, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by nlinarith [hw.1, hw1] : 0 ≤ 1 - w ^ 2), ← Real.sqrt_eq_rpow, one_div]
    have hd_arcsin := Real.hasDerivAt_arcsin (by linarith [hw.1]) hw1.ne
    have hsub_d := hd_sum.sub hd_arcsin
    rw [hval_sum, sub_self] at hsub_d
    exact hsub_d
  have hcont_diff : ContinuousOn
      (fun y : ℝ ↦ (∑' k : ℕ, g k y) - Real.arcsin y) (Set.Icc 0 u) := by
    refine ContinuousOn.sub ?_ Real.continuous_arcsin.continuousOn
    refine ContinuousOn.congr (f := fun y ↦
        y * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (y ^ 2)) ?_
      fun y hy ↦ htsum_eq y (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
        dsimp only [R]; linarith [hy.2])
    refine continuousOn_id.mul ?_
    have hmaps : Set.MapsTo (fun y : ℝ ↦ y ^ 2) (Set.Icc 0 u) (Metric.ball 0 1) := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg y)]
      exact pow_lt_one₀ hy.1 (hy.2.trans_lt hu1) two_ne_zero
    exact ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ
      (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ)).continuousOn.comp
      (continuous_pow 2).continuousOn hmaps)
  have huR : u ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu0]
    dsimp only [R]; linarith
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · have h_mvt := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ (∑' k : ℕ, g k y) - Real.arcsin y)
      0 hu_pos hcont_diff hderiv_diff
    obtain ⟨c, _, hc⟩ := h_mvt
    have hdiff0 : (∑' k : ℕ, g k u) - Real.arcsin u - ((∑' k : ℕ, g k 0) - Real.arcsin 0) = 0 := by
      have h0 : ((∑' k : ℕ, g k u) - Real.arcsin u -
          ((∑' k : ℕ, g k 0) - Real.arcsin 0)) / (u - 0) = 0 := hc.symm
      exact (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hu_pos.ne')
    simp only [g, zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, Real.arcsin_zero,
      sub_zero] at hdiff0
    rw [← htsum_eq u huR]
    linear_combination hdiff0

private lemma ordinaryHypergeometric_one_one_three_halves_ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) s =
      Real.arcsin (Real.sqrt s) / (Real.sqrt s * Real.sqrt (1 - s)) := by
  have hs_abs : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
  have heul_tr := Real.ordinaryHypergeometric_euler_transform (1 : ℝ) (1 : ℝ) (c := 3 / 2)
    (x := s) (fun n ↦ by positivity) hs_abs
  rw [show (3 / 2 : ℝ) - 1 - 1 = -1 / 2 by norm_num,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at heul_tr
  have hsq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.1.le
  have h_arcsin := ordinaryHypergeometric_half_half_three_halves_sq
    (Real.sqrt_nonneg s) ((Real.sqrt_lt_sqrt hs.1.le hs.2).trans_eq Real.sqrt_one)
  rw [hsq] at h_arcsin
  have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
  have hs1 : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hs.2])).ne'
  have hF : ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) s =
      Real.arcsin (Real.sqrt s) / Real.sqrt s :=
    (eq_div_iff hss).mpr (by rw [mul_comm]; exact h_arcsin)
  rw [heul_tr, hF, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (by linarith [hs.2] : 0 ≤ 1 - s), ← Real.sqrt_eq_rpow]
  field_simp [hss, hs1]

private lemma hasSum_beta_power_series_of_nonneg
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {c : ℕ → ℝ} (hc_nn : ∀ n : ℕ, 0 ≤ c n)
    (hc_beta : Summable (fun n : ℕ ↦ ProbabilityTheory.beta (a + n) q * c n))
    {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (t ^ n * (t ^ (a - 1) * (1 - t) ^ (q - 1))) * c n) (f t)) :
    HasSum (fun n : ℕ ↦ ProbabilityTheory.beta (a + n) q * c n)
      (∫ t : ℝ in (0 : ℝ)..1, f t) := by
  let w : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 - t) ^ (q - 1)
  let F : ℕ → ℝ → ℝ := fun n t ↦ (t ^ n * w t) * c n
  have h_ae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [MeasureTheory.ae_iff.mpr
      (show MeasureTheory.volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hF_eq : ∀ n : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      F n t = (t ^ (a + (n : ℝ) - 1) * (1 - t) ^ (q - 1)) * c n := fun n t ⟨ht0, _⟩ ↦ by
    dsimp only [F, w]
    rw [← Real.rpow_natCast t n, ← mul_assoc, ← Real.rpow_add ht0,
      show (n : ℝ) + (a - 1) = a + (n : ℝ) - 1 by ring]
  have hF_int : ∀ n : ℕ, Integrable (F n) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    intro n
    have hint_pow : IntervalIntegrable
        (fun t : ℝ ↦ (t ^ (a + (n : ℝ) - 1) * (1 - t) ^ (q - 1)) * c n)
        MeasureTheory.volume 0 1 :=
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by positivity) hq
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).mul_const (c n)
    have hIoc : Integrable
        (fun t : ℝ ↦ (t ^ (a + (n : ℝ) - 1) * (1 - t) ^ (q - 1)) * c n)
        (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_pow
    refine hIoc.congr ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_ae] with t ht hmem
    exact (hF_eq n t (ht hmem)).symm
  have hF_integral : ∀ n : ℕ,
      (∫ t : ℝ in Set.Ioc 0 1, F n t) = ProbabilityTheory.beta (a + n) q * c n := by
    intro n
    have hcongr : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)),
        F n t = (t ^ (a + (n : ℝ) - 1) * (1 - t) ^ (q - 1)) * c n := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [h_ae] with t ht hmem
      exact hF_eq n t (ht hmem)
    rw [setIntegral_congr_ae measurableSet_Ioc (by
      rw [← MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact hcongr),
      integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hq]
  have hF_norm : ∀ n : ℕ,
      (∫ t : ℝ in Set.Ioc 0 1, ‖F n t‖) = ProbabilityTheory.beta (a + n) q * c n := by
    intro n
    have hnn : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)), ‖F n t‖ = F n t := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [h_ae] with t ht hmem
      have ⟨ht0, ht1⟩ := ht hmem
      have h0 : 0 ≤ F n t := by
        dsimp only [F, w]
        exact mul_nonneg (mul_nonneg (pow_nonneg ht0.le n)
          (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (by linarith) _))) (hc_nn n)
      exact Real.norm_of_nonneg h0
    rw [integral_congr_ae hnn, hF_integral n]
  have hF_sum_norm : Summable (fun n : ℕ ↦ ∫ t : ℝ in Set.Ioc 0 1, ‖F n t‖) := by
    simpa only [hF_norm] using hc_beta
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
  have hsum_ae : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)),
      (∑' n : ℕ, F n t) = f t := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_ae] with t ht hmem
    exact (hf t (ht hmem)).tsum_eq
  rw [integral_congr_ae hsum_ae, ← intervalIntegral.integral_of_le zero_le_one] at hsum
  exact hsum.congr_fun fun n ↦ (hF_integral n).symm

private lemma ordinaryHypergeometricCoefficient_one_one_three_halves_nonneg (k : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) k := by
  simp only [ordinaryHypergeometricCoefficient, ← pochhammer_def]
  have hp1 : (0 : ℝ) ≤ pochhammer (1 : ℝ) k := (pochhammer_pos zero_lt_one k).le
  have hp32 : (0 : ℝ) ≤ pochhammer (3 / 2 : ℝ) k := (pochhammer_pos (by norm_num) k).le
  positivity

/-- Classical hypergeometric evaluation `${}_3F_2(1/2, 1, 1; 3/2, 3/2 \mid 1) = 2 G`:
`HasSum (fun k ↦ pochhammer (1/2) k * pochhammer 1 k / (pochhammer (3/2) k * pochhammer (3/2) k))`
`(2 * catalanConstant)`. -/
theorem hasSum_catalan_hypergeom :
    HasSum (fun k : ℕ ↦
      pochhammer (1 / 2 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (3 / 2 : ℝ) k))
      (2 * Real.catalanConstant) := by
  have hterm : ∀ k : ℕ,
      pochhammer (1 / 2 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (3 / 2 : ℝ) k) =
      (pochhammer (1 / 2 : ℝ) k / pochhammer (3 / 2 : ℝ) k) *
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) k := fun k ↦ by
    simp only [pochhammer_def, ascPochhammer_eval_one, ordinaryHypergeometricCoefficient]
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hkf]
  have hcoeff : ∀ k : ℕ,
      ProbabilityTheory.beta (1 / 2 + (k : ℝ)) 1 *
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) k =
      2 * (pochhammer (1 / 2 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (3 / 2 : ℝ) k)) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / 2 + k := by positivity
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [ProbabilityTheory.beta_one_right hk_pos, hterm k, pochhammer_half_div_three_halves]
    field_simp [hk_pos.ne', h2k1]
    ring
  have hc_beta : Summable (fun k : ℕ ↦
      ProbabilityTheory.beta (1 / 2 + (k : ℝ)) 1 *
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) k) := by
    simpa only [hcoeff] using ((summable_abs_pochhammer_ratio (a := 1 / 2) (b := 1)
      (u := 3 / 2) (v := 3 / 2) (fun k ↦ by positivity) (fun k ↦ by positivity)
      (by norm_num)).of_abs).mul_left 2
  let f : ℝ → ℝ := fun s ↦ s ^ (-1 / 2 : ℝ) *
    ordinaryHypergeometric (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) s
  have hbeta := hasSum_beta_power_series_of_nonneg (a := 1 / 2) (q := 1) (by norm_num) zero_lt_one
    ordinaryHypergeometricCoefficient_one_one_three_halves_nonneg hc_beta (f := f) fun s hs ↦ by
      have hs_abs : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
      refine ((hasSum_ordinaryHypergeometric (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) hs_abs).mul_left
        (s ^ (-1 / 2 : ℝ))).congr_fun fun k ↦ ?_
      simp only [sub_self, Real.rpow_zero, mul_one,
        show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
      ring
  have hf_ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      f s = Real.arcsin (Real.sqrt s) / (s * Real.sqrt (1 - s)) := by
    intro s hs
    dsimp only [f]
    rw [ordinaryHypergeometric_one_one_three_halves_ioo hs,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]
    have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
    have hs1 : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hs.2])).ne'
    calc
      (Real.sqrt s)⁻¹ * (Real.arcsin (Real.sqrt s) / (Real.sqrt s * Real.sqrt (1 - s)))
          = Real.arcsin (Real.sqrt s) / ((Real.sqrt s * Real.sqrt s) * Real.sqrt (1 - s)) := by
            field_simp [hss, hs1]
      _ = Real.arcsin (Real.sqrt s) / (s * Real.sqrt (1 - s)) := by
            rw [Real.mul_self_sqrt hs.1.le]
  let phi : ℝ → ℝ := fun t ↦ 4 * t ^ 2 / (1 + t ^ 2) ^ 2
  let phi' : ℝ → ℝ := fun t ↦ 8 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 3
  have hphi_cont : ContinuousOn phi (Set.uIcc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ _ ↦ by positivity
  have hphi_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt phi (phi' t) t := by
    intro t _
    have hden : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (4 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul 4
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2)
        (2 * (1 + t ^ 2) * (2 * t)) t := by
      have h_in := ((hasDerivAt_pow 2 t).const_add 1).fun_pow 2
      simpa [mul_assoc, mul_comm, mul_left_comm] using h_in
    refine (hd1.div hd2 hden).congr_deriv ?_
    dsimp only [phi']
    field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
    ring
  have hphi'_nn : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ phi' t := by
    intro t ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    dsimp only [phi']
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ht0 : 0 ≤ t := ht.1.le
    positivity
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hphi_cont hphi_deriv
    hphi'_nn (g := f)
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hphi1 : phi 1 = 1 := by norm_num [phi]
  rw [hphi0, hphi1] at hsub
  have hsub_ae : (∫ t : ℝ in (0 : ℝ)..1, phi' t • (f ∘ phi) t) =
      4 * ∫ t : ℝ in (0 : ℝ)..1, Real.arctan t / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]
      filter_upwards [MeasureTheory.ae_iff.mpr
        (show MeasureTheory.volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
      exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    filter_upwards [hae] with t ht hmem
    obtain ⟨ht0, ht1⟩ := ht hmem
    have hden_pos : 0 < 1 + t ^ 2 := by positivity
    have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht1]
    have hphi_mem : phi t ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by dsimp only [phi]; positivity, ?_⟩
      dsimp only [phi]
      rw [div_lt_one (by positivity)]
      have : 0 < (1 - t ^ 2) ^ 2 := sq_pos_of_pos h1t_pos
      nlinarith
    simp only [Function.comp_apply, smul_eq_mul, hf_ioo (phi t) hphi_mem]
    have hsqrt_phi : Real.sqrt (phi t) = 2 * t / (1 + t ^ 2) := by
      have hsq_eq : phi t = (2 * t / (1 + t ^ 2)) ^ 2 := by
        dsimp only [phi]
        rw [div_pow]
        congr 1
        ring
      rw [hsq_eq, Real.sqrt_sq (by positivity)]
    have hsqrt_1phi : Real.sqrt (1 - phi t) = (1 - t ^ 2) / (1 + t ^ 2) := by
      have h1_eq : 1 - phi t = ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 := by
        dsimp only [phi]; field_simp [hden_pos.ne']; ring
      rw [h1_eq, Real.sqrt_sq (by positivity)]
    have harcsin_phi : Real.arcsin (2 * t / (1 + t ^ 2)) = 2 * Real.arctan t := by
      have hat_lt : Real.arctan t < Real.pi / 4 := by
        rw [← Real.arctan_one]; exact Real.arctan_lt_arctan_iff.mpr ht1
      have hat_pos : 0 < Real.arctan t := Real.arctan_pos.mpr ht0
      refine Real.arcsin_eq_of_sin_eq ?_ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hs_sq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
        Real.mul_self_sqrt hden_pos.le
      calc
        2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
            = 2 * t / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
        _ = 2 * t / (1 + t ^ 2) := by rw [hs_sq]
    rw [hsqrt_phi, hsqrt_1phi, harcsin_phi]
    dsimp only [phi, phi']
    calc
      8 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 3 *
          (2 * Real.arctan t / (4 * t ^ 2 / (1 + t ^ 2) ^ 2 * ((1 - t ^ 2) / (1 + t ^ 2))))
          = 8 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 3 *
              (2 * Real.arctan t * (1 + t ^ 2) ^ 3 / (4 * t ^ 2 * (1 - t ^ 2))) := by
            congr 1; field_simp
      _ = 4 * (Real.arctan t / t) := by
            field_simp [ht0.ne', hden_pos.ne', h1t_pos.ne']; ring
  have hint_val : (∫ s : ℝ in (0 : ℝ)..1, f s) = 4 * Real.catalanConstant := by
    rw [← hsub, hsub_ae, Real.integral_arctan_div_self]
  rw [hint_val] at hbeta
  have hhalf := hbeta.mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (4 * Real.catalanConstant) = 2 * Real.catalanConstant := by ring
  rw [hval] at hhalf
  refine hhalf.congr_fun fun k ↦ ?_
  rw [hcoeff k]
  ring

/-- Classical hypergeometric evaluation `${}_3F_2(1, 1, 1; 2, 2 \mid 1) = \pi^2 / 6`:
`HasSum (fun k ↦ pochhammer 1 k * pochhammer 1 k / (pochhammer 2 k * pochhammer 2 k)) (π ^ 2 / 6)`.
-/
theorem hasSum_basel_hypergeom :
    HasSum (fun k : ℕ ↦
      pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (2 : ℝ) k * pochhammer (2 : ℝ) k))
      (Real.pi ^ 2 / 6) := by
  have hz : HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  refine hz.congr_fun fun k ↦ ?_
  rw [pochhammer_one_left, pochhammer_two_left, Nat.factorial_succ]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hkf, hk1]

/-- Classical hypergeometric evaluation `${}_3F_2(1/2, 1/2, 1; 3/2, 3/2 \mid 1) = \pi^2 / 8`
(odd-denominator Basel series). -/
theorem hasSum_odd_basel_hypergeom :
    HasSum (fun k : ℕ ↦
      pochhammer (1 / 2 : ℝ) k * pochhammer (1 / 2 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (3 / 2 : ℝ) k))
      (Real.pi ^ 2 / 8) := by
  have hz : HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  have hev : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 8) := by
    have hodd : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2))
        ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6)) := by
      refine (hz.mul_left (1 / 4 : ℝ)).congr_fun fun k ↦ ?_
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      have hrew : ((2 * (k : ℝ) + 1 + 1) ^ 2) = 4 * ((k : ℝ) + 1) ^ 2 := by ring
      rw [hrew]
      field_simp [hk1]
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by
      dsimp only at hab; omega
    have hev_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) :=
      (hz.summable.comp_injective hinj).congr fun k ↦ by
        simp only [Function.comp_apply]
        push_cast
        rfl
    have htot := HasSum.even_add_odd (f := fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2))
      (hev_sum.hasSum.congr_fun fun k ↦ by push_cast; rfl)
      hodd
    have heq := htot.unique hz
    have hval : (∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)) = Real.pi ^ 2 / 8 := by
      linear_combination heq
    exact hval ▸ hev_sum.hasSum
  refine hev.congr_fun fun k ↦ Eq.symm ?_
  have hd := pochhammer_half_div_three_halves (K := ℝ) k
  rw [← div_mul_div_comm, hd, div_mul_div_comm, one_mul, ← sq]

/-- Classical hypergeometric evaluation `${}_3F_2(1/2, 1/2, 1; 2, 2 \mid 1) = 16 / \pi - 4`,
proved in one step by index-shifting Gauss's `${}_2F_1(-1/2, -1/2; 1; 1) = 4 / \pi`. -/
theorem hasSum_ramanujan_quarter_hypergeom :
    HasSum (fun k : ℕ ↦
      pochhammer (1 / 2 : ℝ) k * pochhammer (1 / 2 : ℝ) k /
        (pochhammer (2 : ℝ) k * pochhammer (2 : ℝ) k))
      (16 / Real.pi - 4) := by
  have hg := hasSum_gauss_hypergeom (a := -1 / 2) (b := -1 / 2) (d := 1)
    (fun n ↦ by positivity) (by norm_num)
  have hg_val : Real.Gamma 1 * Real.Gamma (1 - (-1 / 2) - (-1 / 2)) /
      (Real.Gamma (1 - (-1 / 2)) * Real.Gamma (1 - (-1 / 2))) = 4 / Real.pi := by
    rw [show (1 : ℝ) - (-1 / 2) - (-1 / 2) = 2 by norm_num,
      show (1 : ℝ) - (-1 / 2) = 3 / 2 by norm_num, Real.Gamma_one, Real.Gamma_two,
      gamma_three_halves]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc
      1 * 1 / (Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2))
          = 4 / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by field_simp [hspi]; ring
      _ = 4 / Real.pi := by rw [hsq]
  rw [hg_val] at hg
  have hshift := ((hasSum_nat_add_iff' 1).mpr hg).mul_left 4
  simp only [sum_range_one, pochhammer_zero, mul_one, div_one] at hshift
  have hval : 4 * (4 / Real.pi - 1) = 16 / Real.pi - 4 := by ring
  rw [hval] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [pochhammer_succ_left (-1 / 2 : ℝ) k, pochhammer_succ_left (1 : ℝ) k,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  have hp2 : pochhammer (2 : ℝ) k ≠ 0 := (pochhammer_pos (by norm_num) k).ne'
  field_simp [hp2]
  ring

/-- Classical hypergeometric evaluation `${}_3F_2(1/2, 1, 1; 3/2, 2 \mid 1) = 2 \log 2`, proved by
partial fractions `1 / ((2k + 1)(k + 1)) = 2 * (1 / (2k + 1) - 1 / (2k + 2))` and finite geometric
integration on `[0, 1]`. -/
theorem hasSum_log_two_hypergeom :
    HasSum (fun k : ℕ ↦
      pochhammer (1 / 2 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k))
      (2 * Real.log 2) := by
  have hterm_eq : ∀ k : ℕ,
      pochhammer (1 / 2 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k) =
      2 * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2)) := fun k ↦ by
    have hd := pochhammer_half_div_three_halves (K := ℝ) k
    have hp12 : pochhammer (1 : ℝ) k / pochhammer (2 : ℝ) k = 1 / ((k : ℝ) + 1) := by
      rw [pochhammer_one_left, pochhammer_two_left, Nat.factorial_succ]
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hkf, hk1]
    rw [← div_mul_div_comm, hd, hp12]
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    ring
  have hint_log : (∫ t : ℝ in (0 : ℝ)..1, (1 + t)⁻¹) = Real.log 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 + t)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 1 + t ≠ 0 := by linarith [ht.1]
      have hcomp := (Real.hasDerivAt_log hpos).comp t ((hasDerivAt_id t).const_add 1)
      have hfn : Real.log ∘ (fun x : ℝ ↦ 1 + x) = fun x : ℝ ↦ Real.log (1 + x) := rfl
      simpa only [hfn, mul_one] using hcomp
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    norm_num
  have hint_term : ∀ k : ℕ,
      (∫ t : ℝ in (0 : ℝ)..1, (1 - t) * t ^ (2 * k)) =
        1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2) := fun k ↦ by
    have heq_fn : (fun t : ℝ ↦ (1 - t) * t ^ (2 * k)) =
        fun t : ℝ ↦ t ^ (2 * k) - t ^ (2 * k + 1) := funext fun t ↦ by rw [pow_succ]; ring
    rw [heq_fn, intervalIntegral.integral_sub
      ((continuous_pow (2 * k)).intervalIntegrable 0 1)
      ((continuous_pow (2 * k + 1)).intervalIntegrable 0 1),
      integral_pow, integral_pow]
    push_cast
    simp [one_pow, zero_pow (Nat.succ_ne_zero _)]
    ring_nf
  have hint_sum : ∀ N : ℕ,
      ∑ k ∈ range N, (∫ t : ℝ in (0 : ℝ)..1, (1 - t) * t ^ (2 * k)) =
        ∫ t : ℝ in (0 : ℝ)..1, ∑ k ∈ range N, (1 - t) * t ^ (2 * k) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ ∑ k ∈ range N, (1 - t) * t ^ (2 * k))
          MeasureTheory.volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * t ^ (2 * N))
          MeasureTheory.volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hfn : (fun t : ℝ ↦ ∑ k ∈ range (N + 1), (1 - t) * t ^ (2 * k)) =
          fun t : ℝ ↦ (∑ k ∈ range N, (1 - t) * t ^ (2 * k)) + (1 - t) * t ^ (2 * N) :=
        funext fun t ↦ sum_range_succ _ N
      rw [sum_range_succ, ih, hfn, intervalIntegral.integral_add hi1 hi2]
  have hsum_N : ∀ N : ℕ,
      ∑ k ∈ range N, 2 * (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2)) =
        2 * Real.log 2 - 2 * ∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * N) / (1 + t) := fun N ↦ by
    rw [← mul_sum, ← sum_congr rfl fun k _ ↦ hint_term k, hint_sum N]
    have hgeom : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ∑ k ∈ range N, (1 - t) * t ^ (2 * k) = (1 + t)⁻¹ - t ^ (2 * N) / (1 + t) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have ht1_pos : (1 + t) ≠ 0 := by linarith [ht.1]
      by_cases ht_one : t = 1
      · subst ht_one; simp
      · have hlt : t < 1 := lt_of_le_of_ne ht.2 ht_one
        have ht2 : t ^ 2 ≠ 1 := (pow_lt_one₀ ht.1 hlt two_ne_zero).ne
        calc
          ∑ k ∈ range N, (1 - t) * t ^ (2 * k)
              = (1 - t) * ∑ k ∈ range N, (t ^ 2) ^ k := by
                rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by rw [pow_mul]
          _ = (1 - t) * (((t ^ 2) ^ N - 1) / (t ^ 2 - 1)) := by rw [geom_sum_eq ht2]
          _ = (1 + t)⁻¹ - t ^ (2 * N) / (1 + t) := by
                have hsub_ne : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht2
                rw [← pow_mul]
                field_simp [ht1_pos, hsub_ne]
                ring
    have hint_diff : (∫ t : ℝ in (0 : ℝ)..1, ∑ k ∈ range N, (1 - t) * t ^ (2 * k)) =
        (∫ t : ℝ in (0 : ℝ)..1, (1 + t)⁻¹) - ∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * N) / (1 + t) := by
      rw [intervalIntegral.integral_congr hgeom, intervalIntegral.integral_sub]
      · exact (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]).intervalIntegrable
      · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]).intervalIntegrable
    rw [hint_diff, hint_log]
    ring
  have hrem_zero : Tendsto (fun N : ℕ ↦ ∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * N) / (1 + t))
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) hmaj
    · exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        div_nonneg (pow_nonneg ht.1 _) (by linarith [ht.1])
    · calc
        (∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * N) / (1 + t))
            ≤ ∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * N) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
                  rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.1]).intervalIntegrable)
                ((continuous_pow (2 * N)).intervalIntegrable 0 1) fun t ht ↦ ?_
              exact div_le_self (pow_nonneg ht.1 _) (by linarith [ht.1])
        _ = 1 / (2 * (N : ℝ) + 1) := by
              rw [integral_pow]
              push_cast
              simp [one_pow, zero_pow (Nat.succ_ne_zero _)]
  have hsum_nn : Summable (fun k : ℕ ↦
      pochhammer (1 / 2 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k)) :=
    (summable_abs_pochhammer_ratio (a := 1 / 2) (b := 1) (u := 3 / 2) (v := 2)
      (fun k ↦ by positivity) (fun k ↦ by positivity) (by norm_num)).of_abs
  have htend : Tendsto (fun N : ℕ ↦
      ∑ k ∈ range N, pochhammer (1 / 2 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k))
      atTop (𝓝 (2 * Real.log 2)) := by
    have hrhs : Tendsto (fun N : ℕ ↦
        2 * Real.log 2 - 2 * ∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * N) / (1 + t))
        atTop (𝓝 (2 * Real.log 2 - 2 * 0)) :=
      tendsto_const_nhds.sub (hrem_zero.const_mul 2)
    rw [mul_zero, sub_zero] at hrhs
    refine hrhs.congr fun N ↦ ?_
    rw [← hsum_N N]
    exact sum_congr rfl fun k _ ↦ (hterm_eq k).symm
  have heq := tendsto_nhds_unique hsum_nn.hasSum.tendsto_sum_nat htend
  exact heq ▸ hsum_nn.hasSum

/-- Classical hypergeometric evaluation `${}_3F_2(1, 1, 1; 3/2, 2 \mid 1) = \pi^2 / 4`, proved by
termwise Beta integration of `${}_2F_1(1, 1; 3/2; s) = \arcsin(\sqrt{s}) / (\sqrt{s}\sqrt{1 - s})`
and the substitution `s = \sin^2 \theta`. -/
theorem hasSum_fabry_guillera_hypergeom :
    HasSum (fun k : ℕ ↦
      pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k))
      (Real.pi ^ 2 / 4) := by
  have hcoeff : ∀ k : ℕ,
      ProbabilityTheory.beta (1 + (k : ℝ)) 1 *
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) k =
      pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 + k := by positivity
    rw [ProbabilityTheory.beta_one_right hk_pos]
    simp only [ordinaryHypergeometricCoefficient, ← pochhammer_def, pochhammer_one_left,
      pochhammer_two_left, Nat.factorial_succ]
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hkf, hk1]
    ring
  have hc_beta : Summable (fun k : ℕ ↦
      ProbabilityTheory.beta (1 + (k : ℝ)) 1 *
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) k) := by
    simpa only [hcoeff] using (summable_abs_pochhammer_ratio (a := 1) (b := 1)
      (u := 3 / 2) (v := 2) (fun k ↦ by positivity) (fun k ↦ by positivity) (by norm_num)).of_abs
  let f : ℝ → ℝ := ordinaryHypergeometric (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ)
  have hbeta := hasSum_beta_power_series_of_nonneg (a := 1) (q := 1) zero_lt_one zero_lt_one
    ordinaryHypergeometricCoefficient_one_one_three_halves_nonneg hc_beta (f := f) fun s hs ↦ by
      have hs_abs : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
      refine (hasSum_ordinaryHypergeometric (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) hs_abs).congr_fun fun k ↦ ?_
      simp [mul_comm]
  let phi : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  let phi' : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ * Real.cos θ
  have hpi2_pos : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hphi_cont : ContinuousOn phi (Set.uIcc 0 (Real.pi / 2)) := by fun_prop
  have hphi_deriv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt phi (phi' θ) θ := by
    intro θ _
    simpa [phi, phi', mul_assoc] using (Real.hasDerivAt_sin θ).fun_pow 2
  have hphi'_nn : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ phi' θ := by
    intro θ hθ
    rw [min_eq_left hpi2_pos.le, max_eq_right hpi2_pos.le] at hθ
    have hs_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only [phi']
    positivity
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hphi_cont hphi_deriv
    hphi'_nn (g := f)
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hphi1 : phi (Real.pi / 2) = 1 := by simp [phi]
  rw [hphi0, hphi1] at hsub
  have hsub_ae : (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), phi' θ • (f ∘ phi) θ) =
      ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * θ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ θ : ℝ ∂MeasureTheory.volume,
        θ ∈ Set.uIoc (0 : ℝ) (Real.pi / 2) → θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      rw [Set.uIoc_of_le hpi2_pos.le]
      filter_upwards [MeasureTheory.ae_iff.mpr
        (show MeasureTheory.volume {θ : ℝ | ¬ θ ≠ Real.pi / 2} = 0 by simp)] with θ hθ1 hθ
      exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
    filter_upwards [hae] with θ hθ hmem
    obtain ⟨hθ0, hθ1⟩ := hθ hmem
    have hs_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ1, Real.pi_pos])
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, Real.pi_pos], hθ1⟩
    have hphi_mem : phi θ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨sq_pos_of_pos hs_pos, ?_⟩
      dsimp only [phi]
      linarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hc_pos]
    simp only [Function.comp_apply, smul_eq_mul, f,
      ordinaryHypergeometric_one_one_three_halves_ioo hphi_mem]
    have hsqrt_s : Real.sqrt (phi θ) = Real.sin θ := Real.sqrt_sq hs_pos.le
    have hsqrt_c : Real.sqrt (1 - phi θ) = Real.cos θ := by
      have h1 : 1 - phi θ = Real.cos θ ^ 2 := by
        dsimp only [phi]; linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, Real.sqrt_sq hc_pos.le]
    have harcsin : Real.arcsin (Real.sin θ) = θ :=
      Real.arcsin_sin (by linarith [hθ0, Real.pi_pos]) hθ1.le
    rw [hsqrt_s, hsqrt_c, harcsin]
    dsimp only [phi']
    field_simp [hs_pos.ne', hc_pos.ne']
  have hint_theta : (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * θ) = Real.pi ^ 2 / 4 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * θ) θ := fun θ _ ↦ by
      simpa using hasDerivAt_pow 2 θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))]
    ring
  rw [← hsub, hsub_ae, hint_theta] at hbeta
  exact hbeta.congr_fun fun k ↦ (hcoeff k).symm

/-- Watson's well-poised hypergeometric evaluation at `(3/4, 1, 1; 3/2, 3/2)`:
`${}_3F_2(3/4, 1, 1; 3/2, 3/2 \mid 1) = \Gamma(1/4)^4 / (16 \pi)`, proved by `B(3/4 + k, 3/4)`
integration, the substitution `s = \sin^2 \theta`, and `\theta \leftrightarrow \pi/2 - \theta`
reflection symmetry. -/
theorem hasSum_watson_quarter_hypergeom :
    HasSum (fun k : ℕ ↦
      pochhammer (3 / 4 : ℝ) k * pochhammer (1 : ℝ) k /
        (pochhammer (3 / 2 : ℝ) k * pochhammer (3 / 2 : ℝ) k))
      (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi)) := by
  have hB34 : ProbabilityTheory.beta (3 / 4) (3 / 4) =
      4 * Real.pi * Real.sqrt Real.pi / Real.Gamma (1 / 4) ^ 2 := by
    rw [ProbabilityTheory.beta, show (3 / 4 : ℝ) + 3 / 4 = 3 / 2 by norm_num,
      gamma_three_quarters, gamma_three_halves]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hG4, hspi]
    rw [hs2_sq, hpi_sq]
    ring
  have hcoeff : ∀ k : ℕ,
      ProbabilityTheory.beta (3 / 4 + (k : ℝ)) (3 / 4) *
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) k =
      ProbabilityTheory.beta (3 / 4) (3 / 4) *
        (pochhammer (3 / 4 : ℝ) k * pochhammer (1 : ℝ) k /
          (pochhammer (3 / 2 : ℝ) k * pochhammer (3 / 2 : ℝ) k)) := fun k ↦ by
    have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG32 : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hp1 : Real.Gamma (3 / 4 + (k : ℝ)) =
        pochhammer (3 / 4 : ℝ) k * Real.Gamma (3 / 4) :=
      (div_eq_iff hG34).mp (Real.Gamma_add_nat_div_Gamma_eq (3 / 4)
        fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hp2 : Real.Gamma (3 / 2 + (k : ℝ)) =
        pochhammer (3 / 2 : ℝ) k * Real.Gamma (3 / 2) :=
      (div_eq_iff hG32).mp (Real.Gamma_add_nat_div_Gamma_eq (3 / 2)
        fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hp32_ne : pochhammer (3 / 2 : ℝ) k ≠ 0 := (pochhammer_pos (by norm_num) k).ne'
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [ProbabilityTheory.beta, ordinaryHypergeometricCoefficient, ← pochhammer_def,
      pochhammer_one_left]
    rw [show 3 / 4 + (k : ℝ) + 3 / 4 = 3 / 2 + (k : ℝ) by ring,
      show (3 / 4 : ℝ) + 3 / 4 = 3 / 2 by norm_num, hp1, hp2]
    field_simp [hG34, hG32, hp32_ne, hkf]
  have hc_beta : Summable (fun k : ℕ ↦
      ProbabilityTheory.beta (3 / 4 + (k : ℝ)) (3 / 4) *
        ordinaryHypergeometricCoefficient (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) k) := by
    simpa only [hcoeff] using ((summable_abs_pochhammer_ratio (a := 3 / 4) (b := 1)
      (u := 3 / 2) (v := 3 / 2) (fun k ↦ by positivity) (fun k ↦ by positivity)
      (by norm_num)).of_abs).mul_left (ProbabilityTheory.beta (3 / 4) (3 / 4))
  let f : ℝ → ℝ := fun s ↦ s ^ (-1 / 4 : ℝ) * (1 - s) ^ (-1 / 4 : ℝ) *
    ordinaryHypergeometric (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) s
  have hbeta := hasSum_beta_power_series_of_nonneg (a := 3 / 4) (q := 3 / 4) (by norm_num)
    (by norm_num) ordinaryHypergeometricCoefficient_one_one_three_halves_nonneg hc_beta
    (f := f) fun s hs ↦ by
      have hs_abs : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
      refine ((hasSum_ordinaryHypergeometric (1 : ℝ) (1 : ℝ) (3 / 2 : ℝ) hs_abs).mul_left
        (s ^ (-1 / 4 : ℝ) * (1 - s) ^ (-1 / 4 : ℝ))).congr_fun fun k ↦ ?_
      simp only [show (3 / 4 : ℝ) - 1 = -1 / 4 by norm_num]
      ring
  let phi : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  let phi' : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ * Real.cos θ
  have hpi2_pos : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hphi_cont : ContinuousOn phi (Set.uIcc 0 (Real.pi / 2)) := by fun_prop
  have hphi_deriv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt phi (phi' θ) θ := by
    intro θ _
    simpa [phi, phi', mul_assoc] using (Real.hasDerivAt_sin θ).fun_pow 2
  have hphi'_nn : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ phi' θ := by
    intro θ hθ
    rw [min_eq_left hpi2_pos.le, max_eq_right hpi2_pos.le] at hθ
    have hs_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only [phi']; positivity
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hphi_cont hphi_deriv
    hphi'_nn (g := f)
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hphi1 : phi (Real.pi / 2) = 1 := by simp [phi]
  rw [hphi0, hphi1] at hsub
  let ψ : ℝ → ℝ := fun θ ↦ (Real.sin θ * Real.cos θ) ^ (-1 / 2 : ℝ)
  have hsub_ae : (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), phi' θ • (f ∘ phi) θ) =
      ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * θ * ψ θ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ θ : ℝ ∂MeasureTheory.volume,
        θ ∈ Set.uIoc (0 : ℝ) (Real.pi / 2) → θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      rw [Set.uIoc_of_le hpi2_pos.le]
      filter_upwards [MeasureTheory.ae_iff.mpr
        (show MeasureTheory.volume {θ : ℝ | ¬ θ ≠ Real.pi / 2} = 0 by simp)] with θ hθ1 hθ
      exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
    filter_upwards [hae] with θ hθ hmem
    obtain ⟨hθ0, hθ1⟩ := hθ hmem
    have hs_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ1, Real.pi_pos])
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, Real.pi_pos], hθ1⟩
    have hphi_mem : phi θ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨sq_pos_of_pos hs_pos, ?_⟩
      dsimp only [phi]
      linarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hc_pos]
    simp only [Function.comp_apply, smul_eq_mul, f,
      ordinaryHypergeometric_one_one_three_halves_ioo hphi_mem]
    have h1phi : 1 - phi θ = Real.cos θ ^ 2 := by
      dsimp only [phi]; linarith [Real.sin_sq_add_cos_sq θ]
    have hsqrt_s : Real.sqrt (phi θ) = Real.sin θ := Real.sqrt_sq hs_pos.le
    have hsqrt_c : Real.sqrt (1 - phi θ) = Real.cos θ := by rw [h1phi, Real.sqrt_sq hc_pos.le]
    have harcsin : Real.arcsin (Real.sin θ) = θ :=
      Real.arcsin_sin (by linarith [hθ0, Real.pi_pos]) hθ1.le
    have hrpow_s : (phi θ) ^ (-1 / 4 : ℝ) = (Real.sin θ) ^ (-1 / 2 : ℝ) := by
      dsimp only [phi]
      rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hs_pos.le]
      norm_num
    have hrpow_c : (1 - phi θ) ^ (-1 / 4 : ℝ) = (Real.cos θ) ^ (-1 / 2 : ℝ) := by
      rw [h1phi, ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hc_pos.le]
      norm_num
    rw [hsqrt_s, hsqrt_c, harcsin, hrpow_s, hrpow_c, ← Real.mul_rpow hs_pos.le hc_pos.le]
    dsimp only [phi', ψ]
    field_simp [hs_pos.ne', hc_pos.ne']
  have hsub_psi : (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2),
      phi' θ • ((fun s : ℝ ↦ s ^ (-3 / 4 : ℝ) * (1 - s) ^ (-3 / 4 : ℝ)) ∘ phi) θ) =
      ∫ s : ℝ in (0 : ℝ)..1, s ^ (-3 / 4 : ℝ) * (1 - s) ^ (-3 / 4 : ℝ) := by
    have hs := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hphi_cont hphi_deriv
      hphi'_nn (g := fun s : ℝ ↦ s ^ (-3 / 4 : ℝ) * (1 - s) ^ (-3 / 4 : ℝ))
    rwa [hphi0, hphi1] at hs
  have hpsi_eq_beta_int :
      (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * ψ θ) =
        ProbabilityTheory.beta (1 / 4) (1 / 4) := by
    have hint_b : (∫ s : ℝ in (0 : ℝ)..1, s ^ ((1 / 4 : ℝ) - 1) * (1 - s) ^ ((1 / 4 : ℝ) - 1)) =
        ProbabilityTheory.beta (1 / 4) (1 / 4) :=
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)
    rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num] at hint_b
    rw [← hint_b, ← hsub_psi]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ θ : ℝ ∂MeasureTheory.volume,
        θ ∈ Set.uIoc (0 : ℝ) (Real.pi / 2) → θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      rw [Set.uIoc_of_le hpi2_pos.le]
      filter_upwards [MeasureTheory.ae_iff.mpr
        (show MeasureTheory.volume {θ : ℝ | ¬ θ ≠ Real.pi / 2} = 0 by simp)] with θ hθ1 hθ
      exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
    filter_upwards [hae] with θ hθ hmem
    obtain ⟨hθ0, hθ1⟩ := hθ hmem
    have hs_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ1, Real.pi_pos])
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, Real.pi_pos], hθ1⟩
    have h1phi : 1 - phi θ = Real.cos θ ^ 2 := by
      dsimp only [phi]; linarith [Real.sin_sq_add_cos_sq θ]
    simp only [Function.comp_apply, smul_eq_mul]
    have hrpow_s : (phi θ) ^ (-3 / 4 : ℝ) * Real.sin θ = (Real.sin θ) ^ (-1 / 2 : ℝ) := by
      dsimp only [phi]
      rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hs_pos.le,
        ← Real.rpow_add_one hs_pos.ne']
      norm_num
    have hrpow_c : (1 - phi θ) ^ (-3 / 4 : ℝ) * Real.cos θ = (Real.cos θ) ^ (-1 / 2 : ℝ) := by
      rw [h1phi, ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hc_pos.le,
        ← Real.rpow_add_one hc_pos.ne']
      norm_num
    calc
      2 * ψ θ = 2 * ((Real.sin θ) ^ (-1 / 2 : ℝ) * (Real.cos θ) ^ (-1 / 2 : ℝ)) := by
        dsimp only [ψ]; rw [Real.mul_rpow hs_pos.le hc_pos.le]
      _ = 2 * (((phi θ) ^ (-3 / 4 : ℝ) * Real.sin θ) *
            (((1 - phi θ) ^ (-3 / 4 : ℝ) * Real.cos θ))) := by rw [hrpow_s, hrpow_c]
      _ = phi' θ * ((phi θ) ^ (-3 / 4 : ℝ) * (1 - phi θ) ^ (-3 / 4 : ℝ)) := by
        dsimp only [phi']; ring
  have hpsi_int : IntervalIntegrable ψ MeasureTheory.volume 0 (Real.pi / 2) := by
    have hb_int : IntervalIntegrable
        (fun s : ℝ ↦ s ^ (-3 / 4 : ℝ) * (1 - s) ^ (-3 / 4 : ℝ)) MeasureTheory.volume 0 1 := by
      simpa only [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num] using
        TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 / 4) (b := 1 / 4)
          (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hcomp_int : IntervalIntegrable
        (fun θ : ℝ ↦ phi' θ • ((fun s : ℝ ↦ s ^ (-3 / 4 : ℝ) * (1 - s) ^ (-3 / 4 : ℝ)) ∘ phi) θ)
        MeasureTheory.volume 0 (Real.pi / 2) := by
      rw [intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hphi_cont hphi_deriv
        hphi'_nn, hphi0, hphi1]
      exact hb_int
    have h2psi : IntervalIntegrable (fun θ : ℝ ↦ 2 * ψ θ) MeasureTheory.volume 0 (Real.pi / 2) := by
      refine hcomp_int.congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
        Set.uIoc_of_le hpi2_pos.le]
      filter_upwards [MeasureTheory.ae_iff.mpr
        (show MeasureTheory.volume {θ : ℝ | ¬ θ ≠ Real.pi / 2} = 0 by simp)] with θ hθ1 hθ
      have hθ0 := hθ.1
      have hθ2 := lt_of_le_of_ne hθ.2 hθ1
      have hs_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ2, Real.pi_pos])
      have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, Real.pi_pos], hθ2⟩
      have h1phi : 1 - phi θ = Real.cos θ ^ 2 := by
        dsimp only [phi]; linarith [Real.sin_sq_add_cos_sq θ]
      simp only [Function.comp_apply, smul_eq_mul]
      have hrpow_s : (phi θ) ^ (-3 / 4 : ℝ) * Real.sin θ = (Real.sin θ) ^ (-1 / 2 : ℝ) := by
        dsimp only [phi]
        rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_add_one hs_pos.ne']
        norm_num
      have hrpow_c : (1 - phi θ) ^ (-3 / 4 : ℝ) * Real.cos θ = (Real.cos θ) ^ (-1 / 2 : ℝ) := by
        rw [h1phi, ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hc_pos.le,
          ← Real.rpow_add_one hc_pos.ne']
        norm_num
      calc
        phi' θ * ((phi θ) ^ (-3 / 4 : ℝ) * (1 - phi θ) ^ (-3 / 4 : ℝ))
            = 2 * (((phi θ) ^ (-3 / 4 : ℝ) * Real.sin θ) *
                ((1 - phi θ) ^ (-3 / 4 : ℝ) * Real.cos θ)) := by dsimp only [phi']; ring
        _ = 2 * ((Real.sin θ) ^ (-1 / 2 : ℝ) * (Real.cos θ) ^ (-1 / 2 : ℝ)) := by
              rw [hrpow_s, hrpow_c]
        _ = 2 * ψ θ := by dsimp only [ψ]; rw [Real.mul_rpow hs_pos.le hc_pos.le]
    simpa using h2psi.const_mul (1 / 2 : ℝ)
  have hrefl : (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * θ * ψ θ) =
      ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * (Real.pi / 2 - θ) * ψ θ := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ 2 * u * ψ u) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [ψ]
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm (Real.cos θ)]
  have hint_2theta : 2 * (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * θ * ψ θ) =
      Real.pi * ProbabilityTheory.beta (1 / 4) (1 / 4) / 2 := by
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ 2 * θ * ψ θ)
        MeasureTheory.volume 0 (Real.pi / 2) :=
      hpsi_int.continuousOn_mul (by fun_prop)
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ 2 * (Real.pi / 2 - θ) * ψ θ)
        MeasureTheory.volume 0 (Real.pi / 2) :=
      hpsi_int.continuousOn_mul (by fun_prop)
    calc
      2 * (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * θ * ψ θ)
          = (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * θ * ψ θ) +
              ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * (Real.pi / 2 - θ) * ψ θ := by
            rw [← hrefl]; ring
      _ = ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2),
            (2 * θ * ψ θ + 2 * (Real.pi / 2 - θ) * ψ θ) :=
            (intervalIntegral.integral_add hi1 hi2).symm
      _ = ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2) * (2 * ψ θ) :=
            intervalIntegral.integral_congr fun θ _ ↦ by ring
      _ = (Real.pi / 2) * ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), 2 * ψ θ :=
            intervalIntegral.integral_const_mul (Real.pi / 2) _
      _ = Real.pi * ProbabilityTheory.beta (1 / 4) (1 / 4) / 2 := by
            rw [hpsi_eq_beta_int]; ring
  have hB14 : ProbabilityTheory.beta (1 / 4) (1 / 4) =
      Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi := by
    rw [ProbabilityTheory.beta, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq]
    ring
  have hint_f : (∫ s : ℝ in (0 : ℝ)..1, f s) =
      Real.pi * Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi) := by
    rw [← hsub, hsub_ae]
    rw [hB14] at hint_2theta
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hspi] at hint_2theta ⊢
    linear_combination hint_2theta
  rw [hint_f] at hbeta
  have hB34_ne : ProbabilityTheory.beta (3 / 4) (3 / 4) ≠ 0 := by
    rw [hB34]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    positivity
  have hdiv := hbeta.mul_left (ProbabilityTheory.beta (3 / 4) (3 / 4))⁻¹
  have hval : (ProbabilityTheory.beta (3 / 4) (3 / 4))⁻¹ *
      (Real.pi * Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt Real.pi)) =
      Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi) := by
    rw [hB34]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hG4, hspi, hpi]
    rw [hsq]
    ring
  rw [hval] at hdiv
  refine hdiv.congr_fun fun k ↦ Eq.symm ?_
  rw [hcoeff k]
  exact inv_mul_cancel_left₀ hB34_ne _

end CatalanAndNonGauss3F2

end Papers.arxiv_2602_14314
