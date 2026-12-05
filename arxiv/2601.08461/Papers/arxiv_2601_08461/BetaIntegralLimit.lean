module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "A Rigorous Proof of a Ramanujan
   Machine Identity for $-π/4$ via Exact Recurrence Solving", arXiv:2601.08461 (v2),
   https://arxiv.org/abs/2601.08461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08461.Defs
public import Papers.arxiv_2601_08461.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation of the Euler Beta Series via Double Integrals and Integration by Parts

This module formalizes the analytic evaluation in Step 3 of the proof of Theorem 4.1 in
Chao Wang, *A Rigorous Proof of a Ramanujan Machine Identity for $-\pi/4$ via Exact Recurrence
Solving* (`arXiv:2601.08461v2`, `amsart_minus_pi4.tex`, lines
305–353), under standard Lean axioms:

1. **Double integral representation**: interchanging summation and integration expresses
   $\mathcal{I} = \sum_{m=0}^{\infty} \frac{2^m B(m+1, m+1)}{(m+1)(m+2)}$ as
   $\int_0^1 \int_0^1 \frac{1 - x}{1 - 2xt(1 - t)} \, dx \, dt$.
2. **Analytic evaluation**: evaluating the inner integral in terms of $\arctan$, substituting
   $y = \sqrt{x / (2 - x)}$, and integrating by parts yields $\mathcal{I} = \frac{\pi}{2} - 1$.
-/

public section

namespace Papers.arxiv_2601_08461

noncomputable section

/-! ### 3. Double integral & sum-integral interchange -/

/-- Integral representation $2^m B(m+1, m+1) = \int_0^1 (2t(1 - t))^m \, dt$. -/
theorem two_pow_mul_betaIntegral_eq_integral (m : ℕ) :
    (2 : ℝ) ^ m * (Complex.betaIntegral ((m : ℂ) + 1) ((m : ℂ) + 1)).re =
      ∫ t in (0 : ℝ)..1, (2 * t * (1 - t)) ^ m := by
  have hbeta :
      Complex.betaIntegral ((m : ℂ) + 1) ((m : ℂ) + 1) =
        ∫ t in (0 : ℝ)..1, (((t * (1 - t)) ^ m : ℝ) : ℂ) := by
    rw [Complex.betaIntegral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show ((m : ℂ) + 1) - 1 = (m : ℂ) by ring, Complex.cpow_natCast, Complex.cpow_natCast,
      ← mul_pow]
    push_cast
    rfl
  have hint_c :
      IntervalIntegrable (fun t : ℝ ↦ (((t * (1 - t)) ^ m : ℝ) : ℂ))
        MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (((t * (1 - t)) ^ m : ℝ) : ℂ)).intervalIntegrable 0 1
  have hcomm :
      (∫ t in (0 : ℝ)..1, (((t * (1 - t)) ^ m : ℝ) : ℂ)).re =
        ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ m := by
    have h := (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h
  rw [hbeta, hcomm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← mul_pow]
  ring_nf

/-- Integral representation $\frac{1}{(m+1)(m+2)} = \int_0^1 x^m (1 - x) \, dx$. -/
theorem inv_succ_mul_add_two_eq_integral (m : ℕ) :
    1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) = ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ m) MeasureTheory.volume 0 1 :=
    (continuous_pow m).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (m + 1)) MeasureTheory.volume 0 1 :=
    (continuous_pow (m + 1)).intervalIntegrable 0 1
  have hsub :
      (∫ x in (0 : ℝ)..1, x ^ m * (1 - x)) =
        (∫ x in (0 : ℝ)..1, x ^ m) - ∫ x in (0 : ℝ)..1, x ^ (m + 1) := by
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hsub, integral_pow, integral_pow]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Double-integral representation of `eulerBetaTerm m`. -/
theorem eulerBetaTerm_eq_double_integral (m : ℕ) :
    eulerBetaTerm m =
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (2 * x * t * (1 - t)) ^ m := by
  rw [eulerBetaTerm_def, div_eq_mul_one_div, two_pow_mul_betaIntegral_eq_integral,
    inv_succ_mul_add_two_eq_integral, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [show (2 * t * (1 - t)) ^ m * (x ^ m * (1 - x)) =
      (1 - x) * ((2 * t * (1 - t)) ^ m * x ^ m) by ring,
    ← mul_pow, show (2 * t * (1 - t)) * x = 2 * x * t * (1 - t) by ring]

private lemma one_sub_two_mul_ge_half {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ 1 - 2 * x * t * (1 - t) := by
  have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
  have hquad : 2 * t * (1 - t) ≤ 1 / 2 := by linarith
  have hnonneg : 0 ≤ 2 * t * (1 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  have hx1 : 2 * x * t * (1 - t) ≤ 2 * t * (1 - t) := by
    nlinarith [hx.2]
  linarith

private lemma integrableOn_Ioc_prod_betaIntegrand :
    MeasureTheory.IntegrableOn
      (Function.uncurry fun t x : ℝ ↦ (1 - x) / (1 - 2 * x * t * (1 - t)))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn
      (Function.uncurry fun t x : ℝ ↦ (1 - x) / (1 - 2 * x * t * (1 - t))) K := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    have hge := one_sub_two_mul_ge_half hp.2 hp.1
    linarith
  have hint_K : MeasureTheory.IntegrableOn
      (Function.uncurry fun t x : ℝ ↦ (1 - x) / (1 - 2 * x * t * (1 - t))) K
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hcont.integrableOn_compact hK
  exact hint_K.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Double-integral representation $\mathcal{I} = \int_0^1 \int_0^1 \frac{1 - x}{1 - 2xt(1 - t)}
\, dx \, dt$. -/
theorem eulerBetaSeries_eq_double_integral :
    eulerBetaSeries =
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) / (1 - 2 * x * t * (1 - t)) := by
  let g : ℝ → ℝ → ℝ := fun t x ↦ (1 - x) / (1 - 2 * x * t * (1 - t))
  have hlim_outer :
      IntervalIntegrable (fun t : ℝ ↦ ∫ x in (0 : ℝ)..1, g t x) MeasureTheory.volume 0 1 := by
    have hint_prod := integrableOn_Ioc_prod_betaIntegrand
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.prod_restrict] at hint_prod
    have hleft := hint_prod.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    dsimp only [g]
    rw [MeasureTheory.IntegrableOn]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hleft
  have hpartial : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, eulerBetaTerm m =
        ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
          ∑ m ∈ Finset.range N, (1 - x) * (2 * x * t * (1 - t)) ^ m := by
    intro N
    have houter_int : ∀ m ∈ Finset.range N,
        IntervalIntegrable
          (fun t : ℝ ↦ ∫ x in (0 : ℝ)..1, (1 - x) * (2 * x * t * (1 - t)) ^ m)
          MeasureTheory.volume 0 1 := by
      intro m _
      have hrewrite :
          (fun t : ℝ ↦ ∫ x in (0 : ℝ)..1, (1 - x) * (2 * x * t * (1 - t)) ^ m) =
            fun t : ℝ ↦ (2 * t * (1 - t)) ^ m * (∫ x in (0 : ℝ)..1, x ^ m * (1 - x)) := by
        ext t
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [show 2 * x * t * (1 - t) = (2 * t * (1 - t)) * x by ring, mul_pow]
        ring
      rw [hrewrite]
      exact (by fun_prop : Continuous fun t : ℝ ↦
        (2 * t * (1 - t)) ^ m * (∫ x in (0 : ℝ)..1, x ^ m * (1 - x))).intervalIntegrable 0 1
    calc
      ∑ m ∈ Finset.range N, eulerBetaTerm m
        = ∑ m ∈ Finset.range N,
            ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (2 * x * t * (1 - t)) ^ m :=
          Finset.sum_congr rfl fun m _ ↦ eulerBetaTerm_eq_double_integral m
      _ = ∫ t in (0 : ℝ)..1, ∑ m ∈ Finset.range N,
            ∫ x in (0 : ℝ)..1, (1 - x) * (2 * x * t * (1 - t)) ^ m :=
          (intervalIntegral.integral_finsetSum houter_int).symm
      _ = ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
            ∑ m ∈ Finset.range N, (1 - x) * (2 * x * t * (1 - t)) ^ m := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          refine (intervalIntegral.integral_finsetSum fun m _ ↦ ?_).symm
          exact (by fun_prop :
            Continuous fun x : ℝ ↦ (1 - x) * (2 * x * t * (1 - t)) ^ m).intervalIntegrable 0 1
  have hnorm_bound : ∀ N : ℕ,
      ‖(∑ m ∈ Finset.range N, eulerBetaTerm m) -
          ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g t x‖ ≤
        2 * (1 / 2 : ℝ) ^ N := by
    intro N
    rw [hpartial N]
    have hsum_int :
        IntervalIntegrable
          (fun t : ℝ ↦
            ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range N, (1 - x) * (2 * x * t * (1 - t)) ^ m)
          MeasureTheory.volume 0 1 := by
      have hrew :
          (fun t : ℝ ↦
              ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range N, (1 - x) * (2 * x * t * (1 - t)) ^ m) =
            fun t : ℝ ↦ ∑ m ∈ Finset.range N,
              (2 * t * (1 - t)) ^ m * (∫ x in (0 : ℝ)..1, x ^ m * (1 - x)) := by
        ext t
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [show 2 * x * t * (1 - t) = (2 * t * (1 - t)) * x by ring, mul_pow]
          ring
        · intro m _
          exact (by fun_prop :
            Continuous fun x : ℝ ↦ (1 - x) * (2 * x * t * (1 - t)) ^ m).intervalIntegrable 0 1
      rw [hrew]
      exact (by fun_prop : Continuous fun t : ℝ ↦ ∑ m ∈ Finset.range N,
        (2 * t * (1 - t)) ^ m * (∫ x in (0 : ℝ)..1, x ^ m * (1 - x))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hsum_int hlim_outer]
    have houter_le : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range N, (1 - x) * (2 * x * t * (1 - t)) ^ m) -
            ∫ x in (0 : ℝ)..1, g t x‖ ≤
          2 * (1 / 2 : ℝ) ^ N := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      have hx_int1 :
          IntervalIntegrable
            (fun x : ℝ ↦ ∑ m ∈ Finset.range N, (1 - x) * (2 * x * t * (1 - t)) ^ m)
            MeasureTheory.volume 0 1 := by
        exact (by fun_prop : Continuous fun x : ℝ ↦
          ∑ m ∈ Finset.range N, (1 - x) * (2 * x * t * (1 - t)) ^ m).intervalIntegrable 0 1
      have hx_int2 : IntervalIntegrable (fun x : ℝ ↦ g t x) MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
        intro x hx
        linarith [one_sub_two_mul_ge_half hx ht_icc]
      rw [← intervalIntegral.integral_sub hx_int1 hx_int2]
      have hinner_le : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
          ‖(∑ m ∈ Finset.range N, (1 - x) * (2 * x * t * (1 - t)) ^ m) - g t x‖ ≤
            2 * (1 / 2 : ℝ) ^ N := by
        intro x hx
        rw [Set.uIoc_of_le zero_le_one] at hx
        have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
        set r := 2 * x * t * (1 - t)
        have hden_ge : (1 / 2 : ℝ) ≤ 1 - r := one_sub_two_mul_ge_half hx_icc ht_icc
        have hden_pos : 0 < 1 - r := by linarith
        have hr_nonneg : 0 ≤ r := by
          have : 0 ≤ 2 * t * (1 - t) :=
            mul_nonneg (by linarith [ht_icc.1]) (by linarith [ht_icc.2])
          have hr_eq : r = x * (2 * t * (1 - t)) := by ring
          rw [hr_eq]
          exact mul_nonneg hx_icc.1 this
        have hr_le : r ≤ 1 / 2 := by linarith
        have hgeom :
            (∑ m ∈ Finset.range N, (1 - x) * r ^ m) - (1 - x) / (1 - r) =
              -((1 - x) * r ^ N / (1 - r)) := by
          rw [← Finset.mul_sum]
          have hg := geom_sum_mul_neg r N
          field_simp
          rw [hg]
          ring
        rw [show g t x = (1 - x) / (1 - r) from rfl, hgeom, Real.norm_eq_abs, abs_neg,
          abs_div, abs_mul, abs_pow, abs_of_nonneg (by linarith [hx_icc.2] : 0 ≤ 1 - x),
          abs_of_nonneg hr_nonneg, abs_of_pos hden_pos]
        have hnum : (1 - x) * r ^ N ≤ (1 / 2 : ℝ) ^ N := by
          calc
            (1 - x) * r ^ N ≤ 1 * r ^ N := by
              exact mul_le_mul_of_nonneg_right (by linarith [hx_icc.1]) (pow_nonneg hr_nonneg N)
            _ = r ^ N := one_mul _
            _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ hr_nonneg hr_le N
        rw [div_le_iff₀ hden_pos]
        calc
          (1 - x) * r ^ N ≤ (1 / 2 : ℝ) ^ N := hnum
          _ = 2 * (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) := by ring
          _ ≤ 2 * (1 / 2 : ℝ) ^ N * (1 - r) := by
              exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have hres := intervalIntegral.norm_integral_le_of_norm_le_const hinner_le
      simpa only [sub_zero, abs_one, mul_one] using hres
    have hres2 := intervalIntegral.norm_integral_le_of_norm_le_const houter_le
    simpa only [sub_zero, abs_one, mul_one] using hres2
  have hpow_lim :
      Filter.Tendsto (fun N : ℕ ↦ 2 * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  have htend_int :
      Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, eulerBetaTerm m) Filter.atTop
        (nhds (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g t x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N ↦ norm_nonneg _) hnorm_bound hpow_lim
  have htend_ser :
      Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, eulerBetaTerm m) Filter.atTop
        (nhds eulerBetaSeries) := by
    rw [eulerBetaSeries_def]
    exact summable_eulerBetaTerm.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique htend_ser htend_int

/-! ### 4. Inner integral, substitution, and integration by parts -/

/-- Closed-form evaluation of the inner $t$-integral for $x \in (0, 1)$. -/
theorem inner_integral_eval {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, (1 - 2 * x * t * (1 - t))⁻¹ =
      2 * Real.arctan (Real.sqrt (x / (2 - x))) / Real.sqrt (x * (2 - x)) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have h2x : 0 < 2 - x := by linarith
  have hsq1 : Real.sqrt (x * (2 - x)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hx0 h2x)).ne'
  have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  have hsq2x : Real.sqrt (2 - x) ≠ 0 := (Real.sqrt_pos.mpr h2x).ne'
  let a : ℝ := Real.sqrt (4 * x / (2 - x))
  let c : ℝ := 1 / Real.sqrt (x * (2 - x))
  let F : ℝ → ℝ := fun t ↦ c * Real.arctan (a * (t - 1 / 2))
  have ha_sq : a ^ 2 = 4 * x / (2 - x) := Real.sq_sqrt (by positivity)
  have hac : c * a = 2 / (2 - x) := by
    have ha_eq : a = 2 * Real.sqrt x / Real.sqrt (2 - x) := by
      dsimp [a]
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) * x = 2 ^ 2 * x by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hc_eq : c = 1 / (Real.sqrt x * Real.sqrt (2 - x)) := by
      dsimp [c]
      rw [Real.sqrt_mul hx0.le]
    rw [hc_eq, ha_eq]
    have hsq2x_sq : Real.sqrt (2 - x) ^ 2 = 2 - x := Real.sq_sqrt h2x.le
    field_simp
    rw [hsq2x_sq]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - 2 * x * t * (1 - t))⁻¹) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ a * (s - 1 / 2)) a t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul a
    have harctan :
        HasDerivAt (fun s : ℝ ↦ Real.arctan (a * (s - 1 / 2)))
          (1 / (1 + (a * (t - 1 / 2)) ^ 2) * a) t :=
      hlin.arctan
    have hF := harctan.const_mul c
    convert hF using 1
    have hden_pos : 0 < 1 - 2 * x * t * (1 - t) := by
      have hquad : 1 - 2 * x * t * (1 - t) = 2 * x * (t - 1 / 2) ^ 2 + (1 - x / 2) := by ring
      rw [hquad]
      have h1 : 0 ≤ 2 * x * (t - 1 / 2) ^ 2 := by positivity
      linarith
    have hden_eq : 1 + (a * (t - 1 / 2)) ^ 2 = 2 * (1 - 2 * x * t * (1 - t)) / (2 - x) := by
      rw [mul_pow, ha_sq]
      field_simp
      ring
    rw [hden_eq]
    calc
      (1 - 2 * x * t * (1 - t))⁻¹
        = (2 / (2 - x)) / (2 * (1 - 2 * x * t * (1 - t)) / (2 - x)) := by
          field_simp
      _ = c * (1 / (2 * (1 - 2 * x * t * (1 - t)) / (2 - x)) * a) := by
          rw [← hac]
          ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - 2 * x * t * (1 - t))⁻¹)
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ ↦ ?_
    have hquad : 1 - 2 * x * t * (1 - t) = 2 * x * (t - 1 / 2) ^ 2 + (1 - x / 2) := by ring
    rw [hquad]
    have h1 : 0 ≤ 2 * x * (t - 1 / 2) ^ 2 := by positivity
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha_half : a * (1 / 2 : ℝ) = Real.sqrt (x / (2 - x)) := by
    dsimp [a]
    rw [show 4 * x / (2 - x) = 2 ^ 2 * (x / (2 - x)) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have hF1 : F 1 = c * Real.arctan (Real.sqrt (x / (2 - x))) := by
    dsimp [F]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ha_half]
  have hF0 : F 0 = -(c * Real.arctan (Real.sqrt (x / (2 - x)))) := by
    dsimp [F]
    rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num, mul_neg, ha_half, Real.arctan_neg, mul_neg]
  rw [hF1, hF0]
  dsimp [c]
  ring

/-- Single-integral representation $\mathcal{I} = \int_0^1 \frac{2(1 - x) \arctan\sqrt{x/(2 - x)}}
{\sqrt{x(2 - x)}} \, dx$. -/
theorem eulerBetaSeries_eq_single_integral :
    eulerBetaSeries =
      ∫ x in (0 : ℝ)..1,
        2 * (1 - x) * Real.arctan (Real.sqrt (x / (2 - x))) / Real.sqrt (x * (2 - x)) := by
  rw [eulerBetaSeries_eq_double_integral]
  have hswap :
      (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) / (1 - 2 * x * t * (1 - t))) =
        ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (1 - x) / (1 - 2 * x * t * (1 - t)) := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le zero_le_one]
    exact integrableOn_Ioc_prod_betaIntegrand
  rw [hswap]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with x hx1 hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  have hconst :
      (∫ t in (0 : ℝ)..1, (1 - x) / (1 - 2 * x * t * (1 - t))) =
        (1 - x) * ∫ t in (0 : ℝ)..1, (1 - 2 * x * t * (1 - t))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [div_eq_mul_inv]
  rw [hconst, inner_integral_eval hx_ioo]
  ring

/-- Trigonometric substitution $x = \frac{2y^2}{1 + y^2}$ yielding
$\mathcal{I} = \int_0^1 \frac{4(1 - y^2)\arctan y}{(1 + y^2)^2} \, dy$. -/
theorem eulerBetaSeries_eq_arctan_integral :
    eulerBetaSeries =
      ∫ y in (0 : ℝ)..1, 4 * (1 - y ^ 2) * Real.arctan y / (1 + y ^ 2) ^ 2 := by
  rw [eulerBetaSeries_eq_single_integral]
  let f : ℝ → ℝ := fun y ↦ 2 * y ^ 2 / (1 + y ^ 2)
  let f' : ℝ → ℝ := fun y ↦ 4 * y / (1 + y ^ 2) ^ 2
  let g : ℝ → ℝ := fun x ↦
    2 * (1 - x) * Real.arctan (Real.sqrt (x / (2 - x))) / Real.sqrt (x * (2 - x))
  have hf_cont : ContinuousOn f (Set.uIcc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y _ ↦ by positivity
  have hff' : ∀ y ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt f (f' y) y := by
    intro y _
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul 2 using 1
      ring
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * y) y := by
      convert (hasDerivAt_pow 2 y).const_add 1 using 1
      ring
    convert hnum.div hden (by positivity : 1 + y ^ 2 ≠ 0) using 1
    dsimp [f']
    ring
  have hf'_nonneg : ∀ y ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ f' y := by
    intro y hy
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hy
    dsimp [f']
    have hy0 : 0 ≤ y := hy.1.le
    positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := g) hf_cont hff' hf'_nonneg
  have hf0 : f 0 = 0 := by norm_num [f]
  have hf1 : f 1 = 1 := by norm_num [f]
  rw [hf0, hf1] at hsub
  change (∫ x in (0 : ℝ)..1, g x) = _
  rw [← hsub]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hy
  dsimp [Function.comp_def, g, f, f']
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simp
  · have hpos : 0 < 1 + y ^ 2 := by positivity
    have h1 : 1 - 2 * y ^ 2 / (1 + y ^ 2) = (1 - y ^ 2) / (1 + y ^ 2) := by
      field_simp
      ring
    have h2 : 2 - 2 * y ^ 2 / (1 + y ^ 2) = 2 / (1 + y ^ 2) := by
      field_simp
      ring
    have hdiv : 2 * y ^ 2 / (1 + y ^ 2) / (2 / (1 + y ^ 2)) = y ^ 2 := by
      field_simp
    have hprod : 2 * y ^ 2 / (1 + y ^ 2) * (2 / (1 + y ^ 2)) = (2 * y / (1 + y ^ 2)) ^ 2 := by
      field_simp
    rw [h1, h2, hdiv, hprod, Real.sqrt_sq hy_pos.le,
      Real.sqrt_sq (div_nonneg (mul_nonneg zero_le_two hy_pos.le) hpos.le)]
    field_simp

/-- Derivative identity $\frac{d}{dy}\left(\frac{2y}{1 + y^2}\right) =
\frac{2(1 - y^2)}{(1 + y^2)^2}$. -/
theorem hasDerivAt_two_mul_div_one_add_sq (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2)) (2 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) y := by
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 y := by
    simpa using (hasDerivAt_id y).const_mul 2
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * y) y := by
    convert (hasDerivAt_pow 2 y).const_add 1 using 1
    ring
  convert hnum.div hden (by positivity : 1 + y ^ 2 ≠ 0) using 1
  ring

/-- Integration by parts giving $\mathcal{I} = \frac{\pi}{2} - \int_0^1 \frac{4y}{(1+y^2)^2}
\, dy$. -/
theorem eulerBetaSeries_eq_ibp :
    eulerBetaSeries = Real.pi / 2 - ∫ y in (0 : ℝ)..1, 4 * y / (1 + y ^ 2) ^ 2 := by
  rw [eulerBetaSeries_eq_arctan_integral]
  let u : ℝ → ℝ := Real.arctan
  let u' : ℝ → ℝ := fun y ↦ 1 / (1 + y ^ 2)
  let v : ℝ → ℝ := fun y ↦ 4 * y / (1 + y ^ 2)
  let v' : ℝ → ℝ := fun y ↦ 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2
  have hu : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' y) y := fun y _ ↦
    Real.hasDerivAt_arctan y
  have hv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' y) y := by
    intro y _
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (2 * s / (1 + s ^ 2)))
        (2 * (2 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) y :=
      (hasDerivAt_two_mul_div_one_add_sq y).const_mul 2
    convert h2 using 1
    · ext s; ring
    · dsimp [v']; ring
  have hu' : IntervalIntegrable u' MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.div (by fun_prop) fun y ↦ by positivity
  have hv' : IntervalIntegrable v' MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (by fun_prop : Continuous fun y : ℝ ↦ 4 * (1 - y ^ 2)).div
      (by fun_prop) fun y ↦ by positivity
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs :
      (∫ y in (0 : ℝ)..1, 4 * (1 - y ^ 2) * Real.arctan y / (1 + y ^ 2) ^ 2) =
        ∫ y in (0 : ℝ)..1, u y * v' y := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [u, v']
    ring
  have hrhs :
      (∫ y in (0 : ℝ)..1, u' y * v y) = ∫ y in (0 : ℝ)..1, 4 * y / (1 + y ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [u', v]
    have hpos : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp
  have hbd : u 1 * v 1 - u 0 * v 0 = Real.pi / 2 := by
    dsimp [u, v]
    rw [Real.arctan_one, Real.arctan_zero]
    ring
  rw [hlhs, hibp, hrhs, hbd]

/-- Evaluation $\int_0^1 \frac{4y}{(1 + y^2)^2} \, dy = 1$. -/
theorem integral_four_mul_div_one_add_sq_sq :
    ∫ y in (0 : ℝ)..1, 4 * y / (1 + y ^ 2) ^ 2 = 1 := by
  let F : ℝ → ℝ := fun y ↦ -2 / (1 + y ^ 2)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (4 * y / (1 + y ^ 2) ^ 2) y := by
    intro y _
    have hnum : HasDerivAt (fun _ : ℝ ↦ (-2 : ℝ)) 0 y := hasDerivAt_const y (-2 : ℝ)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * y) y := by
      convert (hasDerivAt_pow 2 y).const_add 1 using 1
      ring
    convert hnum.div hden (by positivity : 1 + y ^ 2 ≠ 0) using 1
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ 4 * y / (1 + y ^ 2) ^ 2) MeasureTheory.volume 0 1 :=
    (Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by positivity).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  norm_num

/-- Closed form $\mathcal{I} = \frac{\pi}{2} - 1$ for the Euler Beta series. -/
theorem eulerBetaSeries_eq : eulerBetaSeries = Real.pi / 2 - 1 := by
  rw [eulerBetaSeries_eq_ibp, integral_four_mul_div_one_add_sq_sq]

end

end Papers.arxiv_2601_08461
