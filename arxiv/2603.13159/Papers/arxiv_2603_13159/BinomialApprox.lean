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

public import Papers.arxiv_2603_13159.Model

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Conditional Success Probability and Binomial Local Limit Approximations

Formalizes Subsections I.i and I.ii of Supplementary Information Section I (`app:firstMoments`,
lines 409–463 of `draft_short.tex`) for the multi-scale model (MSM)
of Catanzaro–van der Hofstad–Garlaschelli (`arXiv:2603.13159`).

## Main declarations

* `successProb_eq_sub`, `successProb_sub_bound`: exact remainder representation and error bound
  for the conditional neighbor connection probability `q_w` (equations (S14)–(S16)).
* `binomial_pmf_tail_bound`, `binomial_pmf_local_limit`: large-deviation concentration and
  quantitative local central limit approximation for binomial probabilities (equations (S21) and
  `Bin-LCLT-pre`).

## Source correspondence

* Supplementary Information Section I (`app:firstMoments`), Subsections I.i–I.ii, equations
  (S14)–(S22) and `Bin-LCLT-pre` in `draft_short.tex`.

## Formalization Notes

* In equation (S16), `draft_short.tex` writes `(α / (α - 1)) w^{1 - α} n^{1 - 1/α}` (which is
  negative for `α ∈ (0, 1)`); the positive upper bound has prefactor `α / (1 - α)`.
-/

public section

open scoped Topology
open MeasureTheory Real Set Filter ProbabilityTheory

namespace Papers.arxiv_2603_13159

/-! ### Elementary Exponential and Logarithmic Inequalities -/

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) := by
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

private lemma exp_le_one_add_add_two_sq {t : ℝ} (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have h1 : 0 < 1 - t := by linarith
  have hlow : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos t) h1]
    calc 1 - t ≤ Real.exp (-t) := hlow
      _ = (Real.exp t)⁻¹ := Real.exp_neg t
  calc Real.exp t ≤ (1 - t)⁻¹ := hinv
    _ ≤ 1 + t + 2 * t ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [sq_nonneg t]

private lemma exp_le_one_add_add_sq_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  set s := -t
  have hs : 0 ≤ s := neg_nonneg.mpr ht
  have hsum : ∑ i ∈ Finset.range 3, s ^ i / (i.factorial : ℝ) ≤ Real.exp s :=
    Real.sum_le_exp_of_nonneg hs 3
  have htaylor : 1 + s + s ^ 2 / 2 ≤ Real.exp s := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hprod : 1 ≤ (1 - s + s ^ 2) * (1 + s + s ^ 2 / 2) := by
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
  have hpos : 0 < 1 + s + s ^ 2 / 2 := by positivity
  have hinv : (Real.exp s)⁻¹ ≤ 1 - s + s ^ 2 := by
    calc (Real.exp s)⁻¹ ≤ (1 + s + s ^ 2 / 2)⁻¹ := inv_anti₀ hpos htaylor
      _ ≤ 1 - s + s ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        exact hprod
  have heq : Real.exp t = (Real.exp s)⁻¹ := by
    rw [← Real.exp_neg, neg_neg]
  rw [heq]
  have h1 : 1 - s + s ^ 2 = 1 + t + t ^ 2 := by dsimp [s]; ring
  linarith

/-! ### Subsection I.i: Analysis of Conditional Success Probabilities -/

private lemma integrableOn_rpow_Ioc_zero {p b : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 b) :=
  (intervalIntegral.intervalIntegrable_rpow' hp).1

/-- Integrability of `(1 - exp(-t)) α t^{-(α + 1)}` on `(0, ∞)` for `0 < α < 1`. -/
lemma integrableOn_one_sub_exp_mul_rpow_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) (Ioi (0 : ℝ)) := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ ↦ α * t ^ (-α)) (Ioc (0 : ℝ) 1) :=
      (integrableOn_rpow_Ioc_zero (by linarith)).const_mul α
    refine hdom.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (one_sub_exp_neg_nonneg ht0.le) (by positivity))]
    calc (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))
        ≤ t * (α * t ^ (-(α + 1))) :=
          mul_le_mul_of_nonneg_right (one_sub_exp_neg_le t) (by positivity)
      _ = α * (t ^ (1 : ℝ) * t ^ (-(α + 1))) := by rw [rpow_one]; ring
      _ = α * t ^ (-α) := by
          rw [← rpow_add ht0]
          ring_nf
  · have hdom : IntegrableOn (fun t : ℝ ↦ α * t ^ (-(α + 1))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(α + 1)) (by linarith) zero_lt_one).const_mul α
    refine hdom.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (one_sub_exp_neg_nonneg ht0.le) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (by linarith [Real.exp_pos (-t)])

private lemma tendsto_setIntegral_Ioi_of_seq {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    {a : ℕ → ℝ} (ha0 : ∀ k, 0 < a k) (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in Ioi (a k), f t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
  have heq : ∀ k, (∫ t in Ioi (a k), f t) =
      ∫ t in Ioi (0 : ℝ), (Ioi (a k)).indicator f t := by
    intro k
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Ioi_subset_Ioi (ha0 k).le)]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
    (fun k ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi) hf.norm
    (fun k ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self f t) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 0 < t) ↦ ?_)
  have hev : ∀ᶠ k in atTop, t ∈ Ioi (a k) := (tendsto_order.mp halim).2 t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with k hk
  exact (Set.indicator_of_mem hk f).symm

private lemma integral_one_sub_exp_mul_rpow_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))) = Real.Gamma (1 - α) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))))
      (Ioi (0 : ℝ)) :=
    integrableOn_one_sub_exp_mul_rpow_Ioi hα0 hα1
  have hGamma : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 - α) - 1)) (Ioi (0 : ℝ)) := by
    have h1 : Real.Gamma (1 - α) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((1 - α) - 1) :=
      Real.Gamma_eq_integral (by linarith)
    by_contra hnot
    rw [integral_undef hnot] at h1
    exact (Real.Gamma_pos_of_pos (by linarith)).ne' h1
  have hibp : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫ t in a..b, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) =
        (1 - Real.exp (-a)) * a ^ (-α) - (1 - Real.exp (-b)) * b ^ (-α) +
          ∫ t in a..b, Real.exp (-t) * t ^ ((1 - α) - 1) := by
    intro a b ha hab
    have hmem : ∀ x ∈ uIcc a b, 0 < x := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact ha.trans_le hx.1
    have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      intro x _
      simpa using (hasDerivAt_id x).neg.exp.const_sub 1
    have hv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun t : ℝ ↦ -t ^ (-α)) (α * x ^ (-(α + 1))) x := by
      intro x hx
      have hx0 : x ≠ 0 := (hmem x hx).ne'
      have hd : HasDerivAt (fun t : ℝ ↦ -t ^ (-α)) (-(1 * -α * x ^ (-α - 1))) x :=
        ((hasDerivAt_id x).rpow_const (p := -α) (Or.inl hx0)).neg
      have hval : -(1 * -α * x ^ (-α - 1)) = α * x ^ (-(α + 1)) := by
        have h1 : -α - 1 = -(α + 1) := by ring
        rw [h1]
        ring
      exact hval ▸ hd
    have hu' : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume a b :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t)).intervalIntegrable a b
    have hv' : IntervalIntegrable (fun t : ℝ ↦ α * t ^ (-(α + 1))) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      intro x hx
      exact (continuousAt_const.mul
        ((continuousAt_id.rpow continuousAt_const (Or.inl (hmem x hx).ne')))).continuousWithinAt
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hrew : (∫ x in a..b, Real.exp (-x) * -x ^ (-α)) =
        -(∫ x in a..b, Real.exp (-x) * x ^ ((1 - α) - 1)) := by
      have heq : (fun x : ℝ ↦ Real.exp (-x) * -x ^ (-α)) =
          fun x : ℝ ↦ -(Real.exp (-x) * x ^ ((1 - α) - 1)) := by
        ext x
        have hexp : (-α : ℝ) = (1 - α) - 1 := by ring
        rw [hexp]
        ring
      rw [heq, intervalIntegral.integral_neg]
    rw [hrew] at h1
    linarith
  have htend_b : ∀ {a : ℝ}, 0 < a →
      Tendsto (fun b : ℝ ↦ ∫ t in a..b, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))))
        atTop (𝓝 ((1 - Real.exp (-a)) * a ^ (-α) +
          ∫ t in Ioi a, Real.exp (-t) * t ^ ((1 - α) - 1))) := by
    intro a ha
    have hlim_g : Tendsto (fun b : ℝ ↦ ∫ t in a..b, Real.exp (-t) * t ^ ((1 - α) - 1))
        atTop (𝓝 (∫ t in Ioi a, Real.exp (-t) * t ^ ((1 - α) - 1))) :=
      intervalIntegral_tendsto_integral_Ioi a (hGamma.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hlim_bdry : Tendsto (fun b : ℝ ↦ (1 - Real.exp (-b)) * b ^ (-α)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_rpow_neg_atTop hα0).comp tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (one_sub_exp_neg_nonneg hb.le) (by positivity))]
      exact mul_le_of_le_one_left (by positivity) (by linarith [Real.exp_pos (-b)])
    have hlim_sum : Tendsto (fun b : ℝ ↦ (1 - Real.exp (-a)) * a ^ (-α) -
        (1 - Real.exp (-b)) * b ^ (-α) + ∫ t in a..b, Real.exp (-t) * t ^ ((1 - α) - 1))
        atTop (𝓝 ((1 - Real.exp (-a)) * a ^ (-α) - 0 +
          ∫ t in Ioi a, Real.exp (-t) * t ^ ((1 - α) - 1))) :=
      (tendsto_const_nhds.sub hlim_bdry).add hlim_g
    rw [sub_zero] at hlim_sum
    refine hlim_sum.congr' ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    exact (hibp ha hab).symm
  have heq_a : ∀ {a : ℝ}, 0 < a →
      (∫ t in Ioi a, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) =
        (1 - Real.exp (-a)) * a ^ (-α) + ∫ t in Ioi a, Real.exp (-t) * t ^ ((1 - α) - 1) := by
    intro a ha
    have h1 := intervalIntegral_tendsto_integral_Ioi a
      (hint.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    exact tendsto_nhds_unique h1 (htend_b ha)
  have hseq : ∀ k : ℕ, 0 < (1 / ((k : ℝ) + 1)) := fun k ↦ by positivity
  have halim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := tendsto_setIntegral_Ioi_of_seq hint hseq halim
  have h2 := tendsto_setIntegral_Ioi_of_seq hGamma hseq halim
  have h3 : Tendsto (fun k : ℕ ↦
      (1 - Real.exp (-((1 : ℝ) / ((k : ℝ) + 1)))) * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (-α))
      atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ (1 - α))
      (fun k ↦ mul_nonneg (one_sub_exp_neg_nonneg (hseq k).le) (by positivity))
      (fun k ↦ ?_) ?_
    · set a := (1 : ℝ) / ((k : ℝ) + 1)
      have ha : 0 < a := hseq k
      calc (1 - Real.exp (-a)) * a ^ (-α)
          ≤ a * a ^ (-α) := mul_le_mul_of_nonneg_right (one_sub_exp_neg_le a) (by positivity)
        _ = a ^ (1 : ℝ) * a ^ (-α) := by rw [rpow_one]
        _ = a ^ (1 - α) := by rw [← rpow_add ha]; ring_nf
    · have hr : Tendsto (fun x : ℝ ↦ x ^ (1 - α)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 - α))) :=
        continuousAt_rpow_const 0 (1 - α) (Or.inr (by linarith))
      rw [zero_rpow (by linarith)] at hr
      exact hr.comp halim
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      (1 - Real.exp (-((1 : ℝ) / ((k : ℝ) + 1)))) * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (-α) +
        ∫ t in Ioi ((1 : ℝ) / ((k : ℝ) + 1)), Real.exp (-t) * t ^ ((1 - α) - 1))
      atTop (𝓝 (0 + ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((1 - α) - 1))) :=
    h3.add h2
  rw [zero_add, ← Real.Gamma_eq_integral (by linarith)] at hlim_rhs
  have h1' : Tendsto (fun k : ℕ ↦
      (1 - Real.exp (-((1 : ℝ) / ((k : ℝ) + 1)))) * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (-α) +
        ∫ t in Ioi ((1 : ℝ) / ((k : ℝ) + 1)), Real.exp (-t) * t ^ ((1 - α) - 1))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))))) :=
    h1.congr fun k ↦ heq_a (hseq k)
  exact tendsto_nhds_unique h1' hlim_rhs

/-- Exact remainder representation for the conditional neighbor connection probability `q_w`
(Supplementary Information equations (S14)–(S15)):
`w^α / n * Γ(1 - α) - q_w = (w^α / n) * ∫_{t ∈ (0, w δ_n]} (1 - exp(-t)) α t^{-(α+1)} dt`. -/
theorem successProb_eq_sub {n : ℕ} {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < n) (hw : 0 ≤ w) :
    w ^ α / (n : ℝ) * Real.Gamma (1 - α) - successProb n α w =
      (w ^ α / (n : ℝ)) *
        ∫ t in Ioc (0 : ℝ) (w * msmScale n α),
          (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))) := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp [successProb_def, zero_rpow hα0.ne']
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set u0 := w * msmScale n α
  have hu0 : 0 < u0 := mul_pos hw_pos (msmScale_pos hn α)
  have hu0_rpow : u0 ^ α = w ^ α / (n : ℝ) := by
    rw [mul_rpow hw_pos.le (msmScale_nonneg n α), msmScale_def, ← rpow_mul hn_pos.le]
    have hexp : -(1 / α) * α = -1 := by field_simp [hα0.ne']
    rw [hexp, rpow_neg_one, div_eq_mul_inv]
  have hsp : successProb n α w =
      u0 ^ α * ∫ t in Ioi u0, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))) := by
    rw [successProb_def]
    have hfun : EqOn
        (fun s : ℝ ↦ (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s)
        (fun s : ℝ ↦ (u0 ^ α * u0) *
          ((1 - Real.exp (-(u0 * s))) * (α * (u0 * s) ^ (-(α + 1)))))
        (Ioi (1 : ℝ)) := by
      intro s hs
      dsimp only
      have hpdf : paretoPDFReal 1 α s = α * s ^ (-(α + 1)) := by
        simp [paretoPDFReal, ite_eq_left hs.le]
      rw [hpdf, mul_rpow hu0.le (zero_le_one.trans hs.le)]
      have hrpow : u0 ^ α * u0 ^ (-(α + 1)) = u0⁻¹ := by
        rw [← rpow_add hu0]
        have : α + -(α + 1) = -1 := by ring
        rw [this, rpow_neg_one]
      have harg : w * s * msmScale n α = u0 * s := by dsimp [u0]; ring
      rw [harg]
      calc (1 - Real.exp (-(u0 * s))) * (α * s ^ (-(α + 1)))
          = (u0 * u0⁻¹) * ((1 - Real.exp (-(u0 * s))) * (α * s ^ (-(α + 1)))) := by
            rw [mul_inv_cancel₀ hu0.ne', one_mul]
        _ = (u0 * (u0 ^ α * u0 ^ (-(α + 1)))) *
              ((1 - Real.exp (-(u0 * s))) * (α * s ^ (-(α + 1)))) := by rw [hrpow]
        _ = (u0 ^ α * u0) * ((1 - Real.exp (-(u0 * s))) *
              (α * (u0 ^ (-(α + 1)) * s ^ (-(α + 1))))) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
      integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) 1 hu0,
      mul_one, smul_eq_mul, ← mul_assoc, mul_assoc (u0 ^ α), mul_inv_cancel₀ hu0.ne', mul_one]
  have hint := integrableOn_one_sub_exp_mul_rpow_Ioi hα0 hα1
  have hsplit : ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))) =
      (∫ t in Ioc (0 : ℝ) u0, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) +
        ∫ t in Ioi u0, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hu0.le)),
      Ioc_union_Ioi_eq_Ioi hu0.le]
  rw [hsp, hu0_rpow, ← integral_one_sub_exp_mul_rpow_Ioi hα0 hα1, hsplit]
  ring

/-- Nonnegativity and linear upper bound on the remainder `w^α / n * Γ(1 - α) - q_w`
(Supplementary Information equation (S16)):
`0 ≤ w^α / n * Γ(1 - α) - q_w ≤ (α / (1 - α)) * w * δ_n`. -/
theorem successProb_sub_bound {n : ℕ} {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < n) (hw : 0 ≤ w) :
    0 ≤ w ^ α / (n : ℝ) * Real.Gamma (1 - α) - successProb n α w ∧
      w ^ α / (n : ℝ) * Real.Gamma (1 - α) - successProb n α w ≤
        (α / (1 - α)) * w * msmScale n α := by
  rw [successProb_eq_sub hα0 hα1 hn hw]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set u0 := w * msmScale n α
  have hu0 : 0 ≤ u0 := mul_nonneg hw (msmScale_nonneg n α)
  have hnonneg : 0 ≤ (w ^ α / (n : ℝ)) *
      ∫ t in Ioc (0 : ℝ) u0, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))) := by
    refine mul_nonneg (div_nonneg (rpow_nonneg hw _) hn_pos.le) ?_
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
    exact mul_nonneg (one_sub_exp_neg_nonneg ht.1.le)
      (mul_nonneg hα0.le (rpow_nonneg ht.1.le _))
  refine ⟨hnonneg, ?_⟩
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp [zero_rpow hα0.ne']
  have hu0_pos : 0 < u0 := mul_pos hw_pos (msmScale_pos hn α)
  have hu0_rpow : u0 ^ α = w ^ α / (n : ℝ) := by
    rw [mul_rpow hw_pos.le (msmScale_nonneg n α), msmScale_def, ← rpow_mul hn_pos.le]
    have hexp : -(1 / α) * α = -1 := by field_simp [hα0.ne']
    rw [hexp, rpow_neg_one, div_eq_mul_inv]
  have hint1 : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * (α * t ^ (-(α + 1))))
      (Ioc (0 : ℝ) u0) :=
    (integrableOn_one_sub_exp_mul_rpow_Ioi hα0 hα1).mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ α * t ^ (-α)) (Ioc (0 : ℝ) u0) :=
    (integrableOn_rpow_Ioc_zero (by linarith)).const_mul α
  have hle : (∫ t in Ioc (0 : ℝ) u0, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))) ≤
      ∫ t in Ioc (0 : ℝ) u0, α * t ^ (-α) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    calc (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))
        ≤ t * (α * t ^ (-(α + 1))) :=
          mul_le_mul_of_nonneg_right (one_sub_exp_neg_le t) (by positivity)
      _ = α * (t ^ (1 : ℝ) * t ^ (-(α + 1))) := by rw [rpow_one]; ring
      _ = α * t ^ (-α) := by rw [← rpow_add ht0]; ring_nf
  have heval : (∫ t in Ioc (0 : ℝ) u0, α * t ^ (-α)) = (α / (1 - α)) * u0 ^ (1 - α) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hu0,
      integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith)]
    have hexp : -α + 1 = 1 - α := by ring
    rw [hexp, sub_zero]
    ring
  calc (w ^ α / (n : ℝ)) *
        ∫ t in Ioc (0 : ℝ) u0, (1 - Real.exp (-t)) * (α * t ^ (-(α + 1)))
      ≤ (w ^ α / (n : ℝ)) * ((α / (1 - α)) * u0 ^ (1 - α)) := by
        rw [← heval]
        exact mul_le_mul_of_nonneg_left hle (div_nonneg (rpow_nonneg hw _) hn_pos.le)
    _ = (α / (1 - α)) * (u0 ^ α * u0 ^ (1 - α)) := by rw [← hu0_rpow]; ring
    _ = (α / (1 - α)) * u0 ^ (α + (1 - α)) := by rw [← rpow_add hu0_pos]
    _ = (α / (1 - α)) * w * msmScale n α := by
        have hexp : α + (1 - α) = 1 := by ring
        rw [hexp, rpow_one]
        dsimp [u0]
        ring

/-! ### Subsection I.ii: Binomial Tail Bound and Local Central Limit Approximation -/

private lemma binomial_pmf_mul_exp_le {m k : ℕ} {p t : ℝ} (hk : k ≤ m)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * Real.exp (t * k) ≤
      (p * Real.exp t + (1 - p)) ^ m := by
  have hterm : (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * Real.exp (t * k) =
      (p * Real.exp t) ^ k * (1 - p) ^ (m - k) * (Nat.choose m k : ℝ) := by
    rw [mul_comm t, Real.exp_nat_mul, mul_pow]
    ring
  rw [hterm, add_pow]
  refine Finset.single_le_sum
    (f := fun i ↦ (p * Real.exp t) ^ i * (1 - p) ^ (m - i) * (Nat.choose m i : ℝ))
    (fun i _ ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h1 : 0 ≤ (p * Real.exp t) ^ i := by positivity
  have h2 : 0 ≤ (1 - p) ^ (m - i) := pow_nonneg (sub_nonneg.mpr hp1) _
  positivity

/-- Bernstein-type large-deviation concentration inequality for the binomial mass function
(Supplementary Information equation (S21)): for `0 ≤ k ≤ m`, `0 ≤ p ≤ 1`, and
`0 ≤ Δ ≤ |k - m p|`, `C(m, k) p^k (1 - p)^{m - k} ≤ exp(-Δ^2 / (8 (m p + Δ)))`. -/
theorem binomial_pmf_tail_bound {m k : ℕ} {p Δ : ℝ} (hk : k ≤ m)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ |(k : ℝ) - (m : ℝ) * p|) :
    (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) ≤
      Real.exp (-Δ ^ 2 / (8 * ((m : ℝ) * p + Δ))) := by
  have hmp0 : 0 ≤ (m : ℝ) * p := by positivity
  by_cases hside : (m : ℝ) * p ≤ (k : ℝ)
  · rw [abs_of_nonneg (sub_nonneg.mpr hside)] at hΔ
    set D := (m : ℝ) * p + Δ
    have hD0 : 0 ≤ D := by positivity
    set t := Δ / (4 * D)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      rcases hD0.eq_or_lt with hD_eq | hD_pos
      · have : Δ = 0 := by linarith
        simp [t, this]
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    have hbase : p * Real.exp t + (1 - p) ≤ Real.exp (p * (t + 2 * t ^ 2)) := by
      calc p * Real.exp t + (1 - p)
          ≤ p * (1 + t + 2 * t ^ 2) + (1 - p) := by
            gcongr
            exact exp_le_one_add_add_two_sq ht1
        _ = 1 + p * (t + 2 * t ^ 2) := by ring
        _ ≤ Real.exp (p * (t + 2 * t ^ 2)) := by
            linarith [Real.add_one_le_exp (p * (t + 2 * t ^ 2))]
    have hpow : (p * Real.exp t + (1 - p)) ^ m ≤ Real.exp ((m : ℝ) * p * (t + 2 * t ^ 2)) := by
      calc (p * Real.exp t + (1 - p)) ^ m
          ≤ (Real.exp (p * (t + 2 * t ^ 2))) ^ m :=
            pow_le_pow_left₀ (by positivity) hbase m
        _ = Real.exp ((m : ℝ) * (p * (t + 2 * t ^ 2))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp ((m : ℝ) * p * (t + 2 * t ^ 2)) := by ring_nf
    have hmgf := binomial_pmf_mul_exp_le (t := t) hk hp0 hp1
    have hmul : (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) ≤
        Real.exp (-t * k + (m : ℝ) * p * (t + 2 * t ^ 2)) := by
      have h1 : (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) =
          ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * Real.exp (t * k)) *
            Real.exp (-t * k) := by
        rw [mul_assoc _ _ (Real.exp (-t * k)), ← Real.exp_add]
        have : t * k + -t * k = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      rw [h1, add_comm (-t * k), Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hmgf.trans hpow) (Real.exp_pos _).le
    have hexp_le : -t * k + (m : ℝ) * p * (t + 2 * t ^ 2) ≤ -Δ ^ 2 / (8 * D) := by
      have hk_ge : (m : ℝ) * p + Δ ≤ k := by linarith
      have hstep1 : -t * k + (m : ℝ) * p * (t + 2 * t ^ 2) ≤
          -t * ((m : ℝ) * p + Δ) + (m : ℝ) * p * (t + 2 * t ^ 2) := by
        nlinarith
      have hstep2 : -t * ((m : ℝ) * p + Δ) + (m : ℝ) * p * (t + 2 * t ^ 2) =
          t * (2 * ((m : ℝ) * p) * t - Δ) := by ring
      rcases hD0.eq_or_lt with hD_eq | hD_pos
      · have hΔz : Δ = 0 := by linarith
        simp [t, hΔz]
      · have hquad : 2 * ((m : ℝ) * p) * t ≤ Δ / 2 := by
          dsimp [t]
          have hmpD : (m : ℝ) * p ≤ D := by dsimp [D]; linarith
          calc 2 * ((m : ℝ) * p) * (Δ / (4 * D))
              = ((m : ℝ) * p / D) * (Δ / 2) := by field_simp; ring
            _ ≤ 1 * (Δ / 2) := by
                gcongr
                exact (div_le_one hD_pos).mpr hmpD
            _ = Δ / 2 := one_mul _
        have h4 : -Δ ^ 2 / (8 * D) = t * (Δ / 2 - Δ) := by
          dsimp [t]
          field_simp
          ring
        calc -t * k + (m : ℝ) * p * (t + 2 * t ^ 2)
            ≤ t * (2 * ((m : ℝ) * p) * t - Δ) := by linarith
          _ ≤ t * (Δ / 2 - Δ) := by gcongr
          _ = -Δ ^ 2 / (8 * D) := h4.symm
    exact hmul.trans (Real.exp_le_exp.mpr hexp_le)
  · push Not at hside
    rw [abs_of_neg (sub_neg.mpr hside), neg_sub] at hΔ
    set D := (m : ℝ) * p + Δ
    have hD0 : 0 ≤ D := by positivity
    set s := Δ / (2 * D)
    have hs0 : 0 ≤ s := by positivity
    set t := -s
    have ht0 : t ≤ 0 := neg_nonpos.mpr hs0
    have hbase : p * Real.exp t + (1 - p) ≤ Real.exp (p * (t + t ^ 2)) := by
      calc p * Real.exp t + (1 - p)
          ≤ p * (1 + t + t ^ 2) + (1 - p) := by
            gcongr
            exact exp_le_one_add_add_sq_of_nonpos ht0
        _ = 1 + p * (t + t ^ 2) := by ring
        _ ≤ Real.exp (p * (t + t ^ 2)) := by
            linarith [Real.add_one_le_exp (p * (t + t ^ 2))]
    have hpow : (p * Real.exp t + (1 - p)) ^ m ≤ Real.exp ((m : ℝ) * p * (t + t ^ 2)) := by
      calc (p * Real.exp t + (1 - p)) ^ m
          ≤ (Real.exp (p * (t + t ^ 2))) ^ m :=
            pow_le_pow_left₀ (by positivity) hbase m
        _ = Real.exp ((m : ℝ) * (p * (t + t ^ 2))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp ((m : ℝ) * p * (t + t ^ 2)) := by ring_nf
    have hmgf := binomial_pmf_mul_exp_le (t := t) hk hp0 hp1
    have hmul : (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) ≤
        Real.exp (-t * k + (m : ℝ) * p * (t + t ^ 2)) := by
      have h1 : (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) =
          ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * Real.exp (t * k)) *
            Real.exp (-t * k) := by
        rw [mul_assoc _ _ (Real.exp (-t * k)), ← Real.exp_add]
        have : t * k + -t * k = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      rw [h1, add_comm (-t * k), Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hmgf.trans hpow) (Real.exp_pos _).le
    have hexp_le : -t * k + (m : ℝ) * p * (t + t ^ 2) ≤ -Δ ^ 2 / (8 * D) := by
      have hk_le : (k : ℝ) ≤ (m : ℝ) * p - Δ := by linarith
      have hstep1 : -t * k + (m : ℝ) * p * (t + t ^ 2) ≤
          s * ((m : ℝ) * p - Δ) + (m : ℝ) * p * (-s + s ^ 2) := by
        dsimp [t]
        nlinarith
      have hstep2 : s * ((m : ℝ) * p - Δ) + (m : ℝ) * p * (-s + s ^ 2) =
          s * ((m : ℝ) * p * s - Δ) := by ring
      rcases hD0.eq_or_lt with hD_eq | hD_pos
      · have hΔz : Δ = 0 := by linarith
        simp [s, t, hΔz]
      · have hquad : (m : ℝ) * p * s ≤ Δ / 2 := by
          dsimp [s]
          have hmpD : (m : ℝ) * p ≤ D := by dsimp [D]; linarith
          calc (m : ℝ) * p * (Δ / (2 * D))
              = ((m : ℝ) * p / D) * (Δ / 2) := by field_simp
            _ ≤ 1 * (Δ / 2) := by
                gcongr
                exact (div_le_one hD_pos).mpr hmpD
            _ = Δ / 2 := one_mul _
        have h4 : -Δ ^ 2 / (4 * D) = s * (Δ / 2 - Δ) := by
          dsimp [s]
          field_simp
          ring
        calc -t * k + (m : ℝ) * p * (t + t ^ 2)
            ≤ s * ((m : ℝ) * p * s - Δ) := by linarith
          _ ≤ s * (Δ / 2 - Δ) := by gcongr
          _ = -Δ ^ 2 / (4 * D) := h4.symm
          _ ≤ -Δ ^ 2 / (8 * D) := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity) (by linarith)
    exact hmul.trans (Real.exp_le_exp.mpr hexp_le)

private lemma log_factorial_upper_stirling {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial) ≤
      (n : ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * π) / 2 + 1 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have htel : ∀ N : ℕ, Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) ≤
      (1 / 12) * (1 / (n : ℝ) - 1 / ((n + N : ℕ) : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + N)
      have hnN : (0 : ℝ) < (n + N : ℕ) := by positivity
      have hfrac : 1 / (12 * ((n + N : ℕ) : ℝ) * (((n + N : ℕ) : ℝ) + 1)) =
          (1 / 12) * (1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      have hadd : n + (N + 1) = n + N + 1 := by omega
      rw [hadd]
      linarith
  have hadd_n : Tendsto (fun N : ℕ ↦ n + N) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat n
  have hlim : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (n + N))) atTop
      (𝓝 (Real.log (Real.sqrt π))) :=
    (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd_n)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ (1 / 12 : ℝ) * (1 / (n : ℝ) - 1 / ((n + N : ℕ) : ℝ)))
      atTop (𝓝 ((1 / 12 : ℝ) * (1 / (n : ℝ) - 0))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
    exact tendsto_one_div_atTop_nhds_zero_nat.comp hadd_n
  have hbound :
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt π) ≤ 1 / (12 * (n : ℝ)) := by
    have hle := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hlim) hlim_rhs
      (Eventually.of_forall htel)
    have h1 : (1 / 12 : ℝ) * (1 / (n : ℝ) - 0) = 1 / (12 * (n : ℝ)) := by ring
    linarith
  have hformula := Stirling.log_stirlingSeq_formula n
  have hsqrt : Real.log (Real.sqrt π) = Real.log π / 2 := Real.log_sqrt Real.pi_pos.le
  have hlog2pi : Real.log (2 * π) = Real.log 2 + Real.log π :=
    Real.log_mul (by positivity) Real.pi_pos.ne'
  have hlog2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n :=
    Real.log_mul (by positivity) hn_pos.ne'
  have hlogne : Real.log ((n : ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hformula, hsqrt, hlog2n, hlogne] at hbound
  rw [hlog2pi]
  linarith

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu1 : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  have hpos : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlow : u / (1 + u) ≤ Real.log (1 + u) := by
    have h1 : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [hpos.ne']
      ring
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0]
      have : 0 ≤ u / (1 + u) := div_nonneg hu0 hpos.le
      linarith
    · push Not at hu0
      rw [abs_of_neg hu0]
      have hdiv : 2 * u ≤ u / (1 + u) := by
        rw [le_div_iff₀ hpos]
        nlinarith
      linarith
  · exact hup.trans (by linarith [le_abs_self u, abs_nonneg u])

private lemma abs_one_add_mul_log_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  set g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - (t + t ^ 2 / 2)
  have hderiv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt g (Real.log (1 + t) - t) t := by
    intro t ht
    have htpos : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      convert h1.log htpos.ne' using 1
      ring
    have h3 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa [pow_one] using ((hasDerivAt_pow 2 t).div_const 2)
      exact (hasDerivAt_id t).add hp
    convert (h1.mul h2).sub h3 using 1
    have hmul : (1 + t) * (1 + t)⁻¹ = 1 := mul_inv_cancel₀ htpos.ne'
    simp only [one_mul, hmul]
    ring
  have hbound_deriv : ∀ t ∈ segment ℝ 0 u, ‖Real.log (1 + t) - t‖ ≤ 2 * |u| ^ 2 := by
    intro t ht
    rw [segment_eq_image'] at ht
    rcases ht with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    simp only [sub_zero, smul_eq_mul, zero_add]
    have htabs : |θ * u| ≤ |u| := by
      rw [abs_mul, abs_of_nonneg hθ0]
      exact mul_le_of_le_one_left (abs_nonneg u) hθ1
    have ht12 : |θ * u| ≤ 1 / 2 := htabs.trans hu
    have htpos : 0 < 1 + θ * u := by linarith [(abs_le.mp ht12).1]
    have hup : Real.log (1 + θ * u) - θ * u ≤ 0 := by
      linarith [Real.log_le_sub_one_of_pos htpos]
    have hlow : -2 * (θ * u) ^ 2 ≤ Real.log (1 + θ * u) - θ * u := by
      have h1 : Real.log ((1 + θ * u)⁻¹) ≤ (1 + θ * u)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
      rw [Real.log_inv] at h1
      have h2 : 1 - (1 + θ * u)⁻¹ - θ * u = -(θ * u) ^ 2 / (1 + θ * u) := by
        field_simp [htpos.ne']
        ring
      have h3 : -2 * (θ * u) ^ 2 ≤ -(θ * u) ^ 2 / (1 + θ * u) := by
        rw [le_div_iff₀ htpos]
        nlinarith [sq_nonneg (θ * u), (abs_le.mp ht12).1]
      linarith
    rw [Real.norm_eq_abs, abs_le]
    have hsq : (θ * u) ^ 2 ≤ |u| ^ 2 := by
      rw [← sq_abs (θ * u)]
      exact pow_le_pow_left₀ (abs_nonneg _) htabs 2
    exact ⟨by linarith, by linarith [sq_nonneg |u|]⟩
  have hconv : Convex ℝ (Icc (-(1 / 2 : ℝ)) (1 / 2)) := convex_Icc _ _
  have h0mem : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have humem : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp hu
  have hmvt := (convex_segment (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t (hconv.segment_subset h0mem humem ht)).hasDerivWithinAt)
    hbound_deriv (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  calc |g u| ≤ 2 * |u| ^ 2 * |u| := hmvt
    _ = 2 * |u| ^ 3 := by ring

/-- Quantitative local central limit approximation for the binomial probability mass function
(Supplementary Information equation `Bin-LCLT-pre`): for `0 < k < m`, `0 < p < 1`, and
`|k - m p| ≤ (1 / 2) m min(p, 1 - p)`, `C(m, k) p^k (1 - p)^{m - k}` lies within a
multiplicative factor `exp(± err)` of the Gaussian density
`(2π m p (1 - p))^{-1/2} exp(-(k - m p)^2 / (2 m p (1 - p)))`. -/
theorem binomial_pmf_local_limit {m k : ℕ} {p : ℝ} (hk0 : 0 < k) (hkm : k < m)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hdev1 : |(k : ℝ) - (m : ℝ) * p| ≤ (m : ℝ) * p / 2)
    (hdev2 : |(k : ℝ) - (m : ℝ) * p| ≤ (m : ℝ) * (1 - p) / 2) :
    let err :=
      1 / (12 * (m : ℝ)) + 1 / (12 * (k : ℝ)) + 1 / (12 * ((m - k : ℕ) : ℝ)) +
        |(k : ℝ) - (m : ℝ) * p| / ((m : ℝ) * p) +
        |(k : ℝ) - (m : ℝ) * p| / ((m : ℝ) * (1 - p)) +
        2 * |(k : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * p) ^ 2 +
        2 * |(k : ℝ) - (m : ℝ) * p| ^ 3 / ((m : ℝ) * (1 - p)) ^ 2
    Real.exp (-err) *
        ((2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((k : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p)))) ≤
      (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) ∧
    (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) ≤
      Real.exp err *
        ((2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((k : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p)))) := by
  intro err
  have hm0 : 0 < m := hk0.trans hkm
  have hmk0 : 0 < m - k := Nat.sub_pos_of_lt hkm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmkR : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr hmk0
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hmk_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm.le
  set μ := (m : ℝ) * p
  set ν := (m : ℝ) * (1 - p)
  have hμ : 0 < μ := mul_pos hmR hp0
  have hν : 0 < ν := mul_pos hmR hq
  set x := (k : ℝ) - μ
  set δ := x / μ
  set δ' := -x / ν
  have hδ_abs : |δ| ≤ 1 / 2 := by
    dsimp [δ, x]
    rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
    linarith
  have hδ'_abs : |δ'| ≤ 1 / 2 := by
    dsimp [δ', x]
    rw [abs_div, abs_neg, abs_of_pos hν, div_le_iff₀ hν]
    linarith
  have hk_eq : (k : ℝ) = μ * (1 + δ) := by
    dsimp [δ, x]
    field_simp [hμ.ne']
    ring
  have hmk_eq : ((m - k : ℕ) : ℝ) = ν * (1 + δ') := by
    rw [hmk_cast]
    dsimp [δ', x, μ, ν]
    field_simp [hν.ne']
    ring
  set pmf := (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)
  set gauss := (2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((k : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p)))
  have hpmf_pos : 0 < pmf := by
    dsimp [pmf]
    have hch : (0 : ℝ) < Nat.choose m k := Nat.cast_pos.mpr (Nat.choose_pos hkm.le)
    positivity
  have hgauss_pos : 0 < gauss := by
    dsimp [gauss]
    positivity
  have hchoose : (Nat.choose m k : ℝ) =
      (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm.le
  have hlog_pmf : Real.log pmf =
      Real.log m.factorial - Real.log k.factorial - Real.log (m - k).factorial +
        (k : ℝ) * Real.log p + ((m - k : ℕ) : ℝ) * Real.log (1 - p) := by
    dsimp [pmf]
    rw [hchoose, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    ring
  have hlog_gauss : Real.log gauss =
      -(Real.log (2 * π) + Real.log m + Real.log p + Real.log (1 - p)) / 2 -
        x ^ 2 / (2 * (m : ℝ) * p * (1 - p)) := by
    dsimp [gauss, x, μ]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_exp,
      Real.log_mul (by positivity) hq.ne',
      Real.log_mul (by positivity) hp0.ne',
      Real.log_mul (by positivity) hmR.ne']
    ring
  have hStir_m_lo := Stirling.le_log_factorial_stirling hm0.ne'
  have hStir_m_hi := log_factorial_upper_stirling hm0.ne'
  have hStir_k_lo := Stirling.le_log_factorial_stirling hk0.ne'
  have hStir_k_hi := log_factorial_upper_stirling hk0.ne'
  have hStir_mk_lo := Stirling.le_log_factorial_stirling hmk0.ne'
  have hStir_mk_hi := log_factorial_upper_stirling hmk0.ne'
  have hlog_k_div : Real.log (k : ℝ) = Real.log μ + Real.log (1 + δ) := by
    rw [hk_eq, Real.log_mul hμ.ne' (by linarith [(abs_le.mp hδ_abs).1])]
  have hlog_mk_div : Real.log ((m - k : ℕ) : ℝ) = Real.log ν + Real.log (1 + δ') := by
    rw [hmk_eq, Real.log_mul hν.ne' (by linarith [(abs_le.mp hδ'_abs).1])]
  have hlog_μ : Real.log μ = Real.log m + Real.log p := Real.log_mul hmR.ne' hp0.ne'
  have hlog_ν : Real.log ν = Real.log m + Real.log (1 - p) := Real.log_mul hmR.ne' hq.ne'
  have hid_main :
      ((m : ℝ) * Real.log m - m + Real.log m / 2 + Real.log (2 * π) / 2) -
        ((k : ℝ) * Real.log k - k + Real.log k / 2 + Real.log (2 * π) / 2) -
        (((m - k : ℕ) : ℝ) * Real.log ((m - k : ℕ) : ℝ) - ((m - k : ℕ) : ℝ) +
          Real.log ((m - k : ℕ) : ℝ) / 2 + Real.log (2 * π) / 2) +
        (k : ℝ) * Real.log p + ((m - k : ℕ) : ℝ) * Real.log (1 - p) -
        Real.log gauss =
      -(Real.log (1 + δ) / 2 + Real.log (1 + δ') / 2 +
        μ * ((1 + δ) * Real.log (1 + δ) - (δ + δ ^ 2 / 2)) +
        ν * ((1 + δ') * Real.log (1 + δ') - (δ' + δ' ^ 2 / 2))) := by
    have hcast_sum : (m : ℝ) - (k : ℝ) - ((m - k : ℕ) : ℝ) = 0 := by rw [hmk_cast]; ring
    have hlin : μ * δ + ν * δ' = 0 := by
      dsimp [δ, δ']
      field_simp [hμ.ne', hν.ne']
      ring
    have hquad : μ * (δ ^ 2 / 2) + ν * (δ' ^ 2 / 2) = x ^ 2 / (2 * (m : ℝ) * p * (1 - p)) := by
      dsimp [δ, δ', μ, ν]
      field_simp [hmR.ne', hp0.ne', hq.ne']
      ring
    rw [hlog_gauss, hlog_k_div, hlog_mk_div, hlog_μ, hlog_ν]
    have hk_subst : (k : ℝ) * (Real.log m + Real.log p + Real.log (1 + δ)) =
        (k : ℝ) * (Real.log m + Real.log p) + μ * ((1 + δ) * Real.log (1 + δ)) := by
      rw [hk_eq]
      ring
    have hmk_subst : ((m - k : ℕ) : ℝ) * (Real.log m + Real.log (1 - p) + Real.log (1 + δ')) =
        ((m - k : ℕ) : ℝ) * (Real.log m + Real.log (1 - p)) +
          ν * ((1 + δ') * Real.log (1 + δ')) := by
      rw [hmk_eq]
      ring
    rw [hk_subst, hmk_subst]
    have h1 : (m : ℝ) - (k : ℝ) - ((m - k : ℕ) : ℝ) = 0 := hcast_sum
    linear_combination (Real.log m - 1) * h1 - hlin - hquad
  have hrem_abs :
      |Real.log (1 + δ) / 2 + Real.log (1 + δ') / 2 +
        μ * ((1 + δ) * Real.log (1 + δ) - (δ + δ ^ 2 / 2)) +
        ν * ((1 + δ') * Real.log (1 + δ') - (δ' + δ' ^ 2 / 2))| ≤
      |(k : ℝ) - (m : ℝ) * p| / μ + |(k : ℝ) - (m : ℝ) * p| / ν +
        2 * |(k : ℝ) - (m : ℝ) * p| ^ 3 / μ ^ 2 +
        2 * |(k : ℝ) - (m : ℝ) * p| ^ 3 / ν ^ 2 := by
    have h1 := abs_log_one_add_le hδ_abs
    have h2 := abs_log_one_add_le hδ'_abs
    have h3 := abs_one_add_mul_log_sub_le hδ_abs
    have h4 := abs_one_add_mul_log_sub_le hδ'_abs
    have hδ_eq : |δ| = |(k : ℝ) - (m : ℝ) * p| / μ := by
      dsimp [δ, x, μ]
      rw [abs_div, abs_of_pos hμ]
    have hδ'_eq : |δ'| = |(k : ℝ) - (m : ℝ) * p| / ν := by
      dsimp [δ', x, μ]
      rw [abs_div, abs_neg, abs_of_pos hν]
    have hμ_cube : μ * (2 * |δ| ^ 3) = 2 * |(k : ℝ) - (m : ℝ) * p| ^ 3 / μ ^ 2 := by
      rw [hδ_eq]
      field_simp [hμ.ne']
    have hν_cube : ν * (2 * |δ'| ^ 3) = 2 * |(k : ℝ) - (m : ℝ) * p| ^ 3 / ν ^ 2 := by
      rw [hδ'_eq]
      field_simp [hν.ne']
    calc |Real.log (1 + δ) / 2 + Real.log (1 + δ') / 2 +
            μ * ((1 + δ) * Real.log (1 + δ) - (δ + δ ^ 2 / 2)) +
            ν * ((1 + δ') * Real.log (1 + δ') - (δ' + δ' ^ 2 / 2))|
        ≤ |Real.log (1 + δ) / 2| + |Real.log (1 + δ') / 2| +
            |μ * ((1 + δ) * Real.log (1 + δ) - (δ + δ ^ 2 / 2))| +
            |ν * ((1 + δ') * Real.log (1 + δ') - (δ' + δ' ^ 2 / 2))| := by
          grw [abs_add_le, abs_add_le, abs_add_le]
      _ = |Real.log (1 + δ)| / 2 + |Real.log (1 + δ')| / 2 +
            μ * |(1 + δ) * Real.log (1 + δ) - (δ + δ ^ 2 / 2)| +
            ν * |(1 + δ') * Real.log (1 + δ') - (δ' + δ' ^ 2 / 2)| := by
          rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_mul, abs_of_pos hμ, abs_mul, abs_of_pos hν]
      _ ≤ (2 * |δ|) / 2 + (2 * |δ'|) / 2 + μ * (2 * |δ| ^ 3) + ν * (2 * |δ'| ^ 3) := by
          gcongr
      _ = |(k : ℝ) - (m : ℝ) * p| / μ + |(k : ℝ) - (m : ℝ) * p| / ν +
            2 * |(k : ℝ) - (m : ℝ) * p| ^ 3 / μ ^ 2 +
            2 * |(k : ℝ) - (m : ℝ) * p| ^ 3 / ν ^ 2 := by
          rw [hμ_cube, hν_cube, hδ_eq, hδ'_eq]
          ring
  have hlog_diff_abs : |Real.log pmf - Real.log gauss| ≤ err := by
    rw [abs_le]
    have hrem_bounds := abs_le.mp hrem_abs
    refine ⟨?_, ?_⟩
    · dsimp [err, μ, ν] at *
      linarith
    · dsimp [err, μ, ν] at *
      linarith
  have hdiff_bounds := abs_le.mp hlog_diff_abs
  refine ⟨?_, ?_⟩
  · have h1 : Real.log (Real.exp (-err) * gauss) ≤ Real.log pmf := by
      rw [Real.log_mul (Real.exp_pos _).ne' hgauss_pos.ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (mul_pos (Real.exp_pos _) hgauss_pos) hpmf_pos).mp h1
  · have h1 : Real.log pmf ≤ Real.log (Real.exp err * gauss) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hgauss_pos.ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff hpmf_pos (mul_pos (Real.exp_pos _) hgauss_pos)).mp h1

end Papers.arxiv_2603_13159
