module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni J. Takalo, "Prime-Weighted
   Interference Patterns Inspired by the Euler Product", arXiv:2602.21719,
   https://arxiv.org/abs/2602.21719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21719.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bohr Mean-Square Limits and Random-Phase Slope Expectation

This module formalizes the unconditional Bohr time-averaged mean-square limits and the exact
independent random-phase expectation from Section 5 of Jouni J. Takalo, *Prime-Weighted
Interference Patterns Inspired by the Euler Product* (`arXiv:2602.21719`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_21719.tendsto_bohrMeanSq_deriv_rawPrimeCosSignal`: unconditional Bohr
  time-averaged mean-square limit `lim_{T → ∞} T⁻¹ ∫_0^T (S'_{P,x}(t))^2 dt = rmsSlopeSq P x`.
* `Papers.arxiv_2602_21719.tendsto_bohrMeanSq_rawPrimeCosSignal`: unconditional Bohr
  time-averaged mean-square limit `lim_{T → ∞} T⁻¹ ∫_0^T (S_{P,x}(t))^2 dt = (1/2) * B_P(x)`.
* `Papers.arxiv_2602_21719.integral_randomPhaseSlope_sq`: exact product-measure random-phase
  expectation `(1 / 2) * ∑_{p ≤ P} p^{-2x} (log p)^2` over independent uniform phases on
  `(0, 2π]`.

## Source correspondence

* Section 5, Proposition 3 (Bohr mean-square limits and random-phase expectation):
  `Manuscript_1.tex`, lines 141–172.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21719

open Filter Finset MeasureTheory
open scoped Topology

section BohrMeanSquare

private lemma tendsto_bohrMean_cos (ω : ℝ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t * ω)) atTop
      (𝓝 (if ω = 0 then 1 else 0)) := by
  by_cases hω : ω = 0
  · subst hω
    simp only [↓reduceIte, mul_zero, Real.cos_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
    exact tendsto_nhds_of_eventually_eq
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ inv_mul_cancel₀ hT.ne')
  · simp only [hω, ↓reduceIte]
    have hEq : (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t * ω)) =ᶠ[atTop]
        fun T : ℝ ↦ Real.sin (T * ω) / (T * ω) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
      have hint : ω * ∫ t in (0 : ℝ)..T, Real.cos (t * ω) = Real.sin (T * ω) := by
        rw [intervalIntegral.mul_integral_comp_mul_right, zero_mul, integral_cos, Real.sin_zero,
          sub_zero]
      rw [← mul_div_cancel_left₀ (∫ t in (0 : ℝ)..T, Real.cos (t * ω)) hω, hint]; ring
    rw [tendsto_congr' hEq]
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_id.atTop_mul_const (abs_pos.mpr hω)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hT]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_nonneg hT.le (abs_nonneg ω))

private lemma tendsto_bohrMean_trig_pair {trig : ℝ → ℝ} (s : ℝ)
    (hId : ∀ α β t : ℝ, trig (t * α) * trig (t * β) =
      (1 / 2 : ℝ) * (Real.cos (t * (α - β)) + s * Real.cos (t * (α + β))))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, trig (t * α) * trig (t * β)) atTop
      (𝓝 (if α = β then (1 / 2 : ℝ) else 0)) := by
  have hFun : (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, trig (t * α) * trig (t * β)) =
      fun T : ℝ ↦ (1 / 2 : ℝ) * ((T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t * (α - β))) +
        s * (T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t * (α + β)))) := by
    ext T; simp_rw [hId α β]
    have hc1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t * (α - β))) volume 0 T :=
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T
    have hc2 : IntervalIntegrable (fun t : ℝ ↦ s * Real.cos (t * (α + β))) volume 0 T :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul
        continuous_const))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const_mul]; ring
  rw [hFun]
  have ht2 := tendsto_bohrMean_cos (α + β)
  simp only [(add_pos hα hβ).ne', ↓reduceIte] at ht2
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    ((tendsto_bohrMean_cos (α - β)).add ((tendsto_const_nhds (x := s)).mul ht2))
  by_cases hab : α = β <;> simp_all [sub_ne_zero.mpr]

private lemma log_pos_of_mem_primesLE {n p : ℕ} (hp : p ∈ Nat.primesLE n) :
    0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt)

private lemma log_injOn_primesLE (n : ℕ) :
    Set.InjOn (fun p : ℕ ↦ Real.log (p : ℝ)) (Nat.primesLE n) := fun p hp q hq hlog ↦
  Nat.cast_injective (Real.log_injOn_pos
    (Set.mem_Ioi.mpr (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos))
    (Set.mem_Ioi.mpr (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos)) hlog)

private lemma tendsto_bohrMeanSq_trigSum {n : ℕ} (a : ℕ → ℝ) (trig : ℝ → ℝ)
    (hcont : Continuous trig)
    (htrig : ∀ α β : ℝ, 0 < α → 0 < β →
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, trig (t * α) * trig (t * β)) atTop
        (𝓝 (if α = β then (1 / 2 : ℝ) else 0))) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (∑ p ∈ Nat.primesLE n, a p * trig (t * Real.log (p : ℝ))) ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ p ∈ Nat.primesLE n, a p ^ 2)) := by
  set S : Finset ℕ := Nat.primesLE n
  have hExpand : ∀ T : ℝ,
      T⁻¹ * ∫ t in (0 : ℝ)..T, (∑ p ∈ S, a p * trig (t * Real.log (p : ℝ))) ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S, (a p * a q) *
          (T⁻¹ * ∫ t in (0 : ℝ)..T,
            trig (t * Real.log (p : ℝ)) * trig (t * Real.log (q : ℝ))) := by
    intro T
    have hcongr : ∫ t in (0 : ℝ)..T, (∑ p ∈ S, a p * trig (t * Real.log (p : ℝ))) ^ 2 =
        ∫ t in (0 : ℝ)..T, ∑ p ∈ S, ∑ q ∈ S,
          (a p * a q) * (trig (t * Real.log (p : ℝ)) * trig (t * Real.log (q : ℝ))) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun q _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
      · intro q _
        exact (continuous_const.mul ((hcont.comp (continuous_id.mul continuous_const)).mul
          (hcont.comp (continuous_id.mul continuous_const)))).intervalIntegrable 0 T
    · intro p _
      refine (continuous_finsetSum _ fun q _ ↦ ?_).intervalIntegrable 0 T
      exact continuous_const.mul ((hcont.comp (continuous_id.mul continuous_const)).mul
        (hcont.comp (continuous_id.mul continuous_const)))
  simp_rw [hExpand]
  have hlim : Tendsto (fun T : ℝ ↦
      ∑ p ∈ S, ∑ q ∈ S, (a p * a q) *
        (T⁻¹ * ∫ t in (0 : ℝ)..T, trig (t * Real.log (p : ℝ)) * trig (t * Real.log (q : ℝ))))
      atTop (𝓝 (∑ p ∈ S, ∑ q ∈ S, (a p * a q) *
        (if Real.log (p : ℝ) = Real.log (q : ℝ) then (1 / 2 : ℝ) else 0))) :=
    tendsto_finsetSum _ fun p hp ↦ tendsto_finsetSum _ fun q hq ↦ tendsto_const_nhds.mul
      (htrig _ _ (log_pos_of_mem_primesLE hp) (log_pos_of_mem_primesLE hq))
  have hSum : (1 / 2 : ℝ) * ∑ p ∈ S, a p ^ 2 = ∑ p ∈ S, ∑ q ∈ S, (a p * a q) *
      (if Real.log (p : ℝ) = Real.log (q : ℝ) then (1 / 2 : ℝ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hite : ∀ q ∈ S,
        (a p * a q) * (if Real.log (p : ℝ) = Real.log (q : ℝ) then (1 / 2 : ℝ) else 0) =
          if q = p then (a p * a p) * (1 / 2 : ℝ) else 0 := fun q hq ↦ by
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, show Real.log (p : ℝ) ≠ Real.log (q : ℝ) from
          fun h ↦ hqp (log_injOn_primesLE n hp hq h).symm]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
    simp only [hp, ↓reduceIte]; ring
  rwa [hSum]

/-- Exact unconditional Bohr mean-square limit for the derivative of the raw prime cosine signal:
`T⁻¹ * ∫_0^T (S'_{P,x}(t))^2 dt → rmsSlopeSq P x` as `T → ∞`. -/
theorem tendsto_bohrMeanSq_deriv_rawPrimeCosSignal (P x : ℝ) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (deriv (rawPrimeCosSignal P x) t) ^ 2)
      atTop (𝓝 (rmsSlopeSq P x)) := by
  let a : ℕ → ℝ := fun p ↦ (p : ℝ) ^ (-x) * Real.log (p : ℝ)
  have h := tendsto_bohrMeanSq_trigSum (n := ⌊P⌋₊) a Real.sin Real.continuous_sin
    fun α β hα hβ ↦ tendsto_bohrMean_trig_pair (-1) (fun u v t ↦ by
      have hh := Real.two_mul_sin_mul_sin (t * u) (t * v)
      rw [show t * u - t * v = t * (u - v) by ring,
        show t * u + t * v = t * (u + v) by ring] at hh
      linarith) hα hβ
  have hEq : (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (deriv (rawPrimeCosSignal P x) t) ^ 2) =
      fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (∑ p ∈ Nat.primesLE ⌊P⌋₊, a p * Real.sin (t * Real.log (p : ℝ))) ^ 2 := by
    ext T; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [deriv_rawPrimeCosSignal, rawPrimeCosSignalSlope_def, neg_sq]
  have hSum : (1 / 2 : ℝ) * ∑ p ∈ Nat.primesLE ⌊P⌋₊, a p ^ 2 = rmsSlopeSq P x := by
    rw [rmsSlopeSq_def]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-x)) 2, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 2; push_cast; ring
  rw [← hEq, hSum] at h; exact h

/-- Exact unconditional Bohr mean-square limit for the raw prime cosine signal:
`T⁻¹ * ∫_0^T (S_{P,x}(t))^2 dt → (1 / 2) * sqAmplitudeBudget P x` as `T → ∞`. -/
theorem tendsto_bohrMeanSq_rawPrimeCosSignal (P x : ℝ) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (rawPrimeCosSignal P x t) ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * sqAmplitudeBudget P x)) := by
  let a : ℕ → ℝ := fun p ↦ (p : ℝ) ^ (-x)
  have h := tendsto_bohrMeanSq_trigSum (n := ⌊P⌋₊) a Real.cos Real.continuous_cos
    fun α β hα hβ ↦ tendsto_bohrMean_trig_pair 1 (fun u v t ↦ by
      have hh := Real.two_mul_cos_mul_cos (t * u) (t * v)
      rw [show t * u - t * v = t * (u - v) by ring,
        show t * u + t * v = t * (u + v) by ring] at hh
      linarith) hα hβ
  have hEq : (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (rawPrimeCosSignal P x t) ^ 2) =
      fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (∑ p ∈ Nat.primesLE ⌊P⌋₊, a p * Real.cos (t * Real.log (p : ℝ))) ^ 2 := by
    ext T
    dsimp only [a]
    rfl
  have hSum : (1 / 2 : ℝ) * ∑ p ∈ Nat.primesLE ⌊P⌋₊, a p ^ 2 =
      (1 / 2 : ℝ) * sqAmplitudeBudget P x := by
    rw [sqAmplitudeBudget_def]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [a]
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-x)) 2, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1; push_cast; ring
  rw [← hEq, hSum] at h; exact h

end BohrMeanSquare

section RandomPhaseExpectation

/-- Under independent uniformly distributed prime phases `φ_p ∈ (0, 2π]`, the expected squared
random-phase slope equals `rmsSlopeSq P x`. -/
theorem integral_randomPhaseSlope_sq (P x : ℝ) :
    ∫ φ : Nat.primesLE ⌊P⌋₊ → ℝ,
      (-∑ p : Nat.primesLE ⌊P⌋₊,
        ((p : ℕ) : ℝ) ^ (-x) * Real.log ((p : ℕ) : ℝ) * Real.sin (φ p)) ^ 2
      ∂(Measure.pi (fun _ : Nat.primesLE ⌊P⌋₊ ↦
        TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) =
      rmsSlopeSq P x := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set S : Finset ℕ := Nat.primesLE ⌊P⌋₊
  set ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
  set μ : Measure (S → ℝ) := Measure.pi (fun _ : S ↦ ν)
  set a : S → ℝ := fun p ↦ ((p : ℕ) : ℝ) ^ (-x) * Real.log ((p : ℕ) : ℝ)
  have hInt : ∀ p q : S,
      Integrable (fun φ : S → ℝ ↦ (a p * a q) * (Real.sin (φ p) * Real.sin (φ q))) μ := by
    intro p q
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (continuous_const.mul
      ((Real.continuous_sin.comp (continuous_apply p)).mul
        (Real.continuous_sin.comp (continuous_apply q))))) |a p * a q|
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.sin (φ p)), abs_nonneg (Real.sin (φ q)),
      Real.abs_sin_le_one (φ p), Real.abs_sin_le_one (φ q)]
  have hExpand : (fun φ : S → ℝ ↦ (-∑ p : S, a p * Real.sin (φ p)) ^ 2) =
      fun φ : S → ℝ ↦ ∑ p : S, ∑ q : S, (a p * a q) * (Real.sin (φ p) * Real.sin (φ q)) := by
    ext φ; rw [neg_sq, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hExpand, integral_finsetSum Finset.univ (fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hInt p q)]
  have hInner : ∀ p : S,
      ∫ φ : S → ℝ, ∑ q : S, (a p * a q) * (Real.sin (φ p) * Real.sin (φ q)) ∂μ =
        ∑ q : S, ∫ φ : S → ℝ, (a p * a q) * (Real.sin (φ p) * Real.sin (φ q)) ∂μ :=
    fun p ↦ integral_finsetSum Finset.univ fun q _ ↦ hInt p q
  simp_rw [hInner]
  have hTerm : ∀ p q : S,
      ∫ φ : S → ℝ, (a p * a q) * (Real.sin (φ p) * Real.sin (φ q)) ∂μ =
        if q = p then (a p * a p) * (1 / 2 : ℝ) else 0 := by
    intro p q; rw [integral_const_mul]
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte]
      have heq : (fun φ : S → ℝ ↦ Real.sin (φ q) * Real.sin (φ q)) =
          fun φ : S → ℝ ↦ (fun θ : ℝ ↦ Real.sin θ ^ 2) (φ q) := by ext φ; ring
      rw [heq, integral_comp_eval (X := fun _ : S ↦ ℝ) (i := q) (f := fun θ : ℝ ↦ Real.sin θ ^ 2)
        (μ := fun _ : S ↦ ν) (Continuous.aestronglyMeasurable (by fun_prop)),
        TauCeti.Probability.integral_uniformMeasure hpi, sub_zero, smul_eq_mul, integral_sin_sq,
        Real.sin_zero, Real.sin_two_pi]
      congr 1; field_simp [Real.pi_ne_zero]; ring
    · simp only [hqp, ite_false]
      set g : S → ℝ → ℝ := fun i θ ↦
        if i = p then Real.sin θ else if i = q then Real.sin θ else 1
      have hprod : (fun φ : S → ℝ ↦ Real.sin (φ p) * Real.sin (φ q)) =
          fun φ : S → ℝ ↦ ∏ i : S, g i (φ i) := by
        ext φ
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (φ i)) (Finset.mem_univ p),
          ← Finset.mul_prod_erase (Finset.univ.erase p) (fun i ↦ g i (φ i))
            (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)]
        have hgp : g p (φ p) = Real.sin (φ p) := by simp [g]
        have hgq : g q (φ q) = Real.sin (φ q) := by simp [g, hqp]
        have hrest : ∏ i ∈ (Finset.univ.erase p).erase q, g i (φ i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
        rw [hgp, hgq, hrest, mul_one]
      rw [hprod, integral_fintype_prod_eq_prod g]
      have hzero : ∏ i : S, ∫ θ, g i θ ∂ν = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
        have hgp : g p = Real.sin := by ext θ; simp [g]
        rw [hgp, TauCeti.Probability.integral_uniformMeasure hpi, sub_zero, smul_eq_mul,
          integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self, mul_zero]
      rw [hzero, mul_zero]
  simp_rw [hTerm, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [rmsSlopeSq_def, ← Finset.sum_coe_sort S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [a]
  have hrpow : (((p : ℕ) : ℝ) ^ (-x)) ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * x)) := by
    rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-x)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring
  calc ((p : ℕ) : ℝ) ^ (-x) * Real.log ((p : ℕ) : ℝ) *
          (((p : ℕ) : ℝ) ^ (-x) * Real.log ((p : ℕ) : ℝ)) * (1 / 2 : ℝ)
      = (1 / 2 : ℝ) * (((((p : ℕ) : ℝ) ^ (-x)) ^ 2) * (Real.log ((p : ℕ) : ℝ)) ^ 2) := by ring
    _ = (1 / 2 : ℝ) * (((p : ℕ) : ℝ) ^ (-(2 * x)) * (Real.log ((p : ℕ) : ℝ)) ^ 2) := by rw [hrpow]

end RandomPhaseExpectation

end Papers.arxiv_2602_21719
