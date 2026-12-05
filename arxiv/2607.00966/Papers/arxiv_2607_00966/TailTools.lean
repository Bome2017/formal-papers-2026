module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Kraizberg, "Dynamic Averaging on
   Regular Graphs", arXiv:2607.00966, https://arxiv.org/abs/2607.00966. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GenericChaining.PartitionBridge
public import PaperLib.Probability.GenericChaining.GammaAlpha
public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Tail, Chaining, and Moment Tools for Dynamic Averaging on Regular Graphs

Analytic tail bounds, mixed-tail generic chaining inequalities, fourth-moment tail integration, and
Paley-Zygmund-type support probability lower bounds used across the formalization of
*Dynamic Averaging on Regular Graphs* (`arXiv:2607.00966`, under standard Lean axioms).

## Main declarations

- **Elementary exponential and logarithmic bounds**:
  `Papers.arxiv_2607_00966.exp_le_one_add_add_sq`,
  `Papers.arxiv_2607_00966.exp_neg_four_mul_le_one_sub_two_mul`,
  `Papers.arxiv_2607_00966.log_le_two_mul_sqrt`,
  `Papers.arxiv_2607_00966.harmonic_sum_le_one_add_log`.
- **Mixed-tail generic chaining**:
  `Papers.arxiv_2607_00966.mixed_generic_chaining_integrable`,
  `Papers.arxiv_2607_00966.mixed_generic_chaining`,
  `Papers.arxiv_2607_00966.exists_mixed_generic_chaining`.
- **Fourth-moment and support lower bounds**:
  `Papers.arxiv_2607_00966.fourth_moment_le_of_mixed_tail`,
  `Papers.arxiv_2607_00966.prob_ge_one_ge_sq_integral_div_integral_sq`.

## Source correspondence

Corresponds to `mainReg.tex`:
- Section 3.3: mixed-tail generic chaining expectation and
  integrability inequalities over a finite index set.
- Section 3.4: quadratic exponential bound `exp y ≤ 1 + y + y^2` for
  `|y| ≤ 1/2`.
- Section 4.3: fourth-moment integral bound from mixed sub-Gaussian /
  sub-exponential tails and second-moment support lower bound via Cauchy-Schwarz.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2607_00966

/-! ### 1. Elementary Analytic Exponential and Logarithmic Bounds -/

section ElementaryBounds

/-- Quadratic exponential upper bound `exp y ≤ 1 + y + y^2` for `|y| ≤ 1 / 2`. -/
theorem exp_le_one_add_add_sq {y : ℝ} (hy : |y| ≤ 1 / 2) :
    Real.exp y ≤ 1 + y + y ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (by linarith : |y| ≤ 1)
  linarith [(abs_le.mp h).2]

/-- Convexity exponential lower-slope bound `exp (-4 * x) ≤ 1 - 2 * x` on `[0, 1 / 4]`. -/
theorem exp_neg_four_mul_le_one_sub_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.exp (-4 * x) ≤ 1 - 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - 4 * x) (by linarith : 0 ≤ 4 * x) (by ring)
  simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
  have hexp : Real.exp (-1) ≤ 1 / 2 := Real.exp_neg_one_lt_half.le
  rw [show (-4 * x : ℝ) = -(4 * x) by ring]
  nlinarith

/-- Square-root upper bound `log x ≤ 2 * sqrt x` for `1 ≤ x`. -/
theorem log_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog : Real.log x = Real.log (Real.sqrt x) + Real.log (Real.sqrt x) := by
    rw [← Real.log_mul hs_pos.ne' hs_pos.ne', Real.mul_self_sqrt hx_pos.le]
  linarith [Real.log_le_sub_one_of_pos hs_pos]

/-- Harmonic sum upper bound `∑ r ∈ Icc 1 m, (r : ℝ)⁻¹ ≤ 1 + log m` for `1 ≤ m`. -/
theorem harmonic_sum_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹ ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ = 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hk1_pos.ne']
      ring
    push_cast at hinv hlog ih ⊢
    linarith

end ElementaryBounds

/-! ### 2. Mixed-Tail Generic Chaining -/

section GenericChaining

/-- Integrability of the supremum increment under mixed sub-Gaussian / sub-exponential pairwise
tails on a nonempty finite index set. -/
theorem mixed_generic_chaining_integrable {V Ω : Type*} [Fintype V] [Nonempty V] (o : V)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r₁ r₂ : V → V → ℝ} (hr₁ : ProbabilityTheory.IsPseudoQuasiMetric r₁ 1)
    (hr₂ : ProbabilityTheory.IsPseudoQuasiMetric r₂ 1) {Y : V → Ω → ℝ}
    (hY_meas : ∀ v : V, Measurable (Y v))
    (htail : ∀ u v : V, u ≠ v → ∀ z : ℝ, 0 ≤ z →
      μ.real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤ 2 * Real.exp (-z)) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun v ↦ |Y v ω - Y o ω|)) μ :=
  ProbabilityTheory.dirksen_mixed_tail_chaining_integrable Finset.univ_nonempty
    (Finset.mem_univ o) hr₁ hr₂ (fun v _ ↦ hY_meas v) (fun u _ v _ huv z hz ↦ htail u v huv z hz)

/-- Expectation bound for the supremum increment under mixed sub-Gaussian / sub-exponential
pairwise tails on a nonempty finite index set, with explicit constant `1536`. -/
theorem mixed_generic_chaining {V Ω : Type*} [Fintype V] [Nonempty V] (o : V)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r₁ r₂ : V → V → ℝ} (hr₁ : ProbabilityTheory.IsPseudoQuasiMetric r₁ 1)
    (hr₂ : ProbabilityTheory.IsPseudoQuasiMetric r₂ 1) {Y : V → Ω → ℝ}
    (hY_meas : ∀ v : V, Measurable (Y v))
    (htail : ∀ u v : V, u ≠ v → ∀ z : ℝ, 0 ≤ z →
      μ.real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤ 2 * Real.exp (-z)) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun v ↦ |Y v ω - Y o ω|) ∂μ ≤
      1536 *
        (ProbabilityTheory.gamma2 Set.univ r₂ + ProbabilityTheory.gammaAlpha r₁ 1 Set.univ) := by
  have h := ProbabilityTheory.dirksen_mixed_tail_chaining Finset.univ_nonempty
    (Finset.mem_univ o) hr₁ hr₂ (fun v _ ↦ hY_meas v) (fun u _ v _ huv z hz ↦ htail u v huv z hz)
  simpa only [Finset.coe_univ, ProbabilityTheory.gammaAlpha_two_eq_gamma2] using h

/-- Existential universal-constant form of `mixed_generic_chaining`. -/
theorem exists_mixed_generic_chaining :
    ∃ C : ℝ, 0 < C ∧ ∀ {V Ω : Type*} [Fintype V] [Nonempty V] (o : V)
      [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {r₁ r₂ : V → V → ℝ}, ProbabilityTheory.IsPseudoQuasiMetric r₁ 1 →
      ProbabilityTheory.IsPseudoQuasiMetric r₂ 1 → ∀ {Y : V → Ω → ℝ},
      (∀ v : V, Measurable (Y v)) →
      (∀ u v : V, u ≠ v → ∀ z : ℝ, 0 ≤ z →
        μ.real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤ 2 * Real.exp (-z)) →
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun v ↦ |Y v ω - Y o ω|) ∂μ ≤
        C * (ProbabilityTheory.gamma2 Set.univ r₂ + ProbabilityTheory.gammaAlpha r₁ 1 Set.univ) :=
  ⟨1536, by norm_num, fun {V Ω} _ _ o _ {μ} _ {r₁ r₂} hr₁ hr₂ {Y} hY_meas htail ↦
    mixed_generic_chaining o hr₁ hr₂ hY_meas htail⟩

end GenericChaining

/-! ### 3. Fourth-Moment Bound from Mixed Tail -/

section Moments

private lemma integral_Ioi_cube_mul_exp_neg_sq {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-α * t ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-α * t ^ 2) = 1 / (2 * α ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ -(t ^ 2 / (2 * α) + 1 / (2 * α ^ 2)) * Real.exp (-α * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 3 * Real.exp (-α * t ^ 2)) t := by
    intro t _
    have hp : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / (2 * α) + 1 / (2 * α ^ 2)))
        (-(t / α)) t :=
      ((((hasDerivAt_pow 2 t).div_const (2 * α)).add_const
        (1 / (2 * α ^ 2))).neg).congr_deriv (by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          field_simp [hα.ne'])
    have harg : HasDerivAt (fun x : ℝ ↦ -α * x ^ 2) (-2 * α * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (-α)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring)
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x ^ 2))
        (Real.exp (-α * t ^ 2) * (-2 * α * t)) t :=
      (Real.hasDerivAt_exp _).comp t harg
    refine (hp.mul he).congr_deriv ?_
    field_simp [hα.ne']
    ring
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ t ^ 3 * Real.exp (-α * t ^ 2) := fun t ht ↦ by
    have : 0 < t := ht
    positivity
  have hsq_top : Tendsto (fun t : ℝ ↦ α * t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hα
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (-α * t ^ 2)) atTop (𝓝 0) := by
    have ht1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq_top).const_mul α⁻¹
    rw [mul_zero] at ht1
    refine ht1.congr fun t ↦ ?_
    simp only [Function.comp_apply, pow_one]
    field_simp [hα.ne']
  have he_top : Tendsto (fun t : ℝ ↦ Real.exp (-α * t ^ 2)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq_top).congr fun t ↦ ?_
    simp only [Function.comp_apply]
    ring_nf
  have hf_top : Tendsto f atTop (𝓝 0) := by
    have hcomb := (ht2.const_mul (-(1 / (2 * α)))).sub (he_top.const_mul (1 / (2 * α ^ 2)))
    simp only [mul_zero, sub_zero] at hcomb
    exact hcomb.congr fun t ↦ by dsimp only [f]; ring
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hf_top, ?_⟩
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hf_top
  have hf0 : f 0 = -(1 / (2 * α ^ 2)) := by
    dsimp only [f]
    simp
  rw [hf0, sub_neg_eq_add, zero_add] at hval
  exact hval

private lemma pow_mul_exp_neg_mul_tendsto_zero (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-β * t)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ β * t) atTop atTop :=
    tendsto_id.const_mul_atTop hβ
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hlin).const_mul (β ^ n)⁻¹
  rw [mul_zero] at ht
  refine ht.congr fun t ↦ ?_
  have hβn : β ^ n ≠ 0 := pow_ne_zero n hβ.ne'
  rw [Function.comp_apply, mul_pow, mul_assoc, inv_mul_cancel_left₀ hβn, neg_mul]

private lemma integral_Ioi_cube_mul_exp_neg {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-β * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-β * t) = 6 / β ^ 4 := by
  let f : ℝ → ℝ := fun t ↦
    -(t ^ 3 / β + 3 * t ^ 2 / β ^ 2 + 6 * t / β ^ 3 + 6 / β ^ 4) * Real.exp (-β * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 3 * Real.exp (-β * t)) t := by
    intro t _
    have h1 := (hasDerivAt_pow 3 t).div_const β
    have h2 := ((hasDerivAt_pow 2 t).const_mul 3).div_const (β ^ 2)
    have h3 := ((hasDerivAt_id t).const_mul 6).div_const (β ^ 3)
    have hp : HasDerivAt
        (fun x : ℝ ↦ -(x ^ 3 / β + 3 * x ^ 2 / β ^ 2 + 6 * x / β ^ 3 + 6 / β ^ 4))
        (-(3 * t ^ 2 / β + 6 * t / β ^ 2 + 6 / β ^ 3)) t :=
      ((((h1.add h2).add h3).add_const (6 / β ^ 4)).neg).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
        ring)
    have harg : HasDerivAt (fun x : ℝ ↦ -β * x) (-β) t :=
      ((hasDerivAt_id t).const_mul (-β)).congr_deriv (by simp)
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-β * x)) (Real.exp (-β * t) * (-β)) t :=
      (Real.hasDerivAt_exp _).comp t harg
    refine (hp.mul he).congr_deriv ?_
    field_simp [hβ.ne']
    ring
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ t ^ 3 * Real.exp (-β * t) := fun t ht ↦ by
    have : 0 < t := ht
    positivity
  have hf_top : Tendsto f atTop (𝓝 0) := by
    have ht3 := (pow_mul_exp_neg_mul_tendsto_zero 3 hβ).const_mul (-(1 / β))
    have ht2 := (pow_mul_exp_neg_mul_tendsto_zero 2 hβ).const_mul (-(3 / β ^ 2))
    have ht1 := (pow_mul_exp_neg_mul_tendsto_zero 1 hβ).const_mul (-(6 / β ^ 3))
    have ht0 := (pow_mul_exp_neg_mul_tendsto_zero 0 hβ).const_mul (-(6 / β ^ 4))
    have hcomb := ((ht3.add ht2).add ht1).add ht0
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun t ↦ ?_
    dsimp only [f]
    ring
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hf_top, ?_⟩
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hf_top
  have hf0 : f 0 = -(6 / β ^ 4) := by
    dsimp only [f]
    simp
  rw [hf0, sub_neg_eq_add, zero_add] at hval
  exact hval

/-- Fourth-moment upper bound from a mixed sub-Gaussian / sub-exponential tail bound. -/
theorem fourth_moment_le_of_mixed_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ4 : Integrable (fun ω ↦ (Z ω) ^ 4) μ) {c A B : ℝ} (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (htail : ∀ u : ℝ, 0 ≤ u →
      μ.real {ω | u ≤ |Z ω|} ≤ 2 * Real.exp (-c * min (u ^ 2 / A) (u / B))) :
    ∫ ω, (Z ω) ^ 4 ∂μ ≤ 4 * (A ^ 2 / c ^ 2) + 48 * (B / c) ^ 4 := by
  have hZ4_nn : ∀ ω, 0 ≤ (Z ω) ^ 4 := fun ω ↦ by positivity
  have hlhs : ENNReal.ofReal (∫ ω, (Z ω) ^ 4 ∂μ) =
      ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ 4) ∂μ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hZ4 (Eventually.of_forall hZ4_nn)
  have hlayer := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := fun ω ↦ |Z ω|) (g := fun t : ℝ ↦ 4 * t ^ 3)
    (Eventually.of_forall fun ω ↦ abs_nonneg (Z ω))
    (continuous_abs.measurable.comp hZ_meas).aemeasurable
    (fun t _ ↦ Continuous.intervalIntegrable (by continuity) 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
  have hpow4 : ∀ ω : Ω, ∫ t in (0 : ℝ)..|Z ω|, 4 * t ^ 3 = (Z ω) ^ 4 := fun ω ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 4) (f' := fun t : ℝ ↦ 4 * t ^ 3)
      (fun t _ ↦ (hasDerivAt_pow 4 t).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one]))
      (Continuous.intervalIntegrable (by continuity) 0 |Z ω|)
    have hsq : |Z ω| ^ 4 = (Z ω) ^ 4 := by
      calc |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 := by ring
        _ = ((Z ω) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (Z ω) ^ 4 := by ring
    rw [hftc, zero_pow (by norm_num), sub_zero, hsq]
  simp_rw [hpow4] at hlayer
  let α : ℝ := c / A
  let β : ℝ := c / B
  have hα : 0 < α := div_pos hc hA
  have hβ : 0 < β := div_pos hc hB
  let g₁ : ℝ → ℝ := fun t ↦ 8 * (t ^ 3 * Real.exp (-α * t ^ 2))
  let g₂ : ℝ → ℝ := fun t ↦ 8 * (t ^ 3 * Real.exp (-β * t))
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ {ω | t ≤ |Z ω|} * ENNReal.ofReal (4 * t ^ 3) ≤
        ENNReal.ofReal (g₁ t) + ENNReal.ofReal (g₂ t) := fun t (ht : 0 < t) ↦ by
    have hmeas_eq : μ {ω | t ≤ |Z ω|} = ENNReal.ofReal (μ.real {ω | t ≤ |Z ω|}) :=
      (MeasureTheory.ofReal_measureReal (measure_ne_top μ _)).symm
    have hmin_exp : Real.exp (-c * min (t ^ 2 / A) (t / B)) ≤
        Real.exp (-α * t ^ 2) + Real.exp (-β * t) := by
      rcases min_cases (t ^ 2 / A) (t / B) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        have heq : -c * (t ^ 2 / A) = -α * t ^ 2 := by dsimp only [α]; ring
        rw [heq]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [hmin]
        have heq : -c * (t / B) = -β * t := by dsimp only [β]; ring
        rw [heq]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hreal_bd : μ.real {ω | t ≤ |Z ω|} * (4 * t ^ 3) ≤ g₁ t + g₂ t := by
      have h1 := mul_le_mul_of_nonneg_right ((htail t ht.le).trans
        (mul_le_mul_of_nonneg_left hmin_exp zero_le_two)) (by positivity : 0 ≤ 4 * t ^ 3)
      refine h1.trans_eq ?_
      dsimp only [g₁, g₂]
      ring
    rw [hmeas_eq, ← ENNReal.ofReal_mul measureReal_nonneg]
    exact (ENNReal.ofReal_le_ofReal hreal_bd).trans ENNReal.ofReal_add_le
  have hg₁_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (g₁ t) :=
    ENNReal.continuous_ofReal.measurable.comp (by fun_prop : Continuous g₁).measurable
  have hg₁_int_and_val := integral_Ioi_cube_mul_exp_neg_sq hα
  have hg₁_int : IntegrableOn g₁ (Set.Ioi 0) := hg₁_int_and_val.1.const_mul 8
  have hg₂_int_and_val := integral_Ioi_cube_mul_exp_neg hβ
  have hg₂_int : IntegrableOn g₂ (Set.Ioi 0) := hg₂_int_and_val.1.const_mul 8
  have hg₁_val : ∫ t in Set.Ioi (0 : ℝ), g₁ t = 4 * (A ^ 2 / c ^ 2) := by
    dsimp only [g₁]
    rw [MeasureTheory.integral_const_mul, hg₁_int_and_val.2]
    dsimp only [α]
    field_simp [hc.ne', hA.ne']
    ring
  have hg₂_val : ∫ t in Set.Ioi (0 : ℝ), g₂ t = 48 * (B / c) ^ 4 := by
    dsimp only [g₂]
    rw [MeasureTheory.integral_const_mul, hg₂_int_and_val.2]
    dsimp only [β]
    field_simp [hc.ne', hB.ne']
    ring
  have hg₁_lint : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g₁ t) =
      ENNReal.ofReal (4 * (A ^ 2 / c ^ 2)) := by
    rw [← hg₁_val]
    refine (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg₁_int ?_).symm
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      dsimp only [g₁]; positivity
  have hg₂_lint : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g₂ t) =
      ENNReal.ofReal (48 * (B / c) ^ 4) := by
    rw [← hg₂_val]
    refine (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg₂_int ?_).symm
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      dsimp only [g₂]; positivity
  have hmain : ENNReal.ofReal (∫ ω, (Z ω) ^ 4 ∂μ) ≤
      ENNReal.ofReal (4 * (A ^ 2 / c ^ 2) + 48 * (B / c) ^ 4) := by
    rw [hlhs, hlayer]
    refine (MeasureTheory.setLIntegral_mono' measurableSet_Ioi hpoint).trans ?_
    rw [MeasureTheory.lintegral_add_left hg₁_meas, hg₁_lint, hg₂_lint,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain

end Moments

/-! ### 4. Second-Moment Support Lower Bound -/

section PaleyZygmundSupport

/-- Paley-Zygmund-type lower bound on the probability `μ {ω | 1 ≤ U ω}` for a nonnegative
variable taking values in `{0} ∪ [1, ∞)`. -/
theorem prob_ge_one_ge_sq_integral_div_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU_meas : Measurable U) (hU_int : Integrable U μ)
    (hU2_int : Integrable (fun ω ↦ (U ω) ^ 2) μ) (hU_nn : ∀ ω, 0 ≤ U ω)
    (hU_gap : ∀ ω, U ω = 0 ∨ 1 ≤ U ω) (hU_pos : 0 < ∫ ω, U ω ∂μ) :
    (∫ ω, U ω ∂μ) ^ 2 / (∫ ω, (U ω) ^ 2 ∂μ) ≤ μ.real {ω | 1 ≤ U ω} := by
  let S : Set Ω := {ω | 1 ≤ U ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const hU_meas
  let g : Ω → ℝ := S.indicator (fun _ ↦ 1)
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hUg : ∀ ω, U ω * g ω = U ω := fun ω ↦ by
    dsimp only [g]
    rcases hU_gap ω with h0 | h1
    · simp [h0]
    · have hmem : ω ∈ S := h1
      simp [Set.indicator_of_mem hmem]
  have hg_sq : ∀ ω, g ω ^ (2 : ℝ) = g ω := fun ω ↦ by
    dsimp only [g]
    by_cases hmem : ω ∈ S
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  have hU_le_sq : ∀ ω, U ω ≤ (U ω) ^ 2 := fun ω ↦ by
    rcases hU_gap ω with h0 | h1
    · simp [h0]
    · nlinarith
  have hU2_pos : 0 < ∫ ω, (U ω) ^ 2 ∂μ :=
    hU_pos.trans_le (MeasureTheory.integral_mono hU_int hU2_int hU_le_sq)
  have hf_lp : MemLp U (ENNReal.ofReal 2) μ := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
    exact (MeasureTheory.memLp_two_iff_integrable_sq hU_meas.aestronglyMeasurable).mpr hU2_int
  have hg_lp : MemLp g (ENNReal.ofReal 2) μ := by
    refine MeasureTheory.MemLp.of_bound
      ((aestronglyMeasurable_const).indicator hS) 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn ω)]
    dsimp only [g]
    simp only [Set.indicator_apply]
    split_ifs <;> norm_num
  have hpq : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall hU_nn) (Eventually.of_forall hg_nn) hf_lp hg_lp
  have hlhs : ∫ ω, U ω * g ω ∂μ = ∫ ω, U ω ∂μ :=
    MeasureTheory.integral_congr_ae (Eventually.of_forall hUg)
  have hrhs1 : ∫ ω, U ω ^ (2 : ℝ) ∂μ = ∫ ω, (U ω) ^ 2 ∂μ :=
    MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω ↦ by norm_cast)
  have hrhs2 : ∫ ω, g ω ^ (2 : ℝ) ∂μ = μ.real S := by
    simp_rw [hg_sq]
    exact MeasureTheory.integral_indicator_one hS
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsq : (∫ ω, U ω ∂μ) ^ 2 ≤
      ((∫ ω, (U ω) ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ.real S) ^ (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hU_pos.le hcs 2
  have hr1 : ((∫ ω, (U ω) ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 = ∫ ω, (U ω) ^ 2 ∂μ := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hU2_pos.le]
  have hr2 : ((μ.real S) ^ (1 / 2 : ℝ)) ^ 2 = μ.real S := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt MeasureTheory.measureReal_nonneg]
  rw [mul_pow, hr1, hr2] at hsq
  exact (div_le_iff₀ hU2_pos).mpr (by linarith)

end PaleyZygmundSupport

end Papers.arxiv_2607_00966
