module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2607_12459.Invariance

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Tails
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Moments.Tail

/-!
# Power-Law Tails, Moment Thresholds, and Rescaled Block-Power Laws

This module formalizes the power-law upper-tail condition, polynomial lower-tail bound near zero,
exact moment threshold `0 < E[X ^ β] < ∞ ↔ β < α`, positive `γ`-stable right-tail asymptotics, and
rescaled block-power weight laws for `arXiv:2607.12459v1` (`RIHRG-final-14072026.tex`, Sections
1.4, 3.3, and Appendix A), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_12459.HasPowerLawTail`, `Papers.arxiv_2607_12459.HasPolyLowerTail`:
  power-law upper tail `x ^ α * μ.real (Ioi x) → A` as `x → ∞` and polynomial lower-tail bound
  near zero, together with pushforward rules `HasPowerLawTail.map_rpow` and
  `HasPolyLowerTail.map_rpow`.
* `Papers.arxiv_2607_12459.integrable_rpow_of_hasPowerLawTail`,
  `Papers.arxiv_2607_12459.integral_rpow_pos_of_hasPowerLawTail`,
  `Papers.arxiv_2607_12459.lt_of_integrable_rpow_of_hasPowerLawTail`,
  `Papers.arxiv_2607_12459.integrable_rpow_iff_of_hasPowerLawTail`: exact moment threshold
  `0 < E[X ^ β] < ∞ ↔ β < α` for positive power-law weights (`cor:product-light`).
* `Papers.arxiv_2607_12459.stableAttractorScale`,
  `Papers.arxiv_2607_12459.scaledPosStableMeasure`,
  `Papers.arxiv_2607_12459.hasPowerLawTail_stdPosStableMeasure`,
  `Papers.arxiv_2607_12459.hasPowerLawTail_scaledPosStableMeasure`,
  `Papers.arxiv_2607_12459.scaledPosStableMeasure_map_sum_rescale`: scale parameter
  `σ_γ = (A Γ(1 - γ)) ^ (1 / γ)`, scaled positive `γ`-stable attractor law, exact right-tail
  asymptotics, and rescaled sum invariance.
* `Papers.arxiv_2607_12459.rescaledBlockSumLaw`,
  `Papers.arxiv_2607_12459.rescaledBlockPowerLaw`,
  `Papers.arxiv_2607_12459.nullSingletonClass_rescaledBlockPowerLaw`: rescaled block-sum and
  block-power probability laws `Law(m ^ (-ℓ / γ) ∑_{i=1}^{m ^ ℓ} X_i ^ β)` and atomlessness under
  absolute continuity (`lem:ht.coupling`(i)).

## Source correspondence

* `RIHRG-final-14072026.tex` Section 1.4 (`cor:product-light`, L380–396; `thm2`, L400–430),
  Section 3.3 (L959–1015), and Appendix A (L1386–1442).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459

/-! ### Power-law upper tail, polynomial lower tail, and moment criterion -/

section PowerLawMoments

/-- Power-law upper-tail condition `x ^ α * μ.real (Ioi x) → A` as `x → ∞`. -/
def HasPowerLawTail (μ : Measure ℝ) (A α : ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Set.Ioi x)) atTop (𝓝 A)

/-- Definitional unfolding of `HasPowerLawTail`. -/
lemma hasPowerLawTail_def (μ : Measure ℝ) (A α : ℝ) :
    HasPowerLawTail μ A α ↔
      Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Set.Ioi x)) atTop (𝓝 A) :=
  Iff.rfl

/-- Simp characterization of `HasPowerLawTail`. -/
@[simp]
lemma hasPowerLawTail_iff (μ : Measure ℝ) (A α : ℝ) :
    HasPowerLawTail μ A α ↔
      Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Set.Ioi x)) atTop (𝓝 A) :=
  Iff.rfl

/-- Polynomial lower-tail bound near zero: `μ.real (Iic x) ≤ C₀ * x ^ κ` on `(0, x₀]`. -/
def HasPolyLowerTail (μ : Measure ℝ) (κ : ℝ) : Prop :=
  ∃ x₀ > 0, ∃ C₀ > 0, ∀ x ∈ Set.Ioc 0 x₀, μ.real (Set.Iic x) ≤ C₀ * x ^ κ

/-- Definitional unfolding of `HasPolyLowerTail`. -/
lemma hasPolyLowerTail_def (μ : Measure ℝ) (κ : ℝ) :
    HasPolyLowerTail μ κ ↔
      ∃ x₀ > 0, ∃ C₀ > 0, ∀ x ∈ Set.Ioc 0 x₀, μ.real (Set.Iic x) ≤ C₀ * x ^ κ :=
  Iff.rfl

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 by ext a; simp]
  exact hμ0

/-- Pushing forward a measure supported on `[0, ∞)` by `x ↦ x ^ β` keeps `(-∞, 0)` null. -/
lemma measure_map_rpow_Iio_zero {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) (β : ℝ) :
    (μ.map (fun x : ℝ ↦ x ^ β)) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
  refine measure_mono_null (fun x hx ↦ ?_) hμ0
  simp only [Set.mem_preimage, Set.mem_Iio] at hx ⊢
  by_contra hnn
  exact hx.not_ge (Real.rpow_nonneg (not_lt.mp hnn) β)

private lemma map_rpow_real_Ioi {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) {β x : ℝ}
    (hβ : 0 < β) (hx : 0 < x) :
    (μ.map (fun y : ℝ ↦ y ^ β)).real (Set.Ioi x) = μ.real (Set.Ioi (x ^ (1 / β))) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  simp only [measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [ae_nonneg_of_Iio_zero hμ0] with y hy
  simp only [Set.mem_preimage, Set.mem_Ioi]
  constructor
  · intro hlt
    have hy0 : 0 < y := by
      rcases hy.eq_or_lt with rfl | hpos
      · rw [Real.zero_rpow hβ.ne'] at hlt
        exact absurd hlt hx.not_gt
      · exact hpos
    calc x ^ (1 / β) < (y ^ β) ^ (1 / β) := Real.rpow_lt_rpow hx.le hlt (one_div_pos.mpr hβ)
      _ = y := by rw [← Real.rpow_mul hy0.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  · intro hlt
    calc x = (x ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul hx.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ < y ^ β := Real.rpow_lt_rpow (Real.rpow_nonneg hx.le _) hlt hβ

/-- Power-law upper tail transforms from exponent `α` to `α / β` under `x ↦ x ^ β` (`β > 0`). -/
theorem HasPowerLawTail.map_rpow {μ : Measure ℝ} {A α β : ℝ}
    (htail : HasPowerLawTail μ A α) (hμ0 : μ (Set.Iio 0) = 0) (hβ : 0 < β) :
    HasPowerLawTail (μ.map (fun x : ℝ ↦ x ^ β)) A (α / β) := by
  rw [hasPowerLawTail_def] at htail ⊢
  have hcomp := htail.comp (tendsto_rpow_atTop (one_div_pos.mpr hβ))
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, map_rpow_real_Ioi hμ0 hβ hx, ← Real.rpow_mul hx.le,
    one_div_mul_eq_div]

/-- Polynomial lower tail transforms from exponent `κ` to `κ / β` under `x ↦ x ^ β` (`β > 0`). -/
theorem HasPolyLowerTail.map_rpow {μ : Measure ℝ} {κ β : ℝ}
    (hlow : HasPolyLowerTail μ κ) (hμ0 : μ (Set.Iio 0) = 0) (hβ : 0 < β) :
    HasPolyLowerTail (μ.map (fun x : ℝ ↦ x ^ β)) (κ / β) := by
  rcases hlow with ⟨x₀, hx₀, C₀, hC₀, hbd⟩
  refine ⟨x₀ ^ β, Real.rpow_pos_of_pos hx₀ β, C₀, hC₀, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := hy.1
  have hy1 : y ^ (1 / β) ∈ Set.Ioc 0 x₀ := by
    refine ⟨Real.rpow_pos_of_pos hy0 _, ?_⟩
    calc y ^ (1 / β) ≤ (x₀ ^ β) ^ (1 / β) :=
          Real.rpow_le_rpow hy0.le hy.2 (one_div_pos.mpr hβ).le
      _ = x₀ := by rw [← Real.rpow_mul hx₀.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  have heq : (μ.map (fun z : ℝ ↦ z ^ β)).real (Set.Iic y) = μ.real (Set.Iic (y ^ (1 / β))) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    simp only [measureReal_def]
    congr 1
    apply measure_congr
    filter_upwards [ae_nonneg_of_Iio_zero hμ0] with z hz
    simp only [Set.mem_preimage, Set.mem_Iic]
    rcases hz.eq_or_lt with rfl | hz0
    · simp [Real.zero_rpow hβ.ne', hy0.le, Real.rpow_nonneg hy0.le]
    · constructor
      · intro hle
        calc z = (z ^ β) ^ (1 / β) := by
              rw [← Real.rpow_mul hz0.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
          _ ≤ y ^ (1 / β) := Real.rpow_le_rpow (Real.rpow_nonneg hz0.le _) hle (by positivity)
      · intro hle
        calc z ^ β ≤ (y ^ (1 / β)) ^ β := Real.rpow_le_rpow hz0.le hle hβ.le
          _ = y := by rw [← Real.rpow_mul hy0.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  rw [heq]
  calc μ.real (Set.Iic (y ^ (1 / β))) ≤ C₀ * (y ^ (1 / β)) ^ κ := hbd _ hy1
    _ = C₀ * y ^ (κ / β) := by rw [← Real.rpow_mul hy0.le, one_div_mul_eq_div]

/-- A finite measure on `[0, ∞)` with a polynomial lower-tail bound of exponent `κ > 0` has no
atom at `0`. -/
lemma HasPolyLowerTail.measure_singleton_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {κ : ℝ}
    (hlow : HasPolyLowerTail μ κ) (hκ : 0 < κ) :
    μ {0} = 0 := by
  rcases hlow with ⟨x₀, hx₀, C₀, _hC₀, hbd⟩
  have hreal : μ.real {0} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have htend : Tendsto (fun n : ℕ ↦ C₀ * (min x₀ ((n : ℝ) + 1)⁻¹) ^ κ) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmin : Tendsto (fun n : ℕ ↦ min x₀ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [min_eq_right hx₀.le] using (tendsto_const_nhds (x := x₀)).min hinv
      simpa [Real.zero_rpow hκ.ne'] using
        ((Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto.comp hmin).const_mul C₀
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hxn_pos : 0 < min x₀ ((n : ℝ) + 1)⁻¹ := lt_min hx₀ (by positivity)
    have hmem : min x₀ ((n : ℝ) + 1)⁻¹ ∈ Set.Ioc 0 x₀ := ⟨hxn_pos, min_le_left _ _⟩
    have hsub : ({0} : Set ℝ) ⊆ Set.Iic (min x₀ ((n : ℝ) + 1)⁻¹) := by
      intro z hz; simp only [Set.mem_singleton_iff] at hz; subst hz; exact hxn_pos.le
    exact (measureReal_mono hsub).trans (hbd _ hmem)
  exact (measureReal_eq_zero_iff (μ := μ) (s := {0})).mp hreal

/-- If `μ` is finite on `[0, ∞)` with `HasPowerLawTail μ A α` and `0 < β < α`, then `x ↦ x ^ β`
is `μ`-integrable. -/
theorem integrable_rpow_of_hasPowerLawTail {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (htail : HasPowerLawTail μ A α)
    (hβ : 0 < β) (hβα : β < α) :
    Integrable (fun x : ℝ ↦ x ^ β) μ := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ β) μ :=
    (measurable_id.pow_const β).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ x, ‖x ^ β‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (x ^ β) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero hμ0] with x hx
    exact Real.eNorm_eq_ofReal (Real.rpow_nonneg hx β)
  rw [hcongr,
    lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_nonneg_of_Iio_zero hμ0) aemeasurable_id hβ]
  have hev : ∀ᶠ t : ℝ in atTop, t ^ α * μ.real (Set.Ioi t) ≤ |A| + 1 := by
    have hlt : A < |A| + 1 := lt_of_le_of_lt (le_abs_self A) (lt_add_one _)
    exact (htail.eventually (eventually_lt_nhds hlt)).mono fun _ h ↦ h.le
  rcases Filter.eventually_atTop.mp hev with ⟨T₀, hT₀⟩
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right T₀ 1)
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T :=
    (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
  have hIoc_int : IntegrableOn (fun t : ℝ ↦ μ.real Set.univ * t ^ (β - 1)) (Set.Ioc 0 T) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by linarith)).1).const_mul _
  have hIoi_int : IntegrableOn (fun t : ℝ ↦ (|A| + 1) * t ^ (β - 1 - α)) (Set.Ioi T) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hT_pos).const_mul _
  have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t < a} * ENNReal.ofReal (t ^ (β - 1)) < ⊤ := by
    rw [hunion]
    refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_)
        hIoc_int.2
      have hμt : μ {a | t < a} = ENNReal.ofReal (μ.real (Set.Ioi t)) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      rw [hμt, ← ENNReal.ofReal_mul measureReal_nonneg]
      rw [Real.eNorm_eq_ofReal (mul_nonneg measureReal_nonneg (Real.rpow_nonneg ht.1.le _))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (measureReal_mono (Set.subset_univ _)) (Real.rpow_nonneg ht.1.le _))
    · refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_)
        hIoi_int.2
      have ht0 : 0 < t := hT_pos.trans ht
      have ht_bd : μ.real (Set.Ioi t) ≤ (|A| + 1) * t ^ (-α) := by
        have h1 := hT₀ t ((le_max_left T₀ 1).trans ht.le)
        calc μ.real (Set.Ioi t) = (t ^ α * μ.real (Set.Ioi t)) * t ^ (-α) := by
              rw [mul_right_comm, ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, one_mul]
          _ ≤ (|A| + 1) * t ^ (-α) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      have hμt : μ {a | t < a} = ENNReal.ofReal (μ.real (Set.Ioi t)) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      rw [hμt, ← ENNReal.ofReal_mul measureReal_nonneg]
      have hnn : 0 ≤ (|A| + 1) * t ^ (β - 1 - α) := by positivity
      rw [Real.eNorm_eq_ofReal hnn]
      refine ENNReal.ofReal_le_ofReal ?_
      calc μ.real (Set.Ioi t) * t ^ (β - 1)
          ≤ ((|A| + 1) * t ^ (-α)) * t ^ (β - 1) :=
            mul_le_mul_of_nonneg_right ht_bd (Real.rpow_nonneg ht0.le _)
        _ = (|A| + 1) * t ^ (β - 1 - α) := by
            rw [mul_assoc, ← Real.rpow_add ht0, show -α + (β - 1) = β - 1 - α by ring]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsplit

/-- For a finite measure on `[0, ∞)` with `HasPowerLawTail μ A α`, `A > 0`, and `0 < β < α`, the
`β`-moment is strictly positive. -/
theorem integral_rpow_pos_of_hasPowerLawTail {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (htail : HasPowerLawTail μ A α)
    (hβ : 0 < β) (hβα : β < α) :
    0 < ∫ x, x ^ β ∂μ := by
  have hint : Integrable (fun x : ℝ ↦ x ^ β) μ :=
    integrable_rpow_of_hasPowerLawTail hμ0 htail hβ hβα
  have hev : ∀ᶠ x : ℝ in atTop, A / 2 < x ^ α * μ.real (Set.Ioi x) :=
    htail.eventually (eventually_gt_nhds (half_lt_self hA))
  rcases Filter.eventually_atTop.mp hev with ⟨x₀, hx₀⟩
  let x₁ : ℝ := max x₀ 1
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le one_pos (le_max_right x₀ 1)
  have hμ_pos : 0 < μ.real (Set.Ioi x₁) := by
    have hprod := (half_pos hA).trans (hx₀ x₁ (le_max_left x₀ 1))
    exact pos_of_mul_pos_right hprod (Real.rpow_nonneg hx₁_pos.le α)
  have hae_nn : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ β :=
    (ae_nonneg_of_Iio_zero hμ0).mono fun _ hx ↦ Real.rpow_nonneg hx β
  calc 0 < μ.real (Set.Ioi x₁) * x₁ ^ β := mul_pos hμ_pos (Real.rpow_pos_of_pos hx₁_pos β)
    _ = ∫ _ in Set.Ioi x₁, x₁ ^ β ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Set.Ioi x₁, x ^ β ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
          measurableSet_Ioi fun x hx ↦ Real.rpow_le_rpow hx₁_pos.le hx.le hβ.le
    _ ≤ ∫ x, x ^ β ∂μ := setIntegral_le_integral hint hae_nn

/-- Converse moment threshold: if `HasPowerLawTail μ A α` with `A > 0` and `x ↦ x ^ β` (`β > 0`)
is `μ`-integrable, then `β < α`. -/
theorem lt_of_integrable_rpow_of_hasPowerLawTail {μ : Measure ℝ} {A α β : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (htail : HasPowerLawTail μ A α)
    (hint : Integrable (fun x : ℝ ↦ x ^ β) μ) :
    β < α := by
  let ν : Measure ℝ := μ.restrict (Set.Ioi 0)
  have hν_tend : Tendsto (fun x : ℝ ↦ x ^ β * ν.real {y | x ^ β < y ^ β}) atTop (𝓝 0) :=
    hint.restrict.tendsto_mul_measureReal_gt.comp (tendsto_rpow_atTop hβ)
  have hμ_tend : Tendsto (fun x : ℝ ↦ x ^ β * μ.real (Set.Ioi x)) atTop (𝓝 0) := by
    refine hν_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hset : {y : ℝ | x ^ β < y ^ β} ∩ Set.Ioi 0 = Set.Ioi x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor
      · rintro ⟨hlt, hy0⟩
        by_contra hle
        exact hlt.not_ge (Real.rpow_le_rpow hy0.le (not_lt.mp hle) hβ.le)
      · intro hxy
        exact ⟨Real.rpow_lt_rpow hx.le hxy hβ, hx.trans hxy⟩
    dsimp only [Function.comp_apply, ν]
    have hm_gt : MeasurableSet {y : ℝ | x ^ β < y ^ β} :=
      measurableSet_lt measurable_const (measurable_id.pow_const β)
    rw [measureReal_restrict_apply hm_gt, hset]
  by_contra hnot
  have hαβ : α ≤ β := not_lt.mp hnot
  have hle : A ≤ 0 := by
    refine le_of_tendsto_of_tendsto htail hμ_tend ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hαβ) measureReal_nonneg
  linarith

/-- Exact power-law moment threshold: for a finite measure on `[0, ∞)` with
`HasPowerLawTail μ A α` (`A > 0`) and `β > 0`, `x ↦ x ^ β` is integrable iff `β < α`. -/
theorem integrable_rpow_iff_of_hasPowerLawTail {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (htail : HasPowerLawTail μ A α) :
    Integrable (fun x : ℝ ↦ x ^ β) μ ↔ β < α :=
  ⟨lt_of_integrable_rpow_of_hasPowerLawTail hA hβ htail,
    integrable_rpow_of_hasPowerLawTail hμ0 htail hβ⟩

end PowerLawMoments

/-! ### Right-tail asymptotic and sum-invariance of `scaledPosStableMeasure` -/

section StableTailAndScale

/-- Scale factor `σ_γ = (A * Γ(1 - γ)) ^ (1 / γ)` of the heavy-tailed stable attractor. -/
def stableAttractorScale (A γ : ℝ) : ℝ :=
  (A * Real.Gamma (1 - γ)) ^ (1 / γ)

/-- Definitional unfolding of `stableAttractorScale`. -/
lemma stableAttractorScale_def (A γ : ℝ) :
    stableAttractorScale A γ = (A * Real.Gamma (1 - γ)) ^ (1 / γ) := (rfl)

/-- Strict positivity of `stableAttractorScale A γ` for `A > 0` and `γ < 1`. -/
lemma stableAttractorScale_pos {A γ : ℝ} (hA : 0 < A) (hγ1 : γ < 1) :
    0 < stableAttractorScale A γ := by
  rw [stableAttractorScale_def]
  exact Real.rpow_pos_of_pos (mul_pos hA (Real.Gamma_pos_of_pos (by linarith))) _

/-- Scaled positive `γ`-stable attractor measure `Law(σ_γ Y)` on `ℝ`. -/
def scaledPosStableMeasure (A γ : ℝ) : Measure ℝ :=
  (stdPosStableMeasure γ).map (fun y ↦ stableAttractorScale A γ * y)

/-- Definitional unfolding of `scaledPosStableMeasure`. -/
lemma scaledPosStableMeasure_def (A γ : ℝ) :
    scaledPosStableMeasure A γ =
      (stdPosStableMeasure γ).map (fun y ↦ stableAttractorScale A γ * y) := (rfl)

/-- `scaledPosStableMeasure A γ` is a probability measure for `γ ∈ (0, 1)`. -/
lemma isProbabilityMeasure_scaledPosStableMeasure {A γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsProbabilityMeasure (scaledPosStableMeasure A γ) := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  rw [scaledPosStableMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `scaledPosStableMeasure A γ` puts zero measure on `(-∞, 0)` when `A > 0` and `γ ∈ (0, 1)`. -/
lemma scaledPosStableMeasure_Iio_zero {A γ : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    scaledPosStableMeasure A γ (Set.Iio 0) = 0 := by
  have hσ := stableAttractorScale_pos hA hγ1
  rw [scaledPosStableMeasure_def, Measure.map_apply (by fun_prop) measurableSet_Iio]
  refine measure_mono_null (fun y hy ↦ ?_) (stdPosStableMeasure_Iio_zero hγ0 hγ1)
  simp only [Set.mem_preimage, Set.mem_Iio] at hy ⊢
  exact neg_of_mul_neg_right hy hσ.le

/-- `stdPosStableMeasure γ` has no atoms (`NullSingletonClass`) for `γ ∈ (0, 1)`. -/
lemma nullSingletonClass_stdPosStableMeasure {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    NullSingletonClass (stdPosStableMeasure γ) :=
  ⟨fun x ↦ by
    rw [stdPosStableMeasure_def, stableSubMeasure_def]
    exact TauCeti.Probability.stableMeasure_singleton
      (stableSubScale_pos (α := 2 * γ) (by linarith) (by linarith) one_pos) x⟩

/-- `scaledPosStableMeasure A γ` has no atoms (`NullSingletonClass`) for `A > 0`, `γ ∈ (0, 1)`. -/
lemma nullSingletonClass_scaledPosStableMeasure {A γ : ℝ} (hA : 0 < A)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    NullSingletonClass (scaledPosStableMeasure A γ) := by
  let _ := nullSingletonClass_stdPosStableMeasure hγ0 hγ1
  rw [scaledPosStableMeasure_def]
  exact Measure.nullSingletonClass_map_of_injective (by fun_prop)
    (mul_right_injective₀ (stableAttractorScale_pos hA hγ1).ne')

/-- Exact right-tail asymptotic of `stdPosStableMeasure γ` (`γ ∈ (0, 1)`):
`x ^ γ * P(Y > x) → Γ(1 - γ)⁻¹` as `x → ∞`. -/
theorem hasPowerLawTail_stdPosStableMeasure {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HasPowerLawTail (stdPosStableMeasure γ) (Real.Gamma (1 - γ))⁻¹ γ := by
  rw [hasPowerLawTail_def, stdPosStableMeasure_def, stableSubMeasure_def]
  have hα : (2 * γ) / 2 ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hβ : |(1 : ℝ)| ≤ 1 := by norm_num
  have ht := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi
    (s := stableSubScale (2 * γ) 1) (m := stableSubLoc (2 * γ) 1) hα hβ
  have hsc := stableSubScale_rpow (α := 2 * γ) (t := 1) (by linarith) (by linarith) zero_le_one
  have hexp : (2 * γ) / 2 = γ := by ring
  have hconst : TauCeti.Probability.stableTailConstant ((2 * γ) / 2) *
      (stableSubScale (2 * γ) 1 : ℝ) ^ ((2 * γ) / 2) * (1 + 1) = (Real.Gamma (1 - γ))⁻¹ := by
    rw [hsc, hexp, one_mul, TauCeti.Probability.stableTailConstant_def]
    have hsin : 2 * Real.sin (Real.pi * γ / 2) * Real.cos (Real.pi * γ / 2) =
        Real.sin (Real.pi * γ) := by
      have h2 := Real.sin_two_mul (Real.pi * γ / 2)
      rw [show 2 * (Real.pi * γ / 2) = Real.pi * γ by ring] at h2
      exact h2.symm
    have hsin_pos : 0 < Real.sin (Real.pi * γ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hγ0)
        (mul_lt_of_lt_one_right Real.pi_pos hγ1)
    have hG1 : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (by linarith)
    have hrefl := Real.Gamma_mul_Gamma_one_sub γ
    calc Real.Gamma γ * Real.sin (Real.pi * γ / 2) / Real.pi *
          Real.cos (Real.pi * γ / 2) * (1 + 1)
        = (Real.Gamma γ * (2 * Real.sin (Real.pi * γ / 2) * Real.cos (Real.pi * γ / 2))) /
            Real.pi := by ring
      _ = (Real.Gamma γ * Real.sin (Real.pi * γ)) / Real.pi := by rw [hsin]
      _ = (Real.Gamma (1 - γ))⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          calc (Real.Gamma γ * Real.sin (Real.pi * γ)) / Real.pi * Real.Gamma (1 - γ)
              = (Real.Gamma γ * Real.Gamma (1 - γ)) * Real.sin (Real.pi * γ) / Real.pi := by ring
            _ = (Real.pi / Real.sin (Real.pi * γ)) * Real.sin (Real.pi * γ) / Real.pi := by
                rw [hrefl]
            _ = 1 := by field_simp [hsin_pos.ne', Real.pi_pos.ne']
  rw [hconst] at ht
  simpa only [hexp] using ht

/-- Exact right-tail asymptotic of `scaledPosStableMeasure A γ`:
`x ^ γ * P(σ_γ Y > x) → A` as `x → ∞`. -/
theorem hasPowerLawTail_scaledPosStableMeasure {A γ : ℝ} (hA : 0 < A)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HasPowerLawTail (scaledPosStableMeasure A γ) A γ := by
  rw [hasPowerLawTail_def]
  have hσ := stableAttractorScale_pos hA hγ1
  have hG1 : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have hstd := (hasPowerLawTail_stdPosStableMeasure hγ0 hγ1).comp
    (tendsto_id.atTop_mul_const (inv_pos.mpr hσ))
  have hmul := hstd.const_mul (stableAttractorScale A γ ^ γ)
  have hlim : stableAttractorScale A γ ^ γ * (Real.Gamma (1 - γ))⁻¹ = A := by
    rw [stableAttractorScale_def, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hγ0.ne', Real.rpow_one, mul_inv_cancel_right₀ hG1.ne']
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpre : (fun y : ℝ ↦ stableAttractorScale A γ * y) ⁻¹' Set.Ioi x =
      Set.Ioi (x * (stableAttractorScale A γ)⁻¹) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ioi]
    rw [← div_lt_iff₀' hσ, div_eq_mul_inv]
  dsimp only [Function.comp_apply, id_eq]
  rw [scaledPosStableMeasure_def, map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre,
    ← mul_assoc, ← Real.mul_rpow hσ.le (by positivity), mul_left_comm, mul_inv_cancel₀ hσ.ne',
    mul_one]

/-- Rescaled sum invariance of `scaledPosStableMeasure A γ` for `γ ∈ (0, 1)` and `k ≥ 1`. -/
theorem scaledPosStableMeasure_map_sum_rescale {A γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {k : ℕ} (hk : 0 < k) :
    (Measure.pi fun _ : Fin k ↦ scaledPosStableMeasure A γ).map
        (fun y ↦ (k : ℝ) ^ (-(1 / γ)) * ∑ i, y i) =
      scaledPosStableMeasure A γ := by
  let _ := isProbabilityMeasure_stdPosStableMeasure hγ0 hγ1
  let σ := stableAttractorScale A γ
  have hpi : (Measure.pi fun _ : Fin k ↦ scaledPosStableMeasure A γ) =
      (Measure.pi fun _ : Fin k ↦ stdPosStableMeasure γ).map (fun y i ↦ σ * y i) := by
    simp only [scaledPosStableMeasure_def]
    exact (Measure.pi_map_pi fun _ ↦ (by fun_prop)).symm
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun y : Fin k → ℝ ↦ (k : ℝ) ^ (-(1 / γ)) * ∑ i, y i) ∘
      fun y i ↦ σ * y i) =
      (fun z ↦ σ * z) ∘ fun y : Fin k → ℝ ↦ (k : ℝ) ^ (-(1 / γ)) * ∑ i, y i := by
    funext y
    simp only [Function.comp_apply, ← Finset.mul_sum, mul_left_comm]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    stdPosStableMeasure_map_sum_rescale hγ0 hγ1 hk, ← scaledPosStableMeasure_def]

end StableTailAndScale

/-! ### Rescaled block-sum and block-power weight laws -/

section RescaledBlockPowerLaw

/-- Law of `k ^ (-1 / γ) ∑_{i=1}^k W_i` for `k` i.i.d. draws from `ν`. -/
def rescaledBlockSumLaw (ν : Measure ℝ) (γ : ℝ) (k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k ↦ ν).map (fun w ↦ (k : ℝ) ^ (-(1 / γ)) * ∑ i, w i)

/-- Definitional unfolding of `rescaledBlockSumLaw`. -/
lemma rescaledBlockSumLaw_def (ν : Measure ℝ) (γ : ℝ) (k : ℕ) :
    rescaledBlockSumLaw ν γ k =
      (Measure.pi fun _ : Fin k ↦ ν).map (fun w ↦ (k : ℝ) ^ (-(1 / γ)) * ∑ i, w i) := (rfl)

/-- `rescaledBlockSumLaw ν γ k` is a probability measure whenever `ν` is. -/
instance instIsProbabilityMeasureRescaledBlockSumLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (γ : ℝ) (k : ℕ) : IsProbabilityMeasure (rescaledBlockSumLaw ν γ k) := by
  rw [rescaledBlockSumLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `rescaledBlockSumLaw ν γ k` puts zero measure on `(-∞, 0)` when `ν (Iio 0) = 0`. -/
lemma rescaledBlockSumLaw_Iio_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) (γ : ℝ) (k : ℕ) :
    rescaledBlockSumLaw ν γ k (Set.Iio 0) = 0 := by
  rw [rescaledBlockSumLaw_def, Measure.map_apply (by fun_prop) measurableSet_Iio]
  have hae : ∀ᵐ w ∂(Measure.pi fun _ : Fin k ↦ ν), ∀ i : Fin k, 0 ≤ w i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin k ↦ ν) i).quasiMeasurePreserving.ae
      (ae_nonneg_of_Iio_zero hν0)
  rw [measure_eq_zero_iff_ae_notMem]
  refine hae.mono fun w hw hlt ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Iio] at hlt
  have hnn : 0 ≤ (k : ℝ) ^ (-(1 / γ)) * ∑ i, w i :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (Finset.sum_nonneg fun i _ ↦ hw i)
  exact hlt.not_ge hnn

/-- Law of the rescaled block `β`-power weight
`X̂_I^{(ℓ)} = (m ^ ℓ) ^ (-1 / γ) ∑_{i=1}^{m ^ ℓ} X_i ^ β` at renormalisation level `ℓ`
(`RIHRG-final-14072026.tex`, Section 3.4 L1027 & Appendix A L1408). -/
def rescaledBlockPowerLaw (μ : Measure ℝ) (β γ : ℝ) (m ℓ : ℕ) : Measure ℝ :=
  rescaledBlockSumLaw (μ.map (fun x : ℝ ↦ x ^ β)) γ (m ^ ℓ)

/-- Definitional unfolding of `rescaledBlockPowerLaw`. -/
lemma rescaledBlockPowerLaw_def (μ : Measure ℝ) (β γ : ℝ) (m ℓ : ℕ) :
    rescaledBlockPowerLaw μ β γ m ℓ =
      rescaledBlockSumLaw (μ.map (fun x : ℝ ↦ x ^ β)) γ (m ^ ℓ) := (rfl)

/-- `rescaledBlockPowerLaw μ β γ m ℓ` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureRescaledBlockPowerLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β γ : ℝ) (m ℓ : ℕ) : IsProbabilityMeasure (rescaledBlockPowerLaw μ β γ m ℓ) := by
  let _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ β)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [rescaledBlockPowerLaw_def]
  infer_instance

/-- `rescaledBlockPowerLaw μ β γ m ℓ` puts zero measure on `(-∞, 0)` when `μ (Iio 0) = 0`. -/
lemma rescaledBlockPowerLaw_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (β γ : ℝ) (m ℓ : ℕ) :
    rescaledBlockPowerLaw μ β γ m ℓ (Set.Iio 0) = 0 := by
  let _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ β)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [rescaledBlockPowerLaw_def]
  exact rescaledBlockSumLaw_Iio_zero (measure_map_rpow_Iio_zero hμ0 β) γ (m ^ ℓ)

/-- If `μ ≪ volume` is supported on `[0, ∞)` and `0 < β`, then `μ.map (· ^ β)` is atomless. -/
lemma nullSingletonClass_map_rpow_of_ac {μ : Measure ℝ} (hac : μ ≪ volume)
    (hμ0 : μ (Set.Iio 0) = 0) {β : ℝ} (hβ : 0 < β) :
    NullSingletonClass (μ.map (fun x : ℝ ↦ x ^ β)) := by
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  by_cases hy : y < 0
  · refine measure_mono_null (fun x hx ↦ ?_) hμ0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio] at hx ⊢
    by_contra hnn
    have : 0 ≤ x ^ β := Real.rpow_nonneg (not_lt.mp hnn) β
    linarith
  · push Not at hy
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null hμ0 (hac (measure_singleton (y ^ (1 / β)))))
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio] at hx ⊢
    by_cases hx0 : x < 0
    · exact Or.inl hx0
    · push Not at hx0
      refine Or.inr ?_
      rcases hx0.eq_or_lt with rfl | hxpos
      · rw [← hx, Real.zero_rpow hβ.ne', Real.zero_rpow (one_div_pos.mpr hβ).ne']
      · rw [← hx, ← Real.rpow_mul hxpos.le, mul_one_div_cancel hβ.ne', Real.rpow_one]

/-- Rescaled sum of `k ≥ 1` i.i.d. draws from an atomless probability measure is atomless. -/
lemma nullSingletonClass_rescaledBlockSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (γ : ℝ) {k : ℕ} (hk : 0 < k) :
    NullSingletonClass (rescaledBlockSumLaw ν γ k) := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨n, rfl⟩
  have hc : ((n + 1 : ℕ) : ℝ) ^ (-(1 / γ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _).ne'
  let _ : NullSingletonClass ((Measure.pi fun _ : Fin (n + 1) ↦ ν).map (fun w ↦ ∑ i, w i)) := by
    refine ⟨fun z ↦ ?_⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    have hmeas_sum : Measurable (fun w : Fin (n + 1) → ℝ ↦ ∑ i, w i) := by fun_prop
    let S : Set (ℝ × (Fin n → ℝ)) := {p | p.1 + ∑ j, p.2 j = z}
    have hS_meas : MeasurableSet S :=
      measurableSet_eq_fun (measurable_fst.add
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd))
        measurable_const
    have hpre : (fun w : Fin (n + 1) → ℝ ↦ ∑ i, w i) ⁻¹' {z} = e ⁻¹' S := by
      ext w
      simp [S, e, Fin.sum_univ_succ, Fin.tail]
    rw [Measure.map_apply hmeas_sum (measurableSet_singleton z), hpre,
      hmp.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply_symm hS_meas]
    have hfib : ∀ u : Fin n → ℝ, ν ((fun x ↦ (x, u)) ⁻¹' S) = 0 := fun u ↦ by
      have heq : ((fun x ↦ (x, u)) ⁻¹' S) = {z - ∑ j, u j} := by
        ext x
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact eq_sub_iff_add_eq.symm
      rw [heq, measure_singleton]
    simp [hfib]
  rw [rescaledBlockSumLaw_def]
  have hmap : (Measure.pi fun _ : Fin (n + 1) ↦ ν).map
      (fun w ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / γ)) * ∑ i, w i) =
      ((Measure.pi fun _ : Fin (n + 1) ↦ ν).map (fun w ↦ ∑ i, w i)).map
        (fun s ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / γ)) * s) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap]
  exact Measure.nullSingletonClass_map_of_injective (by fun_prop) (mul_right_injective₀ hc)

/-- Under absolute continuity `μ ≪ volume`, `μ (Iio 0) = 0`, `β > 0`, and `m ≥ 1`, every
`rescaledBlockPowerLaw μ β γ m ℓ` is atomless (`lem:ht.coupling`(i)). -/
lemma nullSingletonClass_rescaledBlockPowerLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    NullSingletonClass (rescaledBlockPowerLaw μ β γ m ℓ) := by
  let _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ β)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let _ : NullSingletonClass (μ.map (fun x : ℝ ↦ x ^ β)) :=
    nullSingletonClass_map_rpow_of_ac hac hμ0 hβ
  rw [rescaledBlockPowerLaw_def]
  exact nullSingletonClass_rescaledBlockSumLaw γ (pow_pos hm ℓ)

end RescaledBlockPowerLaw

end Papers.arxiv_2607_12459
