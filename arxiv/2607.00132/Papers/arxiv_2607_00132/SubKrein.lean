module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Minchev, "On a moment determinacy
   conjecture of Bertoin and Yor", arXiv:2607.00132v1, https://arxiv.org/abs/2607.00132v1, DOI:
   https://doi.org/10.1214/26-ecp829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.Moments.KreinCriterion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Krein Criterion for Subdensities on the Positive Half-Line

This module formalizes the subdensity Krein moment-indeterminacy criterion (`prop:subkrein`,
`eq:krein`) from Martin Minchev, *"On a moment determinacy conjecture of Bertoin and Yor"*
(`arXiv:2607.00132`).

Given a Borel probability measure `μ` on `ℝ` with all positive moments and a non-zero absolutely
continuous submeasure `ν₀(dx) = h(x) dx ≤ μ(dx)` on `(0, ∞)` satisfying the logarithmic Krein
integral condition on `(c, ∞)` for some `c > 0`, normalizing `ν₀` to a probability measure `νtilde`
yields a distinct probability measure `νtilde_bullet` on `(0, ∞)` with the same moments via the
half-line Krein criterion; recombining `ν₀((0, ∞)) • νtilde_bullet + (μ - ν₀)` produces a
probability measure `ν ≠ μ` sharing all polynomial moments with `μ` (and preserving zero mass on
`(-∞, 0]`).

## Main declarations

* `Papers.«arxiv-2607.00132».exists_ne_same_moments_of_subdensity_lintegral`:
  constructs a distinct probability measure sharing all moments with `μ` (and preserving
  `(μ : Measure ℝ) (Set.Iic 0) = 0`) under the `lintegral` form of the half-line Krein condition.
* `Papers.«arxiv-2607.00132».not_isMomentDeterminate_of_subdensity_lintegral`:
  moment-indeterminacy conclusion from the `lintegral` subdensity Krein condition.
* `Papers.«arxiv-2607.00132».not_isMomentDeterminate_of_subdensity`:
  `IntegrableOn` formulation of the Krein criterion for subdensities.
-/

public section

namespace Papers.arxiv_2607_00132

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Subdensity Krein construction on the positive half-line (extended nonnegative integral form):
if a Borel probability measure `μ` on `ℝ` has finite moments of all positive orders and dominates
`(volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x))` where `h` is strictly
positive on `(c ^ 2, ∞)` for some `c > 0` and satisfies
`∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) < ∞`, then there
exists a probability measure `ν ≠ μ` sharing all moments with `μ` and preserving zero mass on
`Set.Iic 0`. -/
theorem exists_ne_same_moments_of_subdensity_lintegral
    (μ : ProbabilityMeasure ℝ)
    (hμ_mom : ∀ k : ℕ, 1 ≤ k → Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤
      (μ : Measure ℝ))
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < h x)
    (hlog : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) < ∞) :
    ∃ ν : ProbabilityMeasure ℝ, ν ≠ μ ∧
      ((μ : Measure ℝ) (Set.Iic 0) = 0 → (ν : Measure ℝ) (Set.Iic 0) = 0) ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) := by
  let ν₀ : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hν₀_pos : 0 < ν₀ (Set.Ioi (0 : ℝ)) := by
    rw [withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Set.inter_self]
    refine lt_of_lt_of_le ?_ (lintegral_mono_set (Set.Ioi_subset_Ioi (sq_nonneg c)))
    rw [lintegral_pos_iff_support hm.ennreal_ofReal]
    have hvol : (0 : ℝ≥0∞) < (volume.restrict (Set.Ioi (c ^ 2))) (Set.Ioi (c ^ 2)) := by
      rw [Measure.restrict_apply_self, Real.volume_Ioi]
      simp
    refine lt_of_lt_of_le hvol (measure_mono fun x hx ↦ ?_)
    exact (ENNReal.ofReal_pos.mpr (hpos x hx)).ne'
  have hν₀_Iic : ν₀ (Set.Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ from by ext x; simp,
      Measure.restrict_empty, lintegral_zero_measure]
  have hν₀_univ : ν₀ Set.univ = ν₀ (Set.Ioi (0 : ℝ)) := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioi, Set.inter_self]
  have hν₀_le_one : ν₀ (Set.Ioi (0 : ℝ)) ≤ 1 := by
    calc ν₀ (Set.Ioi (0 : ℝ)) ≤ (μ : Measure ℝ) (Set.Ioi (0 : ℝ)) := hsub (Set.Ioi 0)
      _ ≤ 1 := prob_le_one
  have hν₀_lt_top : ν₀ (Set.Ioi (0 : ℝ)) < ∞ := hν₀_le_one.trans_lt ENNReal.one_lt_top
  have hν₀_ne_zero : ν₀ (Set.Ioi (0 : ℝ)) ≠ 0 := hν₀_pos.ne'
  have hν₀_ne_top : ν₀ (Set.Ioi (0 : ℝ)) ≠ ∞ := hν₀_lt_top.ne
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨by rw [hν₀_univ]; exact hν₀_lt_top⟩
  let m₀ : ℝ≥0∞ := ν₀ (Set.Ioi (0 : ℝ))
  let C : ℝ := m₀.toReal⁻¹
  have hm₀_toReal_pos : 0 < m₀.toReal := ENNReal.toReal_pos hν₀_ne_zero hν₀_ne_top
  have hC_pos : 0 < C := inv_pos.mpr hm₀_toReal_pos
  have hC_ofReal : ENNReal.ofReal C = m₀⁻¹ := by
    rw [show C = m₀.toReal⁻¹ from rfl, ENNReal.ofReal_inv_of_pos hm₀_toReal_pos,
      ENNReal.ofReal_toReal hν₀_ne_top]
  let νtilde_meas : Measure ℝ := m₀⁻¹ • ν₀
  have hνtilde_prob : IsProbabilityMeasure νtilde_meas := isProbabilityMeasure_iff.mpr (by
    rw [smul_apply, smul_eq_mul, hν₀_univ]
    exact ENNReal.inv_mul_cancel hν₀_ne_zero hν₀_ne_top)
  have hνtilde_wd :
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (C * h x)) =
        νtilde_meas := by
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs]
    have heq : (fun x : ℝ ↦ ENNReal.ofReal (C * h x)) =
        fun x : ℝ ↦ m₀⁻¹ * ENNReal.ofReal (h x) := by
      funext x
      rw [ENNReal.ofReal_mul hC_pos.le, hC_ofReal]
    rw [heq, lintegral_const_mul _ hm.ennreal_ofReal]
  let νtilde : ProbabilityMeasure ℝ := ⟨νtilde_meas, hνtilde_prob⟩
  have hνtilde_hm : Measurable (fun x : ℝ ↦ C * h x) := hm.const_mul C
  have hνtilde_hnn : ∀ x : ℝ, 0 ≤ C * h x := fun x ↦ mul_nonneg hC_pos.le (hnn x)
  have hνtilde_mom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (νtilde : Measure ℝ) := by
    intro k
    have hμ_k : Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) := by
      rcases k with _ | k
      · simpa only [pow_zero] using integrable_const (1 : ℝ)
      · exact hμ_mom (k + 1) (Nat.succ_pos k)
    have hm₀_inv_ne_top : m₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hν₀_ne_zero
    exact (hμ_k.mono_measure hsub).smul_measure hm₀_inv_ne_top
  have hνtilde_hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < C * h x := fun x hx ↦
    mul_pos hC_pos (hpos x hx)
  have hνtilde_hlog :
      (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (C * h (x ^ 2))) / (1 + x ^ 2))) < ∞ := by
    have hC_int : Integrable (fun x : ℝ ↦ (-Real.log C) / (1 + x ^ 2)) volume := by
      simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (-Real.log C)
    have hC_lint :
        (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log C) / (1 + x ^ 2))) < ∞ := by
      have h1 : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log C) / (1 + x ^ 2))) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal ((-Real.log C) / (1 + x ^ 2)) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      have h2 : (∫⁻ x : ℝ, ENNReal.ofReal ((-Real.log C) / (1 + x ^ 2))) ≤
          ∫⁻ x : ℝ, ‖(-Real.log C) / (1 + x ^ 2)‖ₑ :=
        lintegral_mono fun x ↦ Real.ofReal_le_eNorm _
      exact (h1.trans h2).trans_lt hC_int.2
    have hmono :
        (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (C * h (x ^ 2))) / (1 + x ^ 2))) ≤
          ∫⁻ x in Set.Ioi c,
            (ENNReal.ofReal ((-Real.log C) / (1 + x ^ 2)) +
              ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      have hx_sq : x ^ 2 ∈ Set.Ioi (c ^ 2) := by
        rw [Set.mem_Ioi]; nlinarith [Set.mem_Ioi.mp hx]
      have hpos_hx : 0 < h (x ^ 2) := hpos (x ^ 2) hx_sq
      have hlog_eq : (-Real.log (C * h (x ^ 2))) / (1 + x ^ 2) =
          (-Real.log C) / (1 + x ^ 2) + (-Real.log (h (x ^ 2))) / (1 + x ^ 2) := by
        rw [Real.log_mul hC_pos.ne' hpos_hx.ne']
        ring
      rw [hlog_eq]
      exact ENNReal.ofReal_add_le
    have hC_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal ((-Real.log C) / (1 + x ^ 2)) := by
      fun_prop
    rw [lintegral_add_left hC_meas] at hmono
    exact hmono.trans_lt (ENNReal.add_lt_top.mpr ⟨hC_lint, hlog⟩)
  obtain ⟨νtilde_bullet, hνtb_ne, hνtb_Iic, hνtb_mom⟩ :=
    ProbabilityTheory.exists_ne_probabilityMeasure_same_moments_of_krein_halfLine
      νtilde hνtilde_hm hνtilde_hnn hνtilde_wd.le hνtilde_mom hc hνtilde_hpos hνtilde_hlog
  have hνtilde_Iic : (νtilde : Measure ℝ) (Set.Iic 0) = 0 := by
    change (m₀⁻¹ • ν₀) (Set.Iic 0) = 0
    rw [smul_apply, smul_eq_mul, hν₀_Iic, mul_zero]
  have hνtb_Iic_zero : (νtilde_bullet : Measure ℝ) (Set.Iic 0) = 0 := hνtb_Iic hνtilde_Iic
  let μ₀ : Measure ℝ := (μ : Measure ℝ) - ν₀
  have hμ_decomp : μ₀ + ν₀ = (μ : Measure ℝ) := Measure.sub_add_cancel_of_le hsub
  let μtilde_meas : Measure ℝ := m₀ • (νtilde_bullet : Measure ℝ) + μ₀
  have hμtilde_prob : IsProbabilityMeasure μtilde_meas := isProbabilityMeasure_iff.mpr (by
    rw [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    change ν₀ (Set.Ioi (0 : ℝ)) + μ₀ Set.univ = 1
    rw [← hν₀_univ, add_comm, ← add_apply, hμ_decomp, measure_univ])
  let μtilde : ProbabilityMeasure ℝ := ⟨μtilde_meas, hμtilde_prob⟩
  refine ⟨μtilde, ?_, ?_, fun k ↦ ?_⟩
  · intro heq
    apply hνtb_ne
    ext s hs
    have hs_eq : μtilde_meas s = (ν₀ + μ₀) s := by
      have hval : μtilde_meas = (μ : Measure ℝ) := congrArg Subtype.val heq
      rw [hval, ← hμ_decomp, add_comm]
    rw [add_apply, add_apply, smul_apply, smul_eq_mul] at hs_eq
    have hμ₀_ne_top : μ₀ s ≠ ∞ :=
      ((Measure.sub_le (s := s)).trans_lt (measure_lt_top (μ : Measure ℝ) s)).ne
    have hmul_eq : m₀ * (νtilde_bullet : Measure ℝ) s = ν₀ s :=
      (WithTop.add_right_inj hμ₀_ne_top).mp hs_eq
    have hνtilde_s : m₀ * (νtilde : Measure ℝ) s = ν₀ s := by
      change m₀ * (m₀⁻¹ • ν₀) s = ν₀ s
      rw [smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hν₀_ne_zero hν₀_ne_top, one_mul]
    rw [← hνtilde_s] at hmul_eq
    exact (ENNReal.mul_right_inj hν₀_ne_zero hν₀_ne_top).mp hmul_eq
  · intro hμ_Iic
    have hμ₀_Iic : μ₀ (Set.Iic 0) = 0 :=
      le_antisymm ((Measure.sub_le (s := Set.Iic 0)).trans hμ_Iic.le) (by positivity)
    change μtilde_meas (Set.Iic 0) = 0
    rw [add_apply, smul_apply, smul_eq_mul, hνtb_Iic_zero, mul_zero,
      hμ₀_Iic, zero_add]
  · have hμ_k : Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) := by
      rcases k with _ | k
      · simpa only [pow_zero] using integrable_const (1 : ℝ)
      · exact hμ_mom (k + 1) (Nat.succ_pos k)
    have hdecomp_k : Integrable (fun x : ℝ ↦ x ^ k) μ₀ ∧ Integrable (fun x : ℝ ↦ x ^ k) ν₀ := by
      have hk := hμ_k
      rwa [← hμ_decomp, integrable_add_measure] at hk
    have hsmul_int : Integrable (fun x : ℝ ↦ x ^ k) (m₀ • (νtilde_bullet : Measure ℝ)) :=
      (hνtb_mom k).1.smul_measure hν₀_ne_top
    refine ⟨integrable_add_measure.mpr ⟨hsmul_int, hdecomp_k.1⟩, ?_⟩
    change ∫ x : ℝ, x ^ k ∂(m₀ • (νtilde_bullet : Measure ℝ) + μ₀) =
      ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)
    have hνtilde_k_eq :
        m₀.toReal * ∫ x : ℝ, x ^ k ∂(νtilde : Measure ℝ) = ∫ x : ℝ, x ^ k ∂ν₀ := by
      change m₀.toReal * ∫ x : ℝ, x ^ k ∂(m₀⁻¹ • ν₀) = ∫ x : ℝ, x ^ k ∂ν₀
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc,
        mul_inv_cancel₀ hm₀_toReal_pos.ne', one_mul]
    rw [integral_add_measure hsmul_int hdecomp_k.1, integral_smul_measure, smul_eq_mul,
      (hνtb_mom k).2, hνtilde_k_eq, add_comm, ← integral_add_measure hdecomp_k.1 hdecomp_k.2,
      hμ_decomp]

/-- Krein criterion for subdensities on the positive half-line (extended nonnegative integral
form): if a Borel probability measure `μ` on `ℝ` with all positive moments dominates a non-zero
absolutely continuous submeasure on `(0, ∞)` whose density `h` is strictly positive on `(c ^ 2, ∞)`
for some `c > 0` and satisfies
`∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) < ∞`, then `μ` is not
moment-determinate. -/
theorem not_isMomentDeterminate_of_subdensity_lintegral
    (μ : ProbabilityMeasure ℝ)
    (hμ_mom : ∀ k : ℕ, 1 ≤ k → Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤
      (μ : Measure ℝ))
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < h x)
    (hlog : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) < ∞) :
    ¬ IsMomentDeterminate μ := by
  intro hdet
  obtain ⟨ν, hne, -, hν_mom⟩ :=
    exists_ne_same_moments_of_subdensity_lintegral μ hμ_mom hm hnn hsub hc hpos hlog
  exact hne (hdet.eq_of_forall_integral_pow_eq hν_mom)

/-- **Krein criterion for subdensities**: if a Borel probability measure `μ` on `ℝ` with finite
moments of all positive orders dominates a non-zero absolutely continuous submeasure
`(volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x))` where `h` is strictly
positive on `(c ^ 2, ∞)` for some `c > 0` and `x ↦ (-Real.log (h (x ^ 2))) / (1 + x ^ 2)` is
integrable on `(c, ∞)`, then `μ` is not moment-determinate. -/
theorem not_isMomentDeterminate_of_subdensity
    (μ : ProbabilityMeasure ℝ)
    (hμ_mom : ∀ k : ℕ, 1 ≤ k → Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤
      (μ : Measure ℝ))
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < h x)
    (hlog : IntegrableOn (fun x : ℝ ↦ (-Real.log (h (x ^ 2))) / (1 + x ^ 2))
      (Set.Ioi c) volume) :
    ¬ IsMomentDeterminate μ := by
  refine not_isMomentDeterminate_of_subdensity_lintegral μ hμ_mom hm hnn hsub hc hpos ?_
  have hle : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) ≤
      ∫⁻ x in Set.Ioi c, ‖(-Real.log (h (x ^ 2))) / (1 + x ^ 2)‖ₑ :=
    lintegral_mono_ae (Filter.Eventually.of_forall fun x ↦ Real.ofReal_le_eNorm _)
  exact hle.trans_lt hlog.2

end Papers.arxiv_2607_00132
