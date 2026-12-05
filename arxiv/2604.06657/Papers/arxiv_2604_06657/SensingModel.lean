module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sensing Subsystem Model and Exact Radial Interference Integrals

This module formalizes the deterministic radar sensing subsystem definitions, bounded dual-slope
path-loss model, main-lobe angular sector, and exact radial / hypergeometric interference
integrals (Section IV-A and Appendix B) of Zhang, Yao, Yang, and Mei, "Network-Wide PAoI
Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified Framework for Spatial Partitioning
Toward xURLLC" (`arXiv:2604.06657v1`), under standard Lean axioms.

## Main declarations

- `boundedPathLoss`: dual-slope bounded path-loss model `r ↦ min 1 (r ^ (-α))` with nonnegativity,
  near/far-field evaluations, and measurability.
- `sensingSector`: main-lobe angular sector `{x ∈ ℝ² | x ≠ 0 ∧ |arg (x₀ + i x₁)| ≤ Θ}` and its
  measurability.
- `integral_Ioo_nearField_interference`, `ordinaryHypergeometricCut_one_sub_two_div_re`,
  `ordinaryHypergeometricCut_one_sub_two_div_nonneg`, `integral_Ioi_farField_interference`,
  `integrableOn_Ioi_radial_interference`, `integral_Ioi_radial_interference`: exact near-field and
  far-field radial interference integrals and Gauss hypergeometric `₂F₁(1, 1 - 2/α; 2 - 2/α; -ρ)`
  evaluation via Euler's Beta integral.
- `echoPower`, `etaSensing`, `rhoSensing`, `etaSensing_mul_rpow_div_mul_P`,
  `singleApDetectionProb`, `networkSensingCoverageProb`, `uncondDetectionProb`: received radar echo
  power, threshold coefficients, conditional single-AP detection probability `ℙ_sg(r)` (`Eq. (9)`),
  network sensing coverage probability `ℙ_cv^s` (`Eq. (8)`), and
  unconditional per-AP detection probability `p(x)`, together with positivity, unit-interval bounds,
  continuity, and integrability/measurability lemmas.

## Source correspondence

- Bounded path-loss model and sensing sector: `bare_jrnl.tex:849`.
- Received echo power `P_ech` and auxiliary coefficients `η_s`, `ρ(r)`: `bare_jrnl.tex:858`,
  `bare_jrnl.tex:874`, `bare_jrnl.tex:1477`.
- `Eq. (8)` (`\label{sens_prob}`, `bare_jrnl.tex:867`): `networkSensingCoverageProb`.
- `Eq. (9)` (`bare_jrnl.tex:872`): `singleApDetectionProb`.
- Unconditional single-AP detection probability `p(x)`: `bare_jrnl.tex:1454`.
- Near-field and far-field `₂F₁` radial interference integrals: `bare_jrnl.tex:1498–1509`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_06657

public section

noncomputable section

open MeasureTheory Set PaperLib

/-! ### Bounded path-loss model and sensing angular sector -/

/-- Dual-slope bounded path-loss model `r ↦ min 1 (r ^ (-α))`. -/
def boundedPathLoss (α r : ℝ) : ℝ := min 1 (r ^ (-α))

/-- Definitional equation for `boundedPathLoss`. -/
theorem boundedPathLoss_def : boundedPathLoss = fun α r : ℝ ↦ min 1 (r ^ (-α)) := by rfl

/-- Pointwise evaluation of `boundedPathLoss`. -/
@[simp]
theorem boundedPathLoss_apply (α r : ℝ) : boundedPathLoss α r = min 1 (r ^ (-α)) := by rfl

/-- Bounded path loss is nonnegative for nonnegative distances. -/
theorem boundedPathLoss_nonneg {α r : ℝ} (hr : 0 ≤ r) : 0 ≤ boundedPathLoss α r :=
  le_min zero_le_one (Real.rpow_nonneg hr _)

/-- Bounded path loss equals `1` in the near-field region `0 < r ≤ 1`. -/
theorem boundedPathLoss_of_mem_Ioc {α r : ℝ} (hα : 0 ≤ α) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    boundedPathLoss α r = 1 := by
  rw [boundedPathLoss_apply, min_eq_left]
  rw [Real.rpow_neg hr0.le, one_le_inv₀ (Real.rpow_pos_of_pos hr0 α)]
  exact Real.rpow_le_one hr0.le hr1 hα

/-- Bounded path loss equals `r ^ (-α)` in the far-field region `1 ≤ r`. -/
theorem boundedPathLoss_of_one_le {α r : ℝ} (hα : 0 ≤ α) (hr : 1 ≤ r) :
    boundedPathLoss α r = r ^ (-α) := by
  rw [boundedPathLoss_apply, min_eq_right]
  rw [Real.rpow_neg (zero_le_one.trans hr), inv_le_one_iff₀]
  exact Or.inr (Real.one_le_rpow hr hα)

/-- Measurability of `boundedPathLoss α`. -/
theorem measurable_boundedPathLoss (α : ℝ) : Measurable (boundedPathLoss α) := by
  rw [boundedPathLoss_def]
  exact measurable_const.min (measurable_id.pow_const (-α))

/-- Main-lobe angular sector of half-beamwidth `Θ` in `ℝ²`. -/
def sensingSector (Θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ≠ 0 ∧ |Complex.arg ⟨x 0, x 1⟩| ≤ Θ}

/-- Definitional equation for `sensingSector`. -/
theorem sensingSector_def :
    sensingSector = fun Θ : ℝ ↦
      {x : EuclideanSpace ℝ (Fin 2) | x ≠ 0 ∧ |Complex.arg ⟨x 0, x 1⟩| ≤ Θ} := by rfl

/-- Membership characterization for `sensingSector`. -/
@[simp]
theorem mem_sensingSector_iff (Θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ sensingSector Θ ↔ x ≠ 0 ∧ |Complex.arg ⟨x 0, x 1⟩| ≤ Θ := by rfl

private def toComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

private lemma continuous_toComplex : Continuous toComplex := by
  have heq : toComplex = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
    funext fun x ↦ by apply Complex.ext <;> simp [toComplex]
  rw [heq]
  exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj 0).continuous).add
    ((Complex.continuous_ofReal.comp (EuclideanSpace.proj 1).continuous).mul continuous_const)

/-- Measurability of `sensingSector Θ`. -/
theorem measurableSet_sensingSector (Θ : ℝ) : MeasurableSet (sensingSector Θ) :=
  (measurableSet_singleton 0).compl.inter (measurableSet_le
    (continuous_abs.measurable.comp (Complex.measurable_arg.comp continuous_toComplex.measurable))
    measurable_const)

/-! ### Exact radial interference integrals and hypergeometric identity -/

private lemma neg_real_mem_cutPlane {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (-(ρ : ℂ)) ∈ Complex.cutPlane := by
  rw [Complex.mem_cutPlane_iff]
  rintro ⟨_, hle⟩
  simp only [Complex.neg_re, Complex.ofReal_re] at hle
  linarith

private lemma Ioo_zero_one_union_Ioi_one_ae_eq :
    (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 1) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hsub : (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 1) \ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      rintro (⟨hx0, _⟩ | hx1)
      · exact hx0
      · exact zero_lt_one.trans hx1
    rw [hsub, measure_empty]
  · have hsub : Set.Ioi (0 : ℝ) \ (Set.Ioo 0 1 ∪ Set.Ioi 1) ⊆ {(1 : ℝ)} := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, not_or, not_and,
        not_lt] at hx
      exact le_antisymm hx.2.2 (hx.2.1 hx.1)
    exact measure_mono_null hsub Real.volume_singleton

/-- Integrability of the Euler Beta integrand `t ↦ t ^ (-2 / α) / (1 + ρ * t)` on `(0, 1)`. -/
theorem integrableOn_beta_kernel {α ρ : ℝ} (hα : 2 < α) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-2 / α) / (1 + ρ * t)) (Set.Ioo 0 1) := by
  have hlt : -1 < -2 / α := by
    rw [neg_div, neg_lt_neg_iff]
    exact (div_lt_one (by linarith)).mpr hα
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-2 / α)) (Set.Ioo 0 1) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' hlt
  refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hden : 1 ≤ 1 + ρ * t := le_add_of_nonneg_right (mul_nonneg hρ ht.1.le)
  have hnum : 0 ≤ t ^ (-2 / α) := Real.rpow_nonneg ht.1.le _
  rw [Real.norm_of_nonneg (div_nonneg hnum (zero_le_one.trans hden))]
  exact div_le_self hnum hden

/-- Exact near-field radial interference integral on `(0, 1)`. -/
theorem integral_Ioo_nearField_interference (ρ : ℝ) :
    ∫ ϱ in Set.Ioo (0 : ℝ) 1, ϱ * (ρ / (1 + ρ)) = ρ / (2 * (1 + ρ)) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const, integral_id]
  norm_num
  rw [div_mul_div_comm, one_mul]

/-- Euler Beta integral evaluation of `₂F₁(1, 1 - 2/α; 2 - 2/α; -ρ)` for `α > 2` and `ρ ≥ 0`. -/
theorem ordinaryHypergeometricCut_one_sub_two_div_re {α ρ : ℝ} (hα : 2 < α) (hρ : 0 ≤ ρ) :
    (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))
      (-(ρ : ℂ))).re =
      ((α - 2) / α) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-2 / α) / (1 + ρ * t) := by
  have hα0 : 0 < α := by linarith
  let b : ℂ := 1 - 2 / (α : ℂ)
  let c : ℂ := 2 - 2 / (α : ℂ)
  have hb_re : 0 < b.re := by
    dsimp only [b]
    rw [show (1 : ℂ) - 2 / (α : ℂ) = ((1 - 2 / α : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, sub_pos]
    exact (div_lt_one hα0).mpr hα
  have hb_ne : b ≠ 0 := by intro h; rw [h, Complex.zero_re] at hb_re; exact lt_irrefl 0 hb_re
  have hcb_eq : c - b = 1 := by dsimp only [b, c]; ring
  have hcb_re : 0 < (c - b).re := by rw [hcb_eq, Complex.one_re]; exact zero_lt_one
  rw [Complex.ordinaryHypergeometricCut_def,
    Complex.regularizedGaussHGFunCut_eq_betaIntegral 1 hb_re hcb_re (neg_real_mem_cutPlane hρ)]
  have hGamma : Complex.Gamma c * (Complex.Gamma b * Complex.Gamma (c - b))⁻¹ = b := by
    rw [hcb_eq, Complex.Gamma_one, mul_one, show c = b + 1 by dsimp only [b, c]; ring,
      Complex.Gamma_add_one b hb_ne, mul_assoc,
      mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hb_re), mul_one]
  rw [← mul_assoc, hGamma]
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) *
        (1 - (t : ℂ) * (-(ρ : ℂ))) ^ (-(1 : ℂ)))
      (fun t : ℝ ↦ ((t ^ (-2 / α) / (1 + ρ * t) : ℝ) : ℂ)) (Set.Ioo 0 1) := by
    intro t ht
    dsimp only
    have hpow1 : (t : ℂ) ^ (b - 1) = ((t ^ (-2 / α) : ℝ) : ℂ) := by
      rw [show b - 1 = ((-2 / α : ℝ) : ℂ) by dsimp only [b]; push_cast; ring,
        Complex.ofReal_cpow ht.1.le]
    have hpow2 : (1 - (t : ℂ)) ^ (c - b - 1) = 1 := by rw [hcb_eq, sub_self, Complex.cpow_zero]
    have hpow3 : (1 - (t : ℂ) * (-(ρ : ℂ))) ^ (-(1 : ℂ)) = ((1 + ρ * t : ℝ) : ℂ)⁻¹ := by
      rw [Complex.cpow_neg_one]; push_cast; ring_nf
    rw [hpow1, hpow2, mul_one, hpow3, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hint_c : ∫ t in Set.Ioo (0 : ℝ) 1, ((t ^ (-2 / α) / (1 + ρ * t) : ℝ) : ℂ) =
      ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-2 / α) / (1 + ρ * t) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrableOn_beta_kernel hα hρ)
  rw [hint_c,
    show b = (((α - 2) / α : ℝ) : ℂ) by dsimp only [b]; push_cast; field_simp [hα0.ne'],
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Nonnegativity of the real part of `₂F₁(1, 1 - 2/α; 2 - 2/α; -ρ)` for `α > 2` and `ρ ≥ 0`. -/
theorem ordinaryHypergeometricCut_one_sub_two_div_nonneg {α ρ : ℝ} (hα : 2 < α) (hρ : 0 ≤ ρ) :
    0 ≤ (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))
      (-(ρ : ℂ))).re := by
  rw [ordinaryHypergeometricCut_one_sub_two_div_re hα hρ]
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (setIntegral_nonneg measurableSet_Ioo
    fun t ht ↦ div_nonneg (Real.rpow_nonneg ht.1.le _) (by linarith [mul_nonneg hρ ht.1.le]))

/-- Exact far-field radial interference integral on `(1, ∞)` via `t = ϱ ^ (-α)`. -/
theorem integral_Ioi_farField_interference {α ρ : ℝ} (hα : 2 < α) (hρ : 0 ≤ ρ) :
    ∫ ϱ in Set.Ioi (1 : ℝ), (ρ * ϱ ^ (1 - α)) / (1 + ρ * ϱ ^ (-α)) =
      (ρ / (α - 2)) * (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ))
        (2 - 2 / (α : ℂ)) (-(ρ : ℂ))).re := by
  have hα0 : 0 < α := by linarith
  let f : ℝ → ℝ := fun ϱ ↦ ϱ ^ (-α)
  have himg : f '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, f]; constructor
    · rintro ⟨ϱ, hϱ, rfl⟩
      refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hϱ) (-α), ?_⟩
      rw [Real.rpow_neg (zero_lt_one.trans hϱ).le, inv_lt_one_iff₀]
      exact Or.inr (Real.one_lt_rpow hϱ hα0)
    · rintro ⟨ht0, ht1⟩
      refine ⟨t ^ (-1 / α), ?_, ?_⟩
      · rw [neg_div, Real.rpow_neg ht0.le, one_lt_inv_iff₀]
        exact ⟨Real.rpow_pos_of_pos ht0 _, Real.rpow_lt_one ht0.le ht1 (one_div_pos.mpr hα0)⟩
      · rw [← Real.rpow_mul ht0.le, neg_div, neg_mul_neg, one_div_mul_cancel hα0.ne',
          Real.rpow_one]
  let g : ℝ → ℝ := fun t ↦ (ρ / α) * (t ^ (-2 / α) / (1 + ρ * t))
  have hderiv : ∀ ϱ ∈ Set.Ioi (1 : ℝ),
      HasDerivWithinAt f ((-α) * ϱ ^ (-α - 1)) (Set.Ioi 1) ϱ := fun ϱ hϱ ↦
    (Real.hasDerivAt_rpow_const (p := -α) (Or.inl (zero_lt_one.trans hϱ).ne')).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi (1 : ℝ)) :=
    (Real.rpow_left_injOn (neg_ne_zero.mpr hα0.ne')).mono (fun _ h ↦ (zero_lt_one.trans h).le)
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hsub
  have heq : Set.EqOn (fun ϱ ↦ |(-α) * ϱ ^ (-α - 1)| • g (f ϱ))
      (fun ϱ ↦ (ρ * ϱ ^ (1 - α)) / (1 + ρ * ϱ ^ (-α))) (Set.Ioi (1 : ℝ)) := by
    intro ϱ (hϱ : 1 < ϱ)
    have hϱ0 : 0 < ϱ := zero_lt_one.trans hϱ
    have habs : |(-α) * ϱ ^ (-α - 1)| = α * ϱ ^ (-α - 1) := by
      rw [abs_mul, abs_neg, abs_of_pos hα0, abs_of_pos (Real.rpow_pos_of_pos hϱ0 _)]
    have hpow2 : (ϱ ^ (-α)) ^ (-2 / α) = ϱ ^ (2 : ℝ) := by
      rw [← Real.rpow_mul hϱ0.le]; congr 1; field_simp [hα0.ne']
    have hpow3 : ϱ ^ (-α - 1) * ϱ ^ (2 : ℝ) = ϱ ^ (1 - α) := by
      rw [← Real.rpow_add hϱ0]; congr 1; ring
    dsimp only [smul_eq_mul, g, f]
    rw [habs, hpow2]
    calc
      (α * ϱ ^ (-α - 1)) * ((ρ / α) * (ϱ ^ (2 : ℝ) / (1 + ρ * ϱ ^ (-α))))
          = (ρ * (ϱ ^ (-α - 1) * ϱ ^ (2 : ℝ))) / (1 + ρ * ϱ ^ (-α)) := by field_simp [hα0.ne']
      _ = (ρ * ϱ ^ (1 - α)) / (1 + ρ * ϱ ^ (-α)) := by rw [hpow3]
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← hsub]
  simp only [g, integral_const_mul, ordinaryHypergeometricCut_one_sub_two_div_re hα hρ]
  have hα2 : α - 2 ≠ 0 := by linarith
  field_simp [hα0.ne', hα2]

private lemma integrableOn_nearField_interference {α ρ : ℝ} (hα : 2 < α) :
    IntegrableOn
      (fun ϱ : ℝ ↦ ϱ * (ρ * boundedPathLoss α ϱ / (1 + ρ * boundedPathLoss α ϱ)))
      (Set.Ioo 0 1) := by
  have hcont : ContinuousOn (fun ϱ : ℝ ↦ ϱ * (ρ / (1 + ρ))) (Set.Icc 0 1) := by fun_prop
  refine ((hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
    (fun ϱ hϱ ↦ ?_) measurableSet_Ioo
  rw [boundedPathLoss_of_mem_Ioc (by linarith) hϱ.1 hϱ.2.le, mul_one]

private lemma integrableOn_farField_interference {α ρ : ℝ} (hα : 2 < α) (hρ : 0 ≤ ρ) :
    IntegrableOn
      (fun ϱ : ℝ ↦ ϱ * (ρ * boundedPathLoss α ϱ / (1 + ρ * boundedPathLoss α ϱ)))
      (Set.Ioi 1) := by
  have hint : IntegrableOn (fun ϱ : ℝ ↦ ϱ ^ (1 - α)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine (hint.const_mul ρ).mono' (Measurable.aestronglyMeasurable
    (measurable_id.mul ((measurable_const.mul (measurable_boundedPathLoss α)).div
      (measurable_const.add (measurable_const.mul (measurable_boundedPathLoss α)))))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ϱ (hϱ : 1 < ϱ)
  have hϱ0 : 0 < ϱ := zero_lt_one.trans hϱ
  rw [boundedPathLoss_of_one_le (by linarith) hϱ.le]
  have hnum : 0 ≤ ϱ * (ρ * ϱ ^ (-α)) :=
    mul_nonneg hϱ0.le (mul_nonneg hρ (Real.rpow_nonneg hϱ0.le _))
  have hden : 1 ≤ 1 + ρ * ϱ ^ (-α) :=
    le_add_of_nonneg_right (mul_nonneg hρ (Real.rpow_nonneg hϱ0.le _))
  have hmul_eq : ϱ * (ρ * ϱ ^ (-α)) = ρ * ϱ ^ (1 - α) := by
    rw [mul_left_comm]
    congr 1
    calc ϱ * ϱ ^ (-α) = ϱ ^ (1 : ℝ) * ϱ ^ (-α) := by rw [Real.rpow_one]
      _ = ϱ ^ (1 - α) := by rw [← Real.rpow_add hϱ0, sub_eq_add_neg]
  calc
    ‖ϱ * (ρ * ϱ ^ (-α) / (1 + ρ * ϱ ^ (-α)))‖
        = ϱ * (ρ * ϱ ^ (-α)) / (1 + ρ * ϱ ^ (-α)) := by
          rw [mul_div_assoc', Real.norm_of_nonneg (div_nonneg hnum (zero_le_one.trans hden))]
    _ ≤ ϱ * (ρ * ϱ ^ (-α)) := div_le_self hnum hden
    _ = ρ * ϱ ^ (1 - α) := hmul_eq

/-- Integrability on `(0, ∞)` of the radial interference integrand under bounded path loss. -/
theorem integrableOn_Ioi_radial_interference {α ρ : ℝ} (hα : 2 < α) (hρ : 0 ≤ ρ) :
    IntegrableOn
      (fun ϱ : ℝ ↦ ϱ * (ρ * boundedPathLoss α ϱ / (1 + ρ * boundedPathLoss α ϱ)))
      (Set.Ioi 0) := by
  rw [← integrableOn_congr_set_ae Ioo_zero_one_union_Ioi_one_ae_eq]
  exact (integrableOn_nearField_interference hα).union (integrableOn_farField_interference hα hρ)

/-- Exact radial interference integral on `(0, ∞)` under the bounded path-loss model. -/
theorem integral_Ioi_radial_interference {α ρ : ℝ} (hα : 2 < α) (hρ : 0 ≤ ρ) :
    ∫ ϱ in Set.Ioi (0 : ℝ), ϱ * (ρ * boundedPathLoss α ϱ / (1 + ρ * boundedPathLoss α ϱ)) =
      ρ / (2 * (1 + ρ)) + (ρ / (α - 2)) *
        (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))
          (-(ρ : ℂ))).re := by
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h2 h1.2
  rw [← setIntegral_congr_set Ioo_zero_one_union_Ioi_one_ae_eq,
    setIntegral_union hdisj measurableSet_Ioi (integrableOn_nearField_interference hα)
      (integrableOn_farField_interference hα hρ)]
  have h1 : (∫ ϱ in Set.Ioo (0 : ℝ) 1,
      ϱ * (ρ * boundedPathLoss α ϱ / (1 + ρ * boundedPathLoss α ϱ))) = ρ / (2 * (1 + ρ)) := by
    rw [← integral_Ioo_nearField_interference ρ]
    exact setIntegral_congr_fun measurableSet_Ioo fun ϱ hϱ ↦ by
      rw [boundedPathLoss_of_mem_Ioc (by linarith) hϱ.1 hϱ.2.le, mul_one]
  have h2 : (∫ ϱ in Set.Ioi (1 : ℝ),
      ϱ * (ρ * boundedPathLoss α ϱ / (1 + ρ * boundedPathLoss α ϱ))) =
      (ρ / (α - 2)) * (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ))
        (2 - 2 / (α : ℂ)) (-(ρ : ℂ))).re := by
    rw [← integral_Ioi_farField_interference hα hρ]
    refine setIntegral_congr_fun measurableSet_Ioi fun ϱ (hϱ : 1 < ϱ) ↦ ?_
    have hϱ0 : 0 < ϱ := zero_lt_one.trans hϱ
    rw [boundedPathLoss_of_one_le (by linarith) hϱ.le, mul_div_assoc', mul_left_comm]
    congr 2
    calc ϱ * ϱ ^ (-α) = ϱ ^ (1 : ℝ) * ϱ ^ (-α) := by rw [Real.rpow_one]
      _ = ϱ ^ (1 - α) := by rw [← Real.rpow_add hϱ0, sub_eq_add_neg]
  rw [h1, h2]

/-! ### Echo power, threshold parameters, and sensing coverage probabilities -/

/-- Received radar echo power `P_ech` from a target at range `r` with RCS realization `σ`. -/
def echoPower (P ς_t ς_r : ℝ) (N : ℕ) (lamW σ r α : ℝ) : ℝ :=
  P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 * σ / ((4 * Real.pi) ^ 3 * r ^ (2 * α))

/-- Definitional equation for `echoPower`. -/
theorem echoPower_def :
    echoPower = fun (P ς_t ς_r : ℝ) (N : ℕ) (lamW σ r α : ℝ) ↦
      P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 * σ / ((4 * Real.pi) ^ 3 * r ^ (2 * α)) := by rfl

/-- Pointwise evaluation of `echoPower`. -/
@[simp]
theorem echoPower_apply (P ς_t ς_r : ℝ) (N : ℕ) (lamW σ r α : ℝ) :
    echoPower P ς_t ς_r N lamW σ r α =
      P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 * σ / ((4 * Real.pi) ^ 3 * r ^ (2 * α)) := by rfl

/-- Auxiliary radar threshold coefficient `η_s`. -/
def etaSensing (P ς_t ς_r : ℝ) (N : ℕ) (lamW δ : ℝ) : ℝ :=
  δ * (4 * Real.pi) ^ 3 / (P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2)

/-- Definitional equation for `etaSensing`. -/
theorem etaSensing_def :
    etaSensing = fun (P ς_t ς_r : ℝ) (N : ℕ) (lamW δ : ℝ) ↦
      δ * (4 * Real.pi) ^ 3 / (P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2) := by rfl

/-- Pointwise evaluation of `etaSensing`. -/
@[simp]
theorem etaSensing_apply (P ς_t ς_r : ℝ) (N : ℕ) (lamW δ : ℝ) :
    etaSensing P ς_t ς_r N lamW δ =
      δ * (4 * Real.pi) ^ 3 / (P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2) := by rfl

/-- Positivity of `etaSensing` under positive transmit, gain, wavelength, and threshold values. -/
theorem etaSensing_pos {P ς_t ς_r : ℝ} {N : ℕ} {lamW δ : ℝ}
    (hP : 0 < P) (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N)
    (hlamW : 0 < lamW) (hδ : 0 < δ) :
    0 < etaSensing P ς_t ς_r N lamW δ := by
  rw [etaSensing_apply]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact div_pos (mul_pos hδ (by positivity))
    (mul_pos (mul_pos (mul_pos (mul_pos hP hςt) hςr) (sq_pos_of_pos hN0)) (sq_pos_of_pos hlamW))

/-- Normalized range-dependent threshold parameter `ρ(r)`. -/
def rhoSensing (ς_t ς_r : ℝ) (N : ℕ) (lamW σ_bar δ α r : ℝ) : ℝ :=
  δ * (4 * Real.pi) ^ 3 * r ^ (2 * α) / (ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 * σ_bar)

/-- Definitional equation for `rhoSensing`. -/
theorem rhoSensing_def :
    rhoSensing = fun (ς_t ς_r : ℝ) (N : ℕ) (lamW σ_bar δ α r : ℝ) ↦
      δ * (4 * Real.pi) ^ 3 * r ^ (2 * α) / (ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 * σ_bar) := by rfl

/-- Pointwise evaluation of `rhoSensing`. -/
@[simp]
theorem rhoSensing_apply (ς_t ς_r : ℝ) (N : ℕ) (lamW σ_bar δ α r : ℝ) :
    rhoSensing ς_t ς_r N lamW σ_bar δ α r =
      δ * (4 * Real.pi) ^ 3 * r ^ (2 * α) / (ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 * σ_bar) := by rfl

/-- Nonnegativity of `rhoSensing` under positive gain/RCS parameters and nonnegative `δ, r`. -/
theorem rhoSensing_nonneg {ς_t ς_r : ℝ} {N : ℕ} {lamW σ_bar δ : ℝ} (α : ℝ) {r : ℝ}
    (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    0 ≤ rhoSensing ς_t ς_r N lamW σ_bar δ α r := by
  rw [rhoSensing_apply]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact div_nonneg
    (mul_nonneg (mul_nonneg hδ (by positivity)) (Real.rpow_nonneg hr _))
    (mul_pos (mul_pos (mul_pos (mul_pos hςt hςr) (sq_pos_of_pos hN0))
      (sq_pos_of_pos hlamW)) hσb).le

/-- Algebraic identity relating `etaSensing`, `P`, and `rhoSensing`. -/
theorem etaSensing_mul_rpow_div_mul_P {P ς_t ς_r : ℝ} {N : ℕ} {lamW σ_bar δ α r : ℝ}
    (hP : P ≠ 0) :
    (etaSensing P ς_t ς_r N lamW δ * r ^ (2 * α) / σ_bar) * P =
      rhoSensing ς_t ς_r N lamW σ_bar δ α r := by
  rw [etaSensing_apply, rhoSensing_apply]
  calc
    δ * (4 * Real.pi) ^ 3 / (P * ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2) * r ^ (2 * α) / σ_bar * P
        = (P * (δ * (4 * Real.pi) ^ 3 * r ^ (2 * α))) /
            (P * (ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 * σ_bar)) := by ring
    _ = δ * (4 * Real.pi) ^ 3 * r ^ (2 * α) / (ς_t * ς_r * (N : ℝ) ^ 2 * lamW ^ 2 * σ_bar) :=
        mul_div_mul_left _ _ hP

/-- Conditional single-AP target detection probability `ℙ_sg(r)` given beam alignment. -/
def singleApDetectionProb (P ς_t ς_r : ℝ) (N : ℕ) (lamW σ_bar δ N_s Θ lamS α r : ℝ) : ℝ :=
  Real.exp (-(rhoSensing ς_t ς_r N lamW σ_bar δ α r * N_s / P) -
    2 * Θ * lamS *
      (rhoSensing ς_t ς_r N lamW σ_bar δ α r /
          (2 * (1 + rhoSensing ς_t ς_r N lamW σ_bar δ α r)) +
        (rhoSensing ς_t ς_r N lamW σ_bar δ α r / (α - 2)) *
          (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))
            (-(rhoSensing ς_t ς_r N lamW σ_bar δ α r : ℂ))).re))

/-- Definitional equation for `singleApDetectionProb`. -/
theorem singleApDetectionProb_def :
    singleApDetectionProb = fun (P ς_t ς_r : ℝ) (N : ℕ) (lamW σ_bar δ N_s Θ lamS α r : ℝ) ↦
      Real.exp (-(rhoSensing ς_t ς_r N lamW σ_bar δ α r * N_s / P) -
        2 * Θ * lamS *
          (rhoSensing ς_t ς_r N lamW σ_bar δ α r /
              (2 * (1 + rhoSensing ς_t ς_r N lamW σ_bar δ α r)) +
            (rhoSensing ς_t ς_r N lamW σ_bar δ α r / (α - 2)) *
              (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))
                (-(rhoSensing ς_t ς_r N lamW σ_bar δ α r : ℂ))).re)) := by rfl

/-- Pointwise evaluation of `singleApDetectionProb`. -/
@[simp]
theorem singleApDetectionProb_apply (P ς_t ς_r : ℝ) (N : ℕ)
    (lamW σ_bar δ N_s Θ lamS α r : ℝ) :
    singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r =
      Real.exp (-(rhoSensing ς_t ς_r N lamW σ_bar δ α r * N_s / P) -
        2 * Θ * lamS *
          (rhoSensing ς_t ς_r N lamW σ_bar δ α r /
              (2 * (1 + rhoSensing ς_t ς_r N lamW σ_bar δ α r)) +
            (rhoSensing ς_t ς_r N lamW σ_bar δ α r / (α - 2)) *
              (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))
                (-(rhoSensing ς_t ς_r N lamW σ_bar δ α r : ℂ))).re)) := by rfl

/-- Strict positivity of `singleApDetectionProb`. -/
theorem singleApDetectionProb_pos (P ς_t ς_r : ℝ) (N : ℕ)
    (lamW σ_bar δ N_s Θ lamS α r : ℝ) :
    0 < singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r :=
  Real.exp_pos _

/-- Upper bound `singleApDetectionProb ≤ 1` under standard physical parameter hypotheses. -/
theorem singleApDetectionProb_le_one {P ς_t ς_r : ℝ} {N : ℕ}
    {lamW σ_bar δ N_s Θ lamS α r : ℝ}
    (hP : 0 < P) (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 ≤ δ) (hNs : 0 ≤ N_s) (hΘ : 0 ≤ Θ) (hlamS : 0 ≤ lamS)
    (hα : 2 < α) (hr : 0 ≤ r) :
    singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r ≤ 1 := by
  rw [singleApDetectionProb_apply, Real.exp_le_one_iff]
  have hρ := rhoSensing_nonneg α hςt hςr hN hlamW hσb hδ hr
  have hhg := ordinaryHypergeometricCut_one_sub_two_div_nonneg hα hρ
  have hα2 : 0 < α - 2 := sub_pos.mpr hα
  have h1 : 0 ≤ rhoSensing ς_t ς_r N lamW σ_bar δ α r * N_s / P :=
    div_nonneg (mul_nonneg hρ hNs) hP.le
  have h2 : 0 ≤ 2 * Θ * lamS := mul_nonneg (mul_nonneg two_pos.le hΘ) hlamS
  have h3 : 0 ≤ rhoSensing ς_t ς_r N lamW σ_bar δ α r /
        (2 * (1 + rhoSensing ς_t ς_r N lamW σ_bar δ α r)) +
      (rhoSensing ς_t ς_r N lamW σ_bar δ α r / (α - 2)) *
        (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))
          (-(rhoSensing ς_t ς_r N lamW σ_bar δ α r : ℂ))).re :=
    add_nonneg (div_nonneg hρ (by linarith)) (mul_nonneg (div_nonneg hρ hα2.le) hhg)
  linarith [mul_nonneg h2 h3]

/-- Continuity of `r ↦ singleApDetectionProb ... (max r 0)` on `ℝ`. -/
theorem continuous_singleApDetectionProb_max {P ς_t ς_r : ℝ} {N : ℕ}
    {lamW σ_bar δ N_s Θ lamS α : ℝ}
    (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 ≤ δ) (hα : 2 < α) :
    Continuous (fun r : ℝ ↦
      singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α (max r 0)) := by
  have hrho : Continuous (fun r : ℝ ↦ rhoSensing ς_t ς_r N lamW σ_bar δ α (max r 0)) :=
    (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      (fun _ ↦ Or.inr (by linarith)))).div_const _
  have hhg_cont : Continuous (fun r : ℝ ↦
      (Complex.ordinaryHypergeometricCut 1 (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))
        (-(rhoSensing ς_t ς_r N lamW σ_bar δ α (max r 0) : ℂ))).re) :=
    Complex.continuous_re.comp ((Complex.analyticOnNhd_ordinaryHypergeometricCut 1
      (1 - 2 / (α : ℂ)) (2 - 2 / (α : ℂ))).continuousOn.comp_continuous
        (Complex.continuous_ofReal.comp hrho).neg
        (fun r ↦ neg_real_mem_cutPlane
          (rhoSensing_nonneg α hςt hςr hN hlamW hσb hδ (le_max_right r 0))))
  refine Continuous.rexp (((hrho.mul_const _).div_const _).neg.sub (continuous_const.mul
    (Continuous.add (hrho.div (continuous_const.mul (continuous_const.add hrho))
      fun r ↦ by linarith [rhoSensing_nonneg α hςt hςr hN hlamW hσb hδ (le_max_right r 0)])
      ((hrho.div_const _).mul hhg_cont))))

/-- Integrability of `r ↦ r * singleApDetectionProb ... r` on `(0, R)`. -/
theorem integrableOn_Ioo_radial_singleAp {P ς_t ς_r : ℝ} {N : ℕ}
    {lamW σ_bar δ N_s Θ lamS α R : ℝ}
    (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 ≤ δ) (hα : 2 < α) :
    IntegrableOn
      (fun r : ℝ ↦ r * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r)
      (Set.Ioo 0 R) := by
  have hcont : Continuous (fun r : ℝ ↦
      r * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α (max r 0)) :=
    continuous_id.mul (continuous_singleApDetectionProb_max hςt hςr hN hlamW hσb hδ hα)
  refine ((hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
    (fun r hr ↦ by dsimp only; rw [max_eq_left hr.1.le]) measurableSet_Ioo

/-- Network-wide sensing coverage probability `ℙ_cv^s` for a target within range `R`. -/
def networkSensingCoverageProb (P ς_t ς_r : ℝ) (N : ℕ)
    (lamW σ_bar δ N_s R Θ lamS α : ℝ) : ℝ :=
  1 - Real.exp (-2 * Θ * lamS *
    ∫ r in Set.Ioo (0 : ℝ) R,
      r * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r)

/-- Definitional equation for `networkSensingCoverageProb`. -/
theorem networkSensingCoverageProb_def :
    networkSensingCoverageProb = fun (P ς_t ς_r : ℝ) (N : ℕ)
        (lamW σ_bar δ N_s R Θ lamS α : ℝ) ↦
      1 - Real.exp (-2 * Θ * lamS *
        ∫ r in Set.Ioo (0 : ℝ) R,
          r * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r) := by rfl

/-- Pointwise evaluation of `networkSensingCoverageProb`. -/
@[simp]
theorem networkSensingCoverageProb_apply (P ς_t ς_r : ℝ) (N : ℕ)
    (lamW σ_bar δ N_s R Θ lamS α : ℝ) :
    networkSensingCoverageProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α =
      1 - Real.exp (-2 * Θ * lamS *
        ∫ r in Set.Ioo (0 : ℝ) R,
          r * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α r) := by rfl

/-- Unconditional single-AP detection probability `p(x)` for an AP at `x ∈ ℝ²`. -/
def uncondDetectionProb (P ς_t ς_r : ℝ) (N : ℕ) (lamW σ_bar δ N_s R Θ lamS α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Θ / Real.pi) * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖ *
    (if ‖x‖ ≤ R then 1 else 0)

/-- Definitional equation for `uncondDetectionProb`. -/
theorem uncondDetectionProb_def :
    uncondDetectionProb = fun (P ς_t ς_r : ℝ) (N : ℕ) (lamW σ_bar δ N_s R Θ lamS α : ℝ)
        (x : EuclideanSpace ℝ (Fin 2)) ↦
      (Θ / Real.pi) * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖ *
        (if ‖x‖ ≤ R then 1 else 0) := by rfl

/-- Pointwise evaluation of `uncondDetectionProb`. -/
@[simp]
theorem uncondDetectionProb_apply (P ς_t ς_r : ℝ) (N : ℕ)
    (lamW σ_bar δ N_s R Θ lamS α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α x =
      (Θ / Real.pi) * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖ *
        (if ‖x‖ ≤ R then 1 else 0) := by rfl

/-- Nonnegativity of `uncondDetectionProb` for `0 ≤ Θ`. -/
theorem uncondDetectionProb_nonneg {P ς_t ς_r : ℝ} {N : ℕ}
    {lamW σ_bar δ N_s R Θ lamS α : ℝ} (hΘ : 0 ≤ Θ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α x := by
  rw [uncondDetectionProb_apply]
  refine mul_nonneg (mul_nonneg (div_nonneg hΘ Real.pi_pos.le)
    (singleApDetectionProb_pos P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖).le) ?_
  split_ifs <;> norm_num

/-- Upper bound `uncondDetectionProb ≤ 1` for `0 ≤ Θ ≤ π` under sensing parameter positivity. -/
theorem uncondDetectionProb_le_one {P ς_t ς_r : ℝ} {N : ℕ}
    {lamW σ_bar δ N_s R Θ lamS α : ℝ}
    (hP : 0 < P) (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 ≤ δ) (hNs : 0 ≤ N_s) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi)
    (hlamS : 0 ≤ lamS) (hα : 2 < α) (x : EuclideanSpace ℝ (Fin 2)) :
    uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α x ≤ 1 := by
  rw [uncondDetectionProb_apply]
  have hsg := singleApDetectionProb_le_one hP hςt hςr hN hlamW hσb hδ hNs hΘ0 hlamS hα
    (norm_nonneg x)
  have h1 : (Θ / Real.pi) *
      singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖ ≤ 1 := calc
    (Θ / Real.pi) * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖
        ≤ 1 * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖ :=
          mul_le_mul_of_nonneg_right ((div_le_one Real.pi_pos).mpr hΘpi)
            (singleApDetectionProb_pos ..).le
    _ = singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖ := one_mul _
    _ ≤ 1 := hsg
  have hind : (if ‖x‖ ≤ R then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hind0 : 0 ≤ (if ‖x‖ ≤ R then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  calc
    (Θ / Real.pi) * singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖ *
        (if ‖x‖ ≤ R then 1 else 0)
        ≤ 1 * (if ‖x‖ ≤ R then 1 else 0) := mul_le_mul_of_nonneg_right h1 hind0
    _ = if ‖x‖ ≤ R then 1 else 0 := one_mul _
    _ ≤ 1 := hind

/-- Measurability of `uncondDetectionProb`. -/
theorem measurable_uncondDetectionProb {P ς_t ς_r : ℝ} {N : ℕ}
    {lamW σ_bar δ N_s R Θ lamS α : ℝ}
    (hςt : 0 < ς_t) (hςr : 0 < ς_r) (hN : 1 ≤ N) (hlamW : 0 < lamW)
    (hσb : 0 < σ_bar) (hδ : 0 ≤ δ) (hα : 2 < α) :
    Measurable (uncondDetectionProb P ς_t ς_r N lamW σ_bar δ N_s R Θ lamS α) := by
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
          singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α ‖x‖) =
        fun x ↦ singleApDetectionProb P ς_t ς_r N lamW σ_bar δ N_s Θ lamS α (max ‖x‖ 0) by
      ext x; rw [max_eq_left (norm_nonneg x)]]
    exact (continuous_singleApDetectionProb_max hςt hςr hN hlamW hσb hδ hα).measurable.comp
      continuous_norm.measurable
  have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      if ‖x‖ ≤ R then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const measurable_const
  exact (measurable_const.mul h1).mul h2

end

end

end Papers.arxiv_2604_06657
