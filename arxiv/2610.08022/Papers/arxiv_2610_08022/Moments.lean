module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther D. Gutiérrez, Alexander López, R. K.
   Singh, Sébastien Fumeron, Malte Henkel, Trifce Sandev, "Heterogeneous diffusion with
   recruitment and mortality", arXiv:2610.08022 (v1), https://arxiv.org/abs/2610.08022v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08022.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second Moments, Kummer Representation, and MSD Saturation

Exact evaluation and long-time asymptotics of the mean squared displacement (MSD) for the
one-dimensional heterogeneous diffusion process (HDP) with diffusivity `D(x) = D_α |x|^α`
(`α < 2`), recruitment rate `λ`, and mortality rate `μ`.

## Main declarations

* `integral_sq_mul_freePropagator_zero`: free HDP MSD at `x₀ = 0` equals `freeMsdAtZero Dα α t`.
* `integral_sq_mul_rmPropagator_zero`, `integral_sq_mul_normPropagator_zero`: recruitment-mortality
  second moment at `x₀ = 0` evaluated via Fubini's theorem and the lower incomplete gamma function.
* `integral_sq_mul_freePropagator`, `integral_sq_mul_rmPropagator`,
  `integral_sq_mul_normPropagator`: general-`x₀` free and normalized HDP mean squared
  displacement expressed via Kummer's confluent hypergeometric function `₁F₁(-p; 1/2; ·)`.
* `tendsto_rmMsdAtZero`, `tendsto_rmMsd`: long-time saturation of the MSD to
  `stationaryMsd Dα α mu`, independent of the recruitment rate `λ`.

## Source correspondence

* Section 3 and Eq. `\label{msdx0}`:
  `integral_sq_mul_rmPropagator_zero`, `integral_sq_mul_normPropagator_zero`,
  `tendsto_rmMsdAtZero`.
* Appendix A and Subsection `\label{sec_long}`:
  `integral_sq_mul_freePropagator_zero`, `integral_sq_mul_freePropagator`,
  `integral_sq_mul_rmPropagator`, `integral_sq_mul_normPropagator`, `tendsto_rmMsd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08022

open MeasureTheory Set Filter Topology
open scoped Nat Real

/-! ### 1. Coordinate transformation `y = effCoord α x` and Gaussian moments -/

private lemma integral_rpow_mul_exp_neg_mul_sq_Ioi {γ a : ℝ} (hγ : -1 < γ) (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), y ^ γ * Real.exp (-a * y ^ 2)) =
      2⁻¹ * a ^ (-(γ + 1) / 2) * Real.Gamma ((γ + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := γ) (b := a)
    two_pos hγ ha
  simpa only [Real.rpow_two, one_div, neg_mul] using
    h.trans (by ring)

private lemma ae_univ_eq_Iio_union_Ioi :
    (univ : Set ℝ) =ᵐ[volume] (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) := by
  have hsub : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) ⊆ (univ : Set ℝ) := subset_univ _
  rw [ae_eq_set]
  refine ⟨?_, measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty⟩
  have hdiff : (univ : Set ℝ) \ (Iio 0 ∪ Ioi 0) = {0} := by
    ext y
    simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, true_and,
      not_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  rw [hdiff, measure_singleton]

private lemma integrable_rpow_mul_exp_neg_mul_sq_real {γ a : ℝ} (hγ : -1 < γ) (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ |y| ^ γ * Real.exp (-a * y ^ 2)) := by
  have hIoi : IntegrableOn (fun y : ℝ ↦ |y| ^ γ * Real.exp (-a * y ^ 2)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq ha hγ).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp hy)]
  have hIio : IntegrableOn (fun y : ℝ ↦ |y| ^ γ * Real.exp (-a * y ^ 2)) (Iio 0) := by
    have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun y : ℝ ↦ |y| ^ γ * Real.exp (-a * y ^ 2)) (s := Ioi 0)
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Ioi 0 = Iio 0 := by ext y; simp
    rw [hpre] at hmap
    have hcomp : ((fun y : ℝ ↦ |y| ^ γ * Real.exp (-a * y ^ 2)) ∘ Neg.neg) =
        fun y : ℝ ↦ |y| ^ γ * Real.exp (-a * y ^ 2) := by
      ext y; simp
    rw [hcomp] at hmap
    exact hmap.mpr hIoi
  rw [← integrableOn_univ]
  exact (hIio.union hIoi).congr_set_ae ae_univ_eq_Iio_union_Ioi

private lemma integral_rpow_mul_exp_neg_mul_sq_real {γ a : ℝ} (hγ : -1 < γ) (ha : 0 < a) :
    (∫ y : ℝ, |y| ^ γ * Real.exp (-a * y ^ 2)) =
      a ^ (-(γ + 1) / 2) * Real.Gamma ((γ + 1) / 2) := by
  have hint := integrable_rpow_mul_exp_neg_mul_sq_real hγ ha
  have hIoi : (∫ y in Ioi (0 : ℝ), |y| ^ γ * Real.exp (-a * y ^ 2)) =
      2⁻¹ * a ^ (-(γ + 1) / 2) * Real.Gamma ((γ + 1) / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ by rw [abs_of_pos (mem_Ioi.mp hy)]),
      integral_rpow_mul_exp_neg_mul_sq_Ioi hγ ha]
  have hIio : (∫ y in Iio (0 : ℝ), |y| ^ γ * Real.exp (-a * y ^ 2)) =
      2⁻¹ * a ^ (-(γ + 1) / 2) * Real.Gamma ((γ + 1) / 2) := by
    have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y : ℝ ↦ |y| ^ γ * Real.exp (-a * y ^ 2)) (Ioi 0)
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Ioi 0 = Iio 0 := by ext y; simp
    rw [hpre] at hmap
    have hcongr : (∫ x in Iio (0 : ℝ), |-x| ^ γ * Real.exp (-a * (-x) ^ 2)) =
        ∫ y in Iio (0 : ℝ), |y| ^ γ * Real.exp (-a * y ^ 2) :=
      setIntegral_congr_fun measurableSet_Iio fun y _ ↦ by simp
    rw [← hcongr, hmap, hIoi]
  rw [← setIntegral_univ, setIntegral_congr_set ae_univ_eq_Iio_union_Ioi,
    setIntegral_union ((Set.Iio_disjoint_Ici le_rfl).mono_right Ioi_subset_Ici_self)
      measurableSet_Ioi hint.integrableOn hint.integrableOn,
    hIio, hIoi]
  ring

private lemma integral_effCoord_jacobian_Ioi {α : ℝ} (hα : α < 2) (phi : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), |x| ^ (1 / anomExponent α - 1) * phi (effCoord α x)) =
      ∫ y in Ioi (0 : ℝ), phi y := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  have hcomp :=
    integral_comp_rpow_Ioi_of_pos (g := fun x : ℝ ↦ |x| ^ (1 / p - 1) * phi (effCoord α x)) hp
  rw [← hcomp]
  have hcongr :
      (∫ u in Ioi (0 : ℝ),
          (p * u ^ (p - 1)) • (|u ^ p| ^ (1 / p - 1) * phi (effCoord α (u ^ p)))) =
        p * ∫ u in Ioi (0 : ℝ), phi (p * u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu0 p
    have habs : |u ^ p| = u ^ p := abs_of_pos hup
    have hjac : u ^ (p - 1) * (u ^ p) ^ (1 / p - 1) = 1 := by
      rw [← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
      have hexp : p - 1 + p * (1 / p - 1) = 0 := by field_simp [hp.ne']; ring
      rw [hexp, Real.rpow_zero]
    have hy : effCoord α (u ^ p) = p * u := by
      rw [effCoord_def, realSgn_of_pos hup, habs, ← Real.rpow_mul hu0.le,
        mul_one_div_cancel hp.ne', Real.rpow_one]
      ring
    simp only [smul_eq_mul]
    rw [habs, hy]
    linear_combination p * phi (p * u) * hjac
  rw [hcongr]
  simpa [smul_eq_mul, mul_zero] using integral_comp_mul_left_Ioi' phi 0 hp

private lemma effCoordInv_sq {α y : ℝ} (hα : α < 2) :
    (effCoordInv α y) ^ 2 = |y| ^ (2 * anomExponent α) / anomExponent α ^ (2 * anomExponent α) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [effCoordInv_def, realSgn_of_neg hy, abs_of_neg hy,
      Real.div_rpow (neg_nonneg.mpr hy.le) hp.le]
    have hpow : ((-y) ^ p) ^ 2 = (-y) ^ (2 * p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (neg_nonneg.mpr hy.le), mul_comm p 2]
    have hden : (p ^ p) ^ 2 = p ^ (2 * p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hp.le, mul_comm p 2]
    calc (-1 * ((-y) ^ p / p ^ p)) ^ 2 = ((-y) ^ p) ^ 2 / (p ^ p) ^ 2 := by ring
      _ = (-y) ^ (2 * p) / p ^ (2 * p) := by rw [hpow, hden]
  · simp [Real.zero_rpow (by positivity : 2 * p ≠ 0)]
  · rw [effCoordInv_def, realSgn_of_pos hy, abs_of_pos hy,
      Real.div_rpow hy.le hp.le]
    have hpow : (y ^ p) ^ 2 = y ^ (2 * p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hy.le, mul_comm p 2]
    have hden : (p ^ p) ^ 2 = p ^ (2 * p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hp.le, mul_comm p 2]
    calc (1 * (y ^ p / p ^ p)) ^ 2 = (y ^ p) ^ 2 / (p ^ p) ^ 2 := by ring
      _ = y ^ (2 * p) / p ^ (2 * p) := by rw [hpow, hden]

private lemma integrable_shifted_gaussian_moment {p a y₀ : ℝ} (hp : 0 < p) (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) := by
  have hdom : Integrable (fun y : ℝ ↦
      Real.exp (a * y₀ ^ 2) * (|y| ^ (2 * p) * Real.exp (-(a / 2) * y ^ 2))) :=
    (integrable_rpow_mul_exp_neg_mul_sq_real (by linarith) (half_pos ha)).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity : 0 ≤ 2 * p))).mul
      (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards with y
    have hnn : 0 ≤ |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hquad : -a * (y - y₀) ^ 2 ≤ a * y₀ ^ 2 + -(a / 2) * y ^ 2 := by
      have hsq : 0 ≤ (a / 2) * (y - 2 * y₀) ^ 2 := by positivity
      linarith
    calc |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)
        ≤ |y| ^ (2 * p) * Real.exp (a * y₀ ^ 2 + -(a / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
      _ = Real.exp (a * y₀ ^ 2) * (|y| ^ (2 * p) * Real.exp (-(a / 2) * y ^ 2)) := by
          rw [Real.exp_add]; ring

private lemma integrable_and_integral_sq_mul_freePropagator {Dα α x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ x ^ 2 * freePropagator Dα α x₀ x t) ∧
      (∫ x : ℝ, x ^ 2 * freePropagator Dα α x₀ x t) =
        1 / (anomExponent α ^ (2 * anomExponent α) * Real.sqrt (4 * Real.pi * Dα * t)) *
          ∫ y : ℝ, |y| ^ (2 * anomExponent α) *
            Real.exp (-(1 / (4 * Dα * t)) * (y - effCoord α x₀) ^ 2) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  set y₀ := effCoord α x₀
  set a := 1 / (4 * Dα * t)
  set c := 1 / (p ^ (2 * p) * Real.sqrt (4 * Real.pi * Dα * t))
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let ψ : ℝ → ℝ := fun y ↦ c * (|y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2))
  have hψ_int : Integrable ψ := (integrable_shifted_gaussian_moment hp ha).const_mul c
  have hpos_int : ∀ s : ℝ, 0 < ∫ y in Ioi (0 : ℝ),
      c * (|y| ^ (2 * p) * Real.exp (-a * (y - s) ^ 2)) := by
    intro s
    have hint_s : IntegrableOn (fun y : ℝ ↦ c * (|y| ^ (2 * p) * Real.exp (-a * (y - s) ^ 2)))
        (Ioi 0) :=
      ((integrable_shifted_gaussian_moment hp ha).const_mul c).integrableOn
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ by positivity) hint_s]
    have hsub : Ioi (0 : ℝ) ⊆
        Function.support (fun y : ℝ ↦ c * (|y| ^ (2 * p) * Real.exp (-a * (y - s) ^ 2))) ∩
          Ioi 0 := by
      intro y hy
      refine ⟨?_, hy⟩
      simp only [Function.mem_support, ne_eq]
      have hy0 : 0 < y := mem_Ioi.mp hy
      positivity
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hIoi_eq :
      (∫ x in Ioi (0 : ℝ), x ^ 2 * freePropagator Dα α x₀ x t) = ∫ y in Ioi (0 : ℝ), ψ y := by
    have hcongr : EqOn (fun x : ℝ ↦ x ^ 2 * freePropagator Dα α x₀ x t)
        (fun x : ℝ ↦ |x| ^ (1 / p - 1) * ψ (effCoord α x)) (Ioi 0) := by
      intro x _
      dsimp only
      have hx_eq : x = effCoordInv α (effCoord α x) := (effCoordInv_effCoord hα x).symm
      rw [freePropagator_def]
      have hsq : x ^ 2 = |effCoord α x| ^ (2 * p) / p ^ (2 * p) := by
        conv_lhs => rw [hx_eq]
        exact effCoordInv_sq hα
      dsimp only [ψ, y₀, a, c]
      rw [← mul_assoc, hsq]
      have hp_ne : p ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
      have hsqrt_ne : Real.sqrt (4 * Real.pi * Dα * t) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by positivity)
      dsimp only [p]
      field_simp [hp_ne, hsqrt_ne]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_effCoord_jacobian_Ioi hα ψ]
  have hIio_eq :
      (∫ x in Iio (0 : ℝ), x ^ 2 * freePropagator Dα α x₀ x t) =
        ∫ y in Ioi (0 : ℝ), ψ (-y) := by
    have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ x ^ 2 * freePropagator Dα α x₀ x t) (Iio 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
    rw [hpre] at hmap
    have hcongr : EqOn (fun x : ℝ ↦ (-x) ^ 2 * freePropagator Dα α x₀ (-x) t)
        (fun x : ℝ ↦ |x| ^ (1 / p - 1) * ψ (-effCoord α x)) (Ioi 0) := by
      intro x _
      dsimp only
      have hx_eq : x = effCoordInv α (effCoord α x) := (effCoordInv_effCoord hα x).symm
      rw [freePropagator_def, effCoord_neg, abs_neg, neg_sq]
      have hsq : x ^ 2 = |effCoord α x| ^ (2 * p) / p ^ (2 * p) := by
        conv_lhs => rw [hx_eq]
        exact effCoordInv_sq hα
      dsimp only [ψ, y₀, a, c]
      rw [← mul_assoc, hsq, abs_neg]
      have hp_ne : p ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
      have hsqrt_ne : Real.sqrt (4 * Real.pi * Dα * t) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by positivity)
      dsimp only [p]
      field_simp [hp_ne, hsqrt_ne]
    rw [← hmap, setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_effCoord_jacobian_Ioi hα (fun y ↦ ψ (-y))]
  have hIoi_pos : 0 < ∫ x in Ioi (0 : ℝ), x ^ 2 * freePropagator Dα α x₀ x t := by
    rw [hIoi_eq]; exact hpos_int y₀
  have hIio_pos : 0 < ∫ x in Iio (0 : ℝ), x ^ 2 * freePropagator Dα α x₀ x t := by
    rw [hIio_eq]
    have hrew : (fun y : ℝ ↦ ψ (-y)) =
        fun y : ℝ ↦ c * (|y| ^ (2 * p) * Real.exp (-a * (y - -y₀) ^ 2)) := by
      ext y
      dsimp only [ψ]
      rw [abs_neg]
      congr 2
      ring
    rw [hrew]
    exact hpos_int (-y₀)
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ x ^ 2 * freePropagator Dα α x₀ x t) (Ioi 0) :=
    by_contra fun h ↦ by rw [integral_undef h] at hIoi_pos; linarith
  have hint_Iio : IntegrableOn (fun x : ℝ ↦ x ^ 2 * freePropagator Dα α x₀ x t) (Iio 0) :=
    by_contra fun h ↦ by rw [integral_undef h] at hIio_pos; linarith
  have hint_all : Integrable (fun x : ℝ ↦ x ^ 2 * freePropagator Dα α x₀ x t) := by
    rw [← integrableOn_univ]
    exact (hint_Iio.union hint_Ioi).congr_set_ae ae_univ_eq_Iio_union_Ioi
  have hψ_Iio : (∫ y in Ioi (0 : ℝ), ψ (-y)) = ∫ y in Iio (0 : ℝ), ψ y := by
    have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding ψ (Iio 0)
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Iio 0 = Ioi 0 := by ext y; simp
    rw [hpre] at hmap
    exact hmap
  refine ⟨hint_all, ?_⟩
  rw [← setIntegral_univ, setIntegral_congr_set ae_univ_eq_Iio_union_Ioi,
    setIntegral_union ((Set.Iio_disjoint_Ici le_rfl).mono_right Ioi_subset_Ici_self)
      measurableSet_Ioi hint_Iio hint_Ioi,
    hIio_eq, hIoi_eq, hψ_Iio,
    ← setIntegral_union ((Set.Iio_disjoint_Ici le_rfl).mono_right Ioi_subset_Ici_self)
      measurableSet_Ioi hψ_int.integrableOn hψ_int.integrableOn,
    ← setIntegral_congr_set ae_univ_eq_Iio_union_Ioi, setIntegral_univ]
  dsimp only [ψ]
  rw [integral_const_mul]

private lemma gamma_duplication_ratio {p : ℝ} (hp : 0 < p) :
    4 ^ p * Real.Gamma (p + 1 / 2) / Real.sqrt Real.pi =
      Real.Gamma (1 + 2 * p) / Real.Gamma (1 + p) := by
  have hdup := Real.Gamma_mul_Gamma_add_half p
  have hGp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h1p : Real.Gamma (1 + p) = p * Real.Gamma p := by
    rw [add_comm, Real.Gamma_add_one hp.ne']
  have h12p : Real.Gamma (1 + 2 * p) = 2 * p * Real.Gamma (2 * p) := by
    rw [add_comm, Real.Gamma_add_one (by positivity)]
  have h4p : (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two, mul_comm 2 p]
  have h2p : (2 : ℝ) ^ (1 - 2 * p) = 2 * ((2 : ℝ) ^ (2 * p))⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_neg zero_le_two]
  have h2p_ne : (2 : ℝ) ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hhalf : Real.Gamma (p + 1 / 2) =
      Real.Gamma (2 * p) * (2 * ((2 : ℝ) ^ (2 * p))⁻¹) * Real.sqrt Real.pi / Real.Gamma p := by
    rw [← h2p, ← hdup]
    field_simp [hGp]
  rw [h4p, hhalf, h12p, h1p]
  field_simp [hp.ne', hGp, hpi, h2p_ne]

private lemma freeMsdAtZero_eq_gamma_half {Dα α t : ℝ} (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    1 / (anomExponent α ^ (2 * anomExponent α) * Real.sqrt (4 * Real.pi * Dα * t)) *
        ((1 / (4 * Dα * t)) ^ (-(2 * anomExponent α + 1) / 2) *
          Real.Gamma ((2 * anomExponent α + 1) / 2)) =
      freeMsdAtZero Dα α t := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  have h4Dt : 0 < 4 * Dα * t := by positivity
  have hexp1 : -(2 * p + 1) / 2 = -(p + 1 / 2) := by ring
  have hexp2 : (2 * p + 1) / 2 = p + 1 / 2 := by ring
  have hpow : (1 / (4 * Dα * t)) ^ (-(p + 1 / 2)) =
      4 ^ p * (Dα ^ p * t ^ p) * Real.sqrt (4 * Dα * t) := by
    rw [one_div, Real.inv_rpow h4Dt.le, Real.rpow_neg h4Dt.le, inv_inv,
      Real.rpow_add h4Dt, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Dα) ht.le,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4) hD.le, ← Real.sqrt_eq_rpow]
    ring
  rw [hexp1, hexp2, hpow,
    show 4 * Real.pi * Dα * t = Real.pi * (4 * Dα * t) by ring,
    Real.sqrt_mul Real.pi_pos.le, freeMsdAtZero_def]
  have hsqrt_ne : Real.sqrt (4 * Dα * t) ≠ 0 := Real.sqrt_ne_zero'.mpr h4Dt
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hpp_ne : p ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hG1p_ne : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hdup := gamma_duplication_ratio hp
  calc 1 / (p ^ (2 * p) * (Real.sqrt Real.pi * Real.sqrt (4 * Dα * t))) *
        ((4 ^ p * (Dα ^ p * t ^ p) * Real.sqrt (4 * Dα * t)) * Real.Gamma (p + 1 / 2))
      = (4 ^ p * Real.Gamma (p + 1 / 2) / Real.sqrt Real.pi) *
          (Dα ^ p * t ^ p / p ^ (2 * p)) := by
        field_simp [hsqrt_ne, hpi_ne, hpp_ne]
    _ = (Real.Gamma (1 + 2 * p) / Real.Gamma (1 + p)) * (Dα ^ p * t ^ p / p ^ (2 * p)) := by
        rw [hdup]
    _ = Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p)) * t ^ p := by
        field_simp [hpp_ne, hG1p_ne]

/-! ### 2. Free HDP MSD at `x₀ = 0` -/

/-- The mean squared displacement `∫ x² P₀(x, t) dx` of the free Stratonovich HDP started at
`x₀ = 0` equals `freeMsdAtZero Dα α t` for `D_α > 0`, `α < 2`, and `t > 0`. -/
theorem integral_sq_mul_freePropagator_zero {Dα α t : ℝ} (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * freePropagator Dα α 0 x t) = freeMsdAtZero Dα α t := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  rw [(integrable_and_integral_sq_mul_freePropagator hD hα ht).2, effCoord_zero]
  simp only [sub_zero]
  rw [integral_rpow_mul_exp_neg_mul_sq_real (by linarith) (by positivity)]
  exact freeMsdAtZero_eq_gamma_half hD hα ht

/-! ### 3. General-`x₀` free HDP MSD via Kummer's confluent hypergeometric function -/

private lemma kummer_half_pochhammer_coeff {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Real.Gamma (p + 1 / 2 + k) * ((4 : ℝ) ^ k / ((2 * k)! : ℝ)) =
      Real.Gamma (p + 1 / 2) *
        ((ascPochhammer ℝ k).eval (p + 1 / 2) /
          ((ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos1 : p + 1 / 2 + (k : ℝ) ≠ 0 := by positivity
    have hpos2 : (1 / 2 : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hpoch1 : (ascPochhammer ℝ (k + 1)).eval (p + 1 / 2) =
        (ascPochhammer ℝ k).eval (p + 1 / 2) * (p + 1 / 2 + k) := by
      simp [ascPochhammer_succ_eval]
    have hpoch2 : (ascPochhammer ℝ (k + 1)).eval (1 / 2) =
        (ascPochhammer ℝ k).eval (1 / 2) * (1 / 2 + k) := by
      simp [ascPochhammer_succ_eval]
    have hpoch2_ne : (ascPochhammer ℝ k).eval (1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      have : (0 : ℝ) < 1 / 2 + (j : ℝ) := by positivity
      linarith
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h2k_ne : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero
    have hfac1 : ((k + 1)! : ℝ) = (k + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hfac2 : ((2 * (k + 1))! : ℝ) = 2 * (k + 1) * (2 * k + 1) * ((2 * k)! : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, Nat.cast_succ]
      push_cast
      ring
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos1, pow_succ, hfac2, hpoch1, hpoch2,
      hfac1]
    calc ((p + 1 / 2 + k) * Real.Gamma (p + 1 / 2 + k)) *
          ((4 : ℝ) ^ k * 4 / (2 * (k + 1) * (2 * k + 1) * ((2 * k)! : ℝ)))
        = (Real.Gamma (p + 1 / 2 + k) * ((4 : ℝ) ^ k / ((2 * k)! : ℝ))) *
            (4 * (p + 1 / 2 + k) / (2 * (k + 1) * (2 * k + 1))) := by
          field_simp [h2k_ne, hk1, h2k1]
      _ = (Real.Gamma (p + 1 / 2) *
            ((ascPochhammer ℝ k).eval (p + 1 / 2) /
              ((ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ)))) *
            (4 * (p + 1 / 2 + k) / (2 * (k + 1) * (2 * k + 1))) := by rw [ih]
      _ = _ := by
          field_simp [hpoch2_ne, hk_ne, hpos2, hk1, h2k1]
          ring

private lemma kummerM_half_re_eq_tsum (a z : ℝ) :
    (Complex.kummerM (a : ℂ) ((1 / 2 : ℝ) : ℂ) (z : ℂ)).re =
      ∑' k : ℕ,
        (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ)) * z ^ k := by
  have hb : ∀ n : ℕ, ((1 / 2 : ℝ) : ℂ) + (n : ℂ) ≠ 0 := by
    intro n h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := Complex.hasSum_kummerM (a : ℂ) hb (z : ℂ)
  have hre_hs : HasSum (fun k : ℕ ↦
      ((ascPochhammer ℂ k).eval (a : ℂ) /
        ((ascPochhammer ℂ k).eval ((1 / 2 : ℝ) : ℂ) * (k ! : ℂ)) * (z : ℂ) ^ k).re)
      (Complex.kummerM (a : ℂ) ((1 / 2 : ℝ) : ℂ) (z : ℂ)).re :=
    Complex.reCLM.hasSum hs
  have hpoch_cast (r : ℝ) (k : ℕ) :
      (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (r : ℂ) := by
    induction k with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  rw [← hre_hs.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hterm_cast :
      (((ascPochhammer ℝ k).eval a /
          ((ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ)) * z ^ k : ℝ) : ℂ) =
        (ascPochhammer ℂ k).eval (a : ℂ) /
          ((ascPochhammer ℂ k).eval ((1 / 2 : ℝ) : ℂ) * (k ! : ℂ)) * (z : ℂ) ^ k := by
    push_cast [hpoch_cast]
    rfl
  rw [← hterm_cast, Complex.ofReal_re]

private lemma integral_even_exp_moment {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (n : ℕ) :
    (∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * ((b * y) ^ n / (n ! : ℝ))) =
      if Even n then
        (b ^ n / (n ! : ℝ)) * a ^ (-(2 * p + (n : ℝ) + 1) / 2) *
          Real.Gamma ((2 * p + (n : ℝ) + 1) / 2)
      else 0 := by
  have hint0 := integrable_rpow_mul_exp_neg_mul_sq_real (γ := 2 * p + (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) ha
  have hIoi :
      (∫ y in Ioi (0 : ℝ), |y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2)) =
        2⁻¹ * a ^ (-(2 * p + (n : ℝ) + 1) / 2) * Real.Gamma ((2 * p + (n : ℝ) + 1) / 2) := by
    have hcongr : EqOn (fun y : ℝ ↦ |y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2))
        (fun y : ℝ ↦ y ^ (2 * p + (n : ℝ)) * Real.exp (-a * y ^ 2)) (Ioi 0) := by
      intro y hy
      have hy0 : 0 < y := mem_Ioi.mp hy
      dsimp only
      rw [abs_of_pos hy0, Real.rpow_add hy0, Real.rpow_natCast]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_rpow_mul_exp_neg_mul_sq_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) n]) ha]
  have hIio :
      (∫ y in Iio (0 : ℝ), |y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2)) =
        (-1 : ℝ) ^ n *
          (2⁻¹ * a ^ (-(2 * p + (n : ℝ) + 1) / 2) * Real.Gamma ((2 * p + (n : ℝ) + 1) / 2)) := by
    have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y : ℝ ↦ |y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2)) (Ioi 0)
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Ioi 0 = Iio 0 := by ext y; simp
    rw [hpre] at hmap
    have hcongr2 : EqOn (fun y : ℝ ↦ |-y| ^ (2 * p) * (-y) ^ n * Real.exp (-a * (-y) ^ 2))
        (fun y : ℝ ↦ (-1 : ℝ) ^ n * (|y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2))) (Iio 0) := by
      intro y _
      dsimp only
      rw [abs_neg, neg_sq, neg_eq_neg_one_mul y, mul_pow]
      ring
    calc (∫ y in Iio (0 : ℝ), |y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2))
        = (-1 : ℝ) ^ n *
            ∫ y in Iio (0 : ℝ), |-y| ^ (2 * p) * (-y) ^ n * Real.exp (-a * (-y) ^ 2) := by
          rw [setIntegral_congr_fun measurableSet_Iio hcongr2, integral_const_mul, ← mul_assoc,
            ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      _ = (-1 : ℝ) ^ n * ∫ y in Ioi (0 : ℝ), |y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2) := by
          rw [hmap]
      _ = (-1 : ℝ) ^ n *
            (2⁻¹ * a ^ (-(2 * p + (n : ℝ) + 1) / 2) * Real.Gamma ((2 * p + (n : ℝ) + 1) / 2)) := by
          rw [hIoi]
  have hnorm : Integrable (fun y : ℝ ↦ |y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2)) := by
    refine hint0.mono' ?_ ?_
    · exact (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity : 0 ≤ 2 * p))).mul
        (continuous_pow n)).mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [Real.zero_rpow (by positivity : 2 * p ≠ 0),
          Real.zero_rpow (by positivity : 2 * p + (n : ℝ) ≠ 0)]
      · have heq : ‖|y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2)‖ =
            |y| ^ (2 * p + (n : ℝ)) * Real.exp (-a * y ^ 2) := by
          rw [norm_mul, norm_mul,
            Real.norm_of_nonneg (by positivity : 0 ≤ |y| ^ (2 * p)),
            norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.rpow_add (abs_pos.mpr hy), Real.rpow_natCast]
        exact heq.le
  have hsplit : (∫ y : ℝ, |y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2)) =
      (1 + (-1 : ℝ) ^ n) *
        (2⁻¹ * a ^ (-(2 * p + (n : ℝ) + 1) / 2) * Real.Gamma ((2 * p + (n : ℝ) + 1) / 2)) := by
    rw [← setIntegral_univ, setIntegral_congr_set ae_univ_eq_Iio_union_Ioi,
      setIntegral_union ((Set.Iio_disjoint_Ici le_rfl).mono_right Ioi_subset_Ici_self)
        measurableSet_Ioi hnorm.integrableOn hnorm.integrableOn,
      hIio, hIoi]
    ring
  have hrew : (fun y : ℝ ↦ |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * ((b * y) ^ n / (n ! : ℝ))) =
      fun y : ℝ ↦ (b ^ n / (n ! : ℝ)) * (|y| ^ (2 * p) * y ^ n * Real.exp (-a * y ^ 2)) := by
    ext y
    rw [mul_pow]
    ring
  rw [hrew, integral_const_mul, hsplit]
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, hn.neg_one_pow]
    ring
  · simp only [hn, ↓reduceIte, (Nat.not_even_iff_odd.mp hn).neg_one_pow]
    ring

private lemma integral_shifted_gaussian_eq_kummer {p a y₀ : ℝ} (hp : 0 < p) (ha : 0 < a) :
    (∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) =
      a ^ (-(2 * p + 1) / 2) * Real.Gamma ((2 * p + 1) / 2) *
        (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ) (-(a * y₀ ^ 2 : ℝ) : ℂ)).re := by
  set b := 2 * a * y₀
  have hpt : ∀ y : ℝ,
      HasSum (fun n : ℕ ↦ |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * ((b * y) ^ n / (n ! : ℝ)))
        (Real.exp (a * y₀ ^ 2) * (|y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2))) := by
    intro y
    have hexp0 : HasSum (fun n : ℕ ↦ (b * y) ^ n / (n ! : ℝ)) (Real.exp (b * y)) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp (b * y)
    have hmul := hexp0.mul_left (|y| ^ (2 * p) * Real.exp (-a * y ^ 2))
    have hval : |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * Real.exp (b * y) =
        Real.exp (a * y₀ ^ 2) * (|y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) := by
      have hexp_eq : -a * y ^ 2 + b * y = a * y₀ ^ 2 + (-a * (y - y₀) ^ 2) := by
        dsimp only [b]; ring
      rw [mul_assoc, ← Real.exp_add, hexp_eq, Real.exp_add]
      ring
    rwa [hval] at hmul
  let bound : ℕ → ℝ → ℝ := fun n y ↦
    |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * ((|b| * |y|) ^ n / (n ! : ℝ))
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable
        (fun y : ℝ ↦ |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * ((b * y) ^ n / (n ! : ℝ))) volume :=
    fun n ↦ (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity : 0 ≤ 2 * p))).mul
      (Real.continuous_exp.comp (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ y ∂volume,
      ‖|y| ^ (2 * p) * Real.exp (-a * y ^ 2) * ((b * y) ^ n / (n ! : ℝ))‖ ≤ bound n y := by
    intro n
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only [bound]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ |y| ^ (2 * p)),
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_div, norm_pow, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_natCast]
  have hsum_bound : ∀ᵐ y ∂volume, Summable (fun n ↦ bound n y) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hexp : Summable (fun n : ℕ ↦ (|b| * |y|) ^ n / (n ! : ℝ)) :=
      Real.summable_pow_div_factorial (|b| * |y|)
    exact hexp.mul_left _
  have hint_bound : Integrable (fun y : ℝ ↦ ∑' n : ℕ, bound n y) := by
    have hsum_eq : (fun y : ℝ ↦ ∑' n : ℕ, bound n y) =
        fun y : ℝ ↦ |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * Real.exp (|b| * |y|) := by
      ext y
      dsimp only [bound]
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      simp [div_eq_inv_mul, smul_eq_mul]
    rw [hsum_eq]
    have hdom1 :=
      integrable_shifted_gaussian_moment (p := p) (a := a) (y₀ := |b| / (2 * a)) hp ha
    have hdom2 :=
      integrable_shifted_gaussian_moment (p := p) (a := a) (y₀ := -(|b| / (2 * a))) hp ha
    refine (hdom1.const_mul (Real.exp (|b| ^ 2 / (4 * a)))).add
        (hdom2.const_mul (Real.exp (|b| ^ 2 / (4 * a)))) |>.mono' ?_ ?_
    · exact (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity : 0 ≤ 2 * p))).mul
        (Real.continuous_exp.comp (by fun_prop))).mul
        (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with y
      have hnn : 0 ≤ |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * Real.exp (|b| * |y|) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hexp_le : Real.exp (-a * y ^ 2) * Real.exp (|b| * |y|) ≤
          Real.exp (|b| ^ 2 / (4 * a)) * Real.exp (-a * (y - |b| / (2 * a)) ^ 2) +
            Real.exp (|b| ^ 2 / (4 * a)) * Real.exp (-a * (y - -(|b| / (2 * a))) ^ 2) := by
        have h1 : -a * y ^ 2 + |b| * y = |b| ^ 2 / (4 * a) + -a * (y - |b| / (2 * a)) ^ 2 := by
          field_simp [ha.ne']; ring
        have h2 : -a * y ^ 2 + -(|b| * y) =
            |b| ^ 2 / (4 * a) + -a * (y - -(|b| / (2 * a))) ^ 2 := by
          field_simp [ha.ne']; ring
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy, ← Real.exp_add, h1, Real.exp_add]
          exact le_add_of_nonneg_right (by positivity)
        · rw [abs_of_nonpos hy, mul_neg, ← Real.exp_add, h2, Real.exp_add]
          exact le_add_of_nonneg_left (by positivity)
      calc |y| ^ (2 * p) * Real.exp (-a * y ^ 2) * Real.exp (|b| * |y|)
          = |y| ^ (2 * p) * (Real.exp (-a * y ^ 2) * Real.exp (|b| * |y|)) := by ring
        _ ≤ |y| ^ (2 * p) *
              (Real.exp (|b| ^ 2 / (4 * a)) * Real.exp (-a * (y - |b| / (2 * a)) ^ 2) +
                Real.exp (|b| ^ 2 / (4 * a)) * Real.exp (-a * (y - -(|b| / (2 * a))) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (Real.exp (|b| ^ 2 / (4 * a)) *
              (|y| ^ (2 * p) * Real.exp (-a * (y - |b| / (2 * a)) ^ 2)) +
              Real.exp (|b| ^ 2 / (4 * a)) *
                (|y| ^ (2 * p) * Real.exp (-a * (y - -(|b| / (2 * a))) ^ 2))) := by ring
  have hsum_int := hasSum_integral_of_dominated_convergence bound hmeas hbound hsum_bound hint_bound
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at hsum_int
  have hsum_even :
      HasSum (fun n : ℕ ↦
          if Even n then
            (b ^ n / (n ! : ℝ)) * a ^ (-(2 * p + (n : ℝ) + 1) / 2) *
              Real.Gamma ((2 * p + (n : ℝ) + 1) / 2)
          else 0)
        (Real.exp (a * y₀ ^ 2) * ∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) :=
    hsum_int.congr_fun fun n ↦ (integral_even_exp_moment hp ha n).symm
  have hsum_comp :
      HasSum (fun k : ℕ ↦
          (b ^ (2 * k) / ((2 * k)! : ℝ)) * a ^ (-(2 * p + (2 * (k : ℝ)) + 1) / 2) *
            Real.Gamma ((2 * p + (2 * (k : ℝ)) + 1) / 2))
        (Real.exp (a * y₀ ^ 2) * ∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun k₁ k₂ h ↦ by
      dsimp at h
      omega
    have hsup : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k) →
        (if Even n then
          (b ^ n / (n ! : ℝ)) * a ^ (-(2 * p + (n : ℝ) + 1) / 2) *
            Real.Gamma ((2 * p + (n : ℝ) + 1) / 2)
        else 0) = 0 := by
      intro n hn
      have hnot : ¬Even n := by
        rintro ⟨k, hk⟩
        exact hn ⟨k, by dsimp; omega⟩
      simp only [hnot, ↓reduceIte]
    simpa [Function.comp_def, even_two_mul, Nat.cast_mul, Nat.cast_ofNat] using
      (hinj.hasSum_iff hsup).mpr hsum_even
  set z := a * y₀ ^ 2
  have hterm_eq : ∀ k : ℕ,
      (b ^ (2 * k) / ((2 * k)! : ℝ)) * a ^ (-(2 * p + (2 * (k : ℝ)) + 1) / 2) *
          Real.Gamma ((2 * p + (2 * (k : ℝ)) + 1) / 2) =
        (a ^ (-(2 * p + 1) / 2) * Real.Gamma (p + 1 / 2)) *
          ((ascPochhammer ℝ k).eval (p + 1 / 2) /
            ((ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ)) * z ^ k) := by
    intro k
    have hb2 : b ^ (2 * k) = 4 ^ k * a ^ (2 * k) * y₀ ^ (2 * k) := by
      dsimp only [b]
      rw [pow_mul, pow_mul, pow_mul]
      ring
    have ha_pow : a ^ (-(2 * p + 2 * (k : ℝ) + 1) / 2) =
        a ^ (-(2 * p + 1) / 2) * a ^ (-(k : ℝ)) := by
      rw [← Real.rpow_add ha]
      congr 1
      ring
    have hak : a ^ (2 * k) * a ^ (-(k : ℝ)) = a ^ k := by
      rw [← Real.rpow_natCast a (2 * k), ← Real.rpow_natCast a k, ← Real.rpow_add ha]
      congr 1
      push_cast
      ring
    have hyk : a ^ k * y₀ ^ (2 * k) = z ^ k := by
      dsimp only [z]
      rw [pow_mul, mul_pow]
    have hG_arg : (2 * p + 2 * (k : ℝ) + 1) / 2 = p + 1 / 2 + k := by ring
    rw [hb2, ha_pow, hG_arg]
    calc (4 ^ k * a ^ (2 * k) * y₀ ^ (2 * k) / ((2 * k)! : ℝ)) *
          (a ^ (-(2 * p + 1) / 2) * a ^ (-(k : ℝ))) * Real.Gamma (p + 1 / 2 + k)
        = a ^ (-(2 * p + 1) / 2) * (Real.Gamma (p + 1 / 2 + k) * ((4 : ℝ) ^ k / ((2 * k)! : ℝ))) *
            ((a ^ (2 * k) * a ^ (-(k : ℝ))) * y₀ ^ (2 * k)) := by ring
      _ = a ^ (-(2 * p + 1) / 2) *
            (Real.Gamma (p + 1 / 2) *
              ((ascPochhammer ℝ k).eval (p + 1 / 2) /
                ((ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ)))) * z ^ k := by
          rw [kummer_half_pochhammer_coeff hp k, hak, hyk]
      _ = _ := by ring
  have hsum_kummer :
      (a ^ (-(2 * p + 1) / 2) * Real.Gamma (p + 1 / 2)) *
          (Complex.kummerM ((p + 1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (z : ℂ)).re =
        Real.exp z * ∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2) := by
    rw [kummerM_half_re_eq_tsum (p + 1 / 2) z, ← tsum_mul_left]
    have hts := hsum_comp.tsum_eq
    simpa only [hterm_eq, z] using hts
  have htrans := Complex.kummerM_kummer_transform ((p + 1 / 2 : ℝ) : ℂ)
    (b := ((1 / 2 : ℝ) : ℂ)) (by
      intro n h
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]) (z : ℂ)
  have htrans_re :
      (Complex.kummerM ((p + 1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (z : ℂ)).re =
        Real.exp z * (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ) (-(z : ℂ))).re := by
    have heq : ((1 / 2 : ℝ) : ℂ) - ((p + 1 / 2 : ℝ) : ℂ) = (-p : ℂ) := by
      push_cast; ring
    have hexp_re : Complex.exp (z : ℂ) = ((Real.exp z : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
    rw [heq, hexp_re] at htrans
    have hre := congr_arg Complex.re htrans
    rw [hre]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcancel :
      Real.exp z * ∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2) =
        Real.exp z * (a ^ (-(2 * p + 1) / 2) * Real.Gamma ((2 * p + 1) / 2) *
          (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ) (-(z : ℂ))).re) := by
    calc Real.exp z * ∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)
        = (a ^ (-(2 * p + 1) / 2) * Real.Gamma (p + 1 / 2)) *
            (Complex.kummerM ((p + 1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (z : ℂ)).re :=
          hsum_kummer.symm
      _ = (a ^ (-(2 * p + 1) / 2) * Real.Gamma (p + 1 / 2)) *
            (Real.exp z * (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ) (-(z : ℂ))).re) := by
          rw [htrans_re]
      _ = Real.exp z * (a ^ (-(2 * p + 1) / 2) * Real.Gamma ((2 * p + 1) / 2) *
            (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ) (-(z : ℂ))).re) := by
          rw [show (2 * p + 1) / 2 = p + 1 / 2 by ring]
          ring
  exact mul_left_cancel₀ (Real.exp_pos z).ne' hcancel

/-- The mean squared displacement `∫ x² P₀(x, t) dx` of the free Stratonovich HDP started at
arbitrary `x₀` equals `freeMsd Dα α x₀ t` for `D_α > 0`, `α < 2`, and `t > 0`. -/
theorem integral_sq_mul_freePropagator {Dα α x₀ t : ℝ} (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * freePropagator Dα α x₀ x t) = freeMsd Dα α x₀ t := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  rw [(integrable_and_integral_sq_mul_freePropagator hD hα ht).2,
    integral_shifted_gaussian_eq_kummer hp (by positivity)]
  have hy0_sq : (1 / (4 * Dα * t)) * (effCoord α x₀) ^ 2 =
      p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα * t) := by
    have hy : (effCoord α x₀) ^ 2 = p ^ 2 * Real.rpow |x₀| (2 / p) := by
      rw [effCoord_def]
      rcases eq_or_ne x₀ 0 with rfl | hx₀
      · simp [Real.zero_rpow (by positivity : 2 / p ≠ 0)]
      · have hsgn : (realSgn x₀) ^ 2 = 1 := by
          rcases lt_trichotomy x₀ 0 with h | rfl | h
          · rw [realSgn_of_neg h]; norm_num
          · exact absurd rfl hx₀
          · rw [realSgn_of_pos h]; norm_num
        have hrpow : (|x₀| ^ (1 / p)) ^ 2 = |x₀| ^ (2 / p) := by
          rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), one_div,
            show p⁻¹ * 2 = 2 / p by ring]
        calc (p * realSgn x₀ * |x₀| ^ (1 / p)) ^ 2
            = p ^ 2 * (realSgn x₀) ^ 2 * (|x₀| ^ (1 / p)) ^ 2 := by ring
          _ = p ^ 2 * |x₀| ^ (2 / p) := by rw [hsgn, hrpow, mul_one]
    rw [hy]
    ring
  have hfree0 := freeMsdAtZero_eq_gamma_half hD hα ht
  calc 1 / (p ^ (2 * p) * Real.sqrt (4 * Real.pi * Dα * t)) *
        ((1 / (4 * Dα * t)) ^ (-(2 * p + 1) / 2) * Real.Gamma ((2 * p + 1) / 2) *
          (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ)
            (-(1 / (4 * Dα * t) * effCoord α x₀ ^ 2 : ℝ) : ℂ)).re)
      = (1 / (p ^ (2 * p) * Real.sqrt (4 * Real.pi * Dα * t)) *
          ((1 / (4 * Dα * t)) ^ (-(2 * p + 1) / 2) * Real.Gamma ((2 * p + 1) / 2))) *
          (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ)
            (-(1 / (4 * Dα * t) * effCoord α x₀ ^ 2 : ℝ) : ℂ)).re := by ring
    _ = freeMsdAtZero Dα α t *
          (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ)
            (-(p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα * t) : ℝ) : ℂ)).re := by
          rw [hfree0, hy0_sq]
    _ = freeMsd Dα α x₀ t := by
          rw [freeMsd_def]; push_cast; rfl

/-! ### 4. Recruitment-mortality MSD via Fubini exchange -/

private lemma continuous_freeMsd {Dα α x₀ : ℝ} (hD : 0 < Dα) (hα : α < 2) :
    ContinuousOn (freeMsd Dα α x₀) (Ioi 0) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  have hfree0 : ContinuousOn (freeMsdAtZero Dα α) (Ioi 0) := by
    intro t ht
    rw [funext (freeMsdAtZero_def Dα α)]
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl (mem_Ioi.mp ht).ne'))
  have hb : ∀ n : ℕ, (1 / 2 : ℂ) + (n : ℂ) ≠ 0 := by
    intro n h
    have hre := congr_arg Complex.re h
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk_cont : Continuous (Complex.kummerM (-p : ℂ) (1 / 2 : ℂ)) := by
    rw [← continuousOn_univ]
    exact (Complex.analyticOnNhd_kummerM (-p : ℂ) hb).continuousOn
  intro t ht
  rw [funext (freeMsd_def Dα α x₀)]
  refine (hfree0 t ht).mul ?_
  have harg : ContinuousWithinAt
      (fun s : ℝ ↦ ((-(p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα * s)) : ℝ) : ℂ)) (Ioi 0) t := by
    have ht0 : 4 * Dα * t ≠ 0 := by have := mem_Ioi.mp ht; positivity
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        ht0).neg)).continuousWithinAt
  have hk_re : Continuous (fun z : ℂ ↦ (Complex.kummerM (-p : ℂ) (1 / 2 : ℂ) z).re) :=
    Complex.continuous_re.comp hk_cont
  have hcomp := hk_re.continuousAt.comp_continuousWithinAt harg
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat] using hcomp

private lemma freeMsd_nonneg {Dα α x₀ t : ℝ} (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    0 ≤ freeMsd Dα α x₀ t := by
  rw [← integral_sq_mul_freePropagator hD hα ht]
  refine integral_nonneg fun x ↦ ?_
  rw [freePropagator_def]
  have h4Dt : 0 < 4 * Real.pi * Dα * t := by positivity
  positivity

private lemma freeMsd_le_bound {Dα α x₀ s : ℝ} (hD : 0 < Dα) (hα : α < 2) (hs0 : 0 < s) :
    freeMsd Dα α x₀ s ≤
      2 ^ (2 * anomExponent α) * freeMsdAtZero Dα α s +
        2 ^ (2 * anomExponent α) * |effCoord α x₀| ^ (2 * anomExponent α) /
          anomExponent α ^ (2 * anomExponent α) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  set y₀ := effCoord α x₀
  rw [← integral_sq_mul_freePropagator hD hα hs0,
    (integrable_and_integral_sq_mul_freePropagator hD hα hs0).2]
  set a := 1 / (4 * Dα * s)
  set c := 1 / (p ^ (2 * p) * Real.sqrt (4 * Real.pi * Dα * s))
  have ha : 0 < a := by positivity
  have hpt_le : ∀ y : ℝ, |y| ^ (2 * p) ≤
      2 ^ (2 * p) * |y - y₀| ^ (2 * p) + 2 ^ (2 * p) * |y₀| ^ (2 * p) := by
    intro y
    have htri : |y| ≤ 2 * max |y - y₀| |y₀| := by
      calc |y| = |(y - y₀) + y₀| := by ring_nf
        _ ≤ |y - y₀| + |y₀| := abs_add_le _ _
        _ ≤ max |y - y₀| |y₀| + max |y - y₀| |y₀| := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max |y - y₀| |y₀| := by ring
    calc |y| ^ (2 * p) ≤ (2 * max |y - y₀| |y₀|) ^ (2 * p) :=
          Real.rpow_le_rpow (abs_nonneg _) htri (by positivity)
      _ = 2 ^ (2 * p) * (max |y - y₀| |y₀|) ^ (2 * p) := Real.mul_rpow two_pos.le (by positivity)
      _ ≤ 2 ^ (2 * p) * (|y - y₀| ^ (2 * p) + |y₀| ^ (2 * p)) := by
          rcases le_total |y - y₀| |y₀| with h | h
          · rw [max_eq_right h]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
          · rw [max_eq_left h]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ = _ := by ring
  have hint1 : Integrable (fun y : ℝ ↦ |y - y₀| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) := by
    have h0 := integrable_rpow_mul_exp_neg_mul_sq_real (γ := 2 * p) (by linarith) ha
    simpa using h0.comp_sub_right y₀
  have hint2 : Integrable (fun y : ℝ ↦ Real.exp (-a * (y - y₀) ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq ha).comp_sub_right y₀
  have hint_comb : Integrable (fun y : ℝ ↦
      2 ^ (2 * p) * (|y - y₀| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) +
        2 ^ (2 * p) * |y₀| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) :=
    (hint1.const_mul _).add (hint2.const_mul _)
  have hint_lhs : Integrable (fun y : ℝ ↦ |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) :=
    integrable_shifted_gaussian_moment hp ha
  have hle_int :
      (∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) ≤
        2 ^ (2 * p) * (∫ y : ℝ, |y - y₀| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) +
          2 ^ (2 * p) * |y₀| ^ (2 * p) * (∫ y : ℝ, Real.exp (-a * (y - y₀) ^ 2)) := by
    have h1 := integral_mono hint_lhs hint_comb fun y ↦ by
      have := hpt_le y
      calc |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)
          ≤ (2 ^ (2 * p) * |y - y₀| ^ (2 * p) + 2 ^ (2 * p) * |y₀| ^ (2 * p)) *
              Real.exp (-a * (y - y₀) ^ 2) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = _ := by ring
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    exact h1
  have hint1_val :
      (∫ y : ℝ, |y - y₀| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) =
        a ^ (-(2 * p + 1) / 2) * Real.Gamma ((2 * p + 1) / 2) := by
    rw [integral_sub_right_eq_self (fun y : ℝ ↦ |y| ^ (2 * p) * Real.exp (-a * y ^ 2)) y₀]
    exact integral_rpow_mul_exp_neg_mul_sq_real (by linarith) ha
  have hint2_val :
      (∫ y : ℝ, Real.exp (-a * (y - y₀) ^ 2)) = Real.sqrt (4 * Real.pi * Dα * s) := by
    rw [integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-a * y ^ 2)) y₀,
      integral_gaussian a]
    dsimp only [a]
    congr 1
    field_simp [hD.ne', hs0.ne']
  have hmsd_s :
      c * (∫ y : ℝ, |y - y₀| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) =
        freeMsdAtZero Dα α s := by
    rw [hint1_val]
    exact freeMsdAtZero_eq_gamma_half hD hα hs0
  have hc_mul2 : c * Real.sqrt (4 * Real.pi * Dα * s) = 1 / p ^ (2 * p) := by
    dsimp only [c]
    have hsq : Real.sqrt (4 * Real.pi * Dα * s) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hsq]
  calc c * ∫ y : ℝ, |y| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)
      ≤ c * (2 ^ (2 * p) * (∫ y : ℝ, |y - y₀| ^ (2 * p) * Real.exp (-a * (y - y₀) ^ 2)) +
          2 ^ (2 * p) * |y₀| ^ (2 * p) * (∫ y : ℝ, Real.exp (-a * (y - y₀) ^ 2))) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = 2 ^ (2 * p) * freeMsdAtZero Dα α s +
          2 ^ (2 * p) * |y₀| ^ (2 * p) * (c * Real.sqrt (4 * Real.pi * Dα * s)) := by
        rw [hint2_val, ← hmsd_s]; ring
    _ = 2 ^ (2 * p) * freeMsdAtZero Dα α s + 2 ^ (2 * p) * |y₀| ^ (2 * p) / p ^ (2 * p) := by
        rw [hc_mul2]; ring

private lemma bound_freeMsd_on_Ioc {Dα α x₀ t : ℝ} (hD : 0 < Dα) (hα : α < 2) :
    ∃ M : ℝ, ∀ s ∈ Ioc (0 : ℝ) t, freeMsd Dα α x₀ s ≤ M := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  set y₀ := effCoord α x₀
  refine ⟨2 ^ (2 * p) * freeMsdAtZero Dα α t + 2 ^ (2 * p) * |y₀| ^ (2 * p) / p ^ (2 * p),
    fun s hs ↦ ?_⟩
  have hs0 : 0 < s := hs.1
  have hmsd_le : freeMsdAtZero Dα α s ≤ freeMsdAtZero Dα α t := by
    rw [freeMsdAtZero_def, freeMsdAtZero_def]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le hs.2 hp.le) ?_
    have hG1 : 0 ≤ Real.Gamma (1 + 2 * p) := (Real.Gamma_pos_of_pos (by positivity)).le
    have hG2 : 0 ≤ Real.Gamma (1 + p) := (Real.Gamma_pos_of_pos (by positivity)).le
    positivity
  have hle := freeMsd_le_bound (x₀ := x₀) hD hα hs0
  have h2p : 0 ≤ (2 : ℝ) ^ (2 * p) := by positivity
  nlinarith

private lemma intervalIntegrable_exp_mul_freeMsd {Dα α mu x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ ↦ Real.exp (-mu * s) * freeMsd Dα α x₀ s) volume 0 t := by
  obtain ⟨M, hM⟩ := bound_freeMsd_on_Ioc (x₀ := x₀) (t := t) hD hα
  have hae : AEStronglyMeasurable
      (fun s : ℝ ↦ Real.exp (-mu * s) * freeMsd Dα α x₀ s) (volume.restrict (Ioc 0 t)) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-mu * s) * freeMsd Dα α x₀ s) (Ioi 0) :=
      (Continuous.continuousOn (by fun_prop)).mul (continuous_freeMsd hD hα)
    exact (hcont.mono (fun s (hs : s ∈ Ioc 0 t) ↦ hs.1)).aestronglyMeasurable
      measurableSet_Ioc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp (-mu * s) * M) (Ioc 0 t) :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  refine hdom.mono' hae ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun s hs ↦ ?_
  have hnn : 0 ≤ Real.exp (-mu * s) * freeMsd Dα α x₀ s :=
    mul_nonneg (Real.exp_pos _).le (freeMsd_nonneg hD hα hs.1)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left (hM s hs) (Real.exp_pos _).le

private lemma integrable_uncurry_freePropagator_prod {Dα α mu x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    Integrable
      (Function.uncurry fun s x : ℝ ↦
        Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s))
      ((volume.restrict (uIoc 0 t)).prod volume) := by
  rw [uIoc_of_le ht.le]
  have hmeas_g : Measurable (Function.uncurry fun s x : ℝ ↦
      Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)) := by
    change Measurable fun p : ℝ × ℝ ↦
      Real.exp (-mu * p.1) * (p.2 ^ 2 * freePropagator Dα α x₀ p.2 p.1)
    simp_rw [freePropagator_def]
    refine (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul ?_
    refine (measurable_snd.pow_const 2).mul ?_
    have h1 : Measurable fun p : ℝ × ℝ ↦
        |p.2| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * p.1) :=
      ((continuous_abs.measurable.comp measurable_snd).pow_const _).div
        (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_fst))
    have h2 : Measurable fun p : ℝ × ℝ ↦
        Real.exp (-((effCoord α p.2 - effCoord α x₀) ^ 2) / (4 * Dα * p.1)) := by
      refine Real.measurable_exp.comp ?_
      have heff : Measurable (effCoord α) := by
        have heff_fn : effCoord α = fun x : ℝ ↦
            anomExponent α * (if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0) *
              |x| ^ (1 / anomExponent α) := by
          ext x
          rw [effCoord_def, realSgn_def]
        rw [heff_fn]
        have hsgn : Measurable fun x : ℝ ↦
            if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 :=
          Measurable.ite measurableSet_Ioi measurable_const
            (Measurable.ite measurableSet_Iio measurable_const measurable_const)
        exact (measurable_const.mul hsgn).mul (continuous_abs.measurable.pow_const _)
      exact (((heff.comp measurable_snd).sub measurable_const).pow_const 2).neg.div
        (measurable_const.mul measurable_fst)
    exact h1.mul h2
  rw [integrable_prod_iff hmeas_g.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    exact (integrable_and_integral_sq_mul_freePropagator (x₀ := x₀) hD hα hs.1).1.const_mul
      (Real.exp (-mu * s))
  · have heq :
        (fun s : ℝ ↦
            ∫ x : ℝ,
              ‖Function.uncurry (fun s x : ℝ ↦
                Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)) (s, x)‖)
          =ᵐ[volume.restrict (Ioc 0 t)]
        fun s : ℝ ↦ Real.exp (-mu * s) * freeMsd Dα α x₀ s := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
      have hcongr :
          (fun x : ℝ ↦ ‖Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)‖) =
            fun x : ℝ ↦ Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s) := by
        ext x
        rw [Real.norm_of_nonneg]
        rw [freePropagator_def]
        have : 0 < 4 * Real.pi * Dα * s := by have := hs.1; positivity
        positivity
      change (∫ x : ℝ, ‖Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)‖) =
        Real.exp (-mu * s) * freeMsd Dα α x₀ s
      rw [hcongr, integral_const_mul, integral_sq_mul_freePropagator hD hα hs.1]
    rw [integrable_congr heq]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (intervalIntegrable_exp_mul_freeMsd hD hα ht)

/-- Second moment of the unnormalized recruitment-mortality propagator `P(x, t)` for arbitrary
initial position `x₀`. -/
theorem integral_sq_mul_rmPropagator {Dα α lam mu x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * rmPropagator Dα α lam mu x₀ x t) =
      Real.exp (-mu * t) * freeMsd Dα α x₀ t +
        lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeMsd Dα α x₀ t' := by
  have hint_prod := integrable_uncurry_freePropagator_prod (mu := mu) (x₀ := x₀) hD hα ht
  have hswap := intervalIntegral_integral_swap (a := (0 : ℝ)) (b := t)
    (f := fun s x ↦ Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)) hint_prod
  have hlhs_swap :
      (∫ s in (0 : ℝ)..t, ∫ x : ℝ, Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)) =
        ∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * freeMsd Dα α x₀ s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le ht.le] at hs
    rw [integral_const_mul, integral_sq_mul_freePropagator hD hα hs.1]
  have hint_x : Integrable (fun x : ℝ ↦
      ∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)) := by
    have h1 := hint_prod.integral_prod_right
    refine h1.congr ?_
    filter_upwards with x
    change (∫ y in uIoc (0 : ℝ) t,
        Real.exp (-mu * y) * (x ^ 2 * freePropagator Dα α x₀ x y)) =
      ∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)
    rw [uIoc_of_le ht.le, intervalIntegral.integral_of_le ht.le]
  have hint_inner_x : ∀ x : ℝ,
      (∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)) =
        x ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * freePropagator Dα α x₀ x s := fun x ↦ by
    have hmul : (fun s : ℝ ↦ Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s)) =
        fun s : ℝ ↦ x ^ 2 * (Real.exp (-mu * s) * freePropagator Dα α x₀ x s) := by
      ext s; ring
    rw [hmul, intervalIntegral.integral_const_mul]
  have hint_x2 : Integrable (fun x : ℝ ↦
      x ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * freePropagator Dα α x₀ x s) :=
    hint_x.congr (Eventually.of_forall hint_inner_x)
  have hint_t0 : Integrable (fun x : ℝ ↦
      Real.exp (-mu * t) * (x ^ 2 * freePropagator Dα α x₀ x t)) :=
    (integrable_and_integral_sq_mul_freePropagator hD hα ht).1.const_mul _
  have hcongr_rm : (fun x : ℝ ↦ x ^ 2 * rmPropagator Dα α lam mu x₀ x t) =
      fun x : ℝ ↦
        Real.exp (-mu * t) * (x ^ 2 * freePropagator Dα α x₀ x t) +
          lam * (x ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * freePropagator Dα α x₀ x s) := by
    ext x
    rw [rmPropagator_def]
    ring
  rw [hcongr_rm, integral_add hint_t0 (hint_x2.const_mul lam), integral_const_mul,
    integral_const_mul, integral_sq_mul_freePropagator hD hα ht]
  congr 1
  have hrhs_swap :
      (∫ x : ℝ, x ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * freePropagator Dα α x₀ x s) =
        ∫ x : ℝ, ∫ s in (0 : ℝ)..t, Real.exp (-mu * s) * (x ^ 2 * freePropagator Dα α x₀ x s) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ (hint_inner_x x).symm)
  rw [hrhs_swap, ← hswap, hlhs_swap]

/-- Second moment of the unnormalized recruitment-mortality propagator `P(x, t)` started at
`x₀ = 0`. -/
theorem integral_sq_mul_rmPropagator_zero {Dα α lam mu t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * rmPropagator Dα α lam mu 0 x t) =
      Real.exp (-mu * t) * freeMsdAtZero Dα α t +
        lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeMsdAtZero Dα α t' := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  have h2p : 0 < 2 / anomExponent α := div_pos two_pos hp
  have hfree (s : ℝ) : freeMsd Dα α 0 s = freeMsdAtZero Dα α s := by
    simp [freeMsd_def, Real.zero_rpow h2p.ne']
  simpa [hfree] using integral_sq_mul_rmPropagator (x₀ := 0) (lam := lam) (mu := mu) hD hα ht

/-- Second moment of the normalized density `P_N(x, t)` started at `x₀ = 0` equals
`rmMsdAtZero Dα α lam mu t`. -/
theorem integral_sq_mul_normPropagator_zero {Dα α lam mu t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hmu : 0 < mu) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * normPropagator Dα α lam mu 0 x t) = rmMsdAtZero Dα α lam mu t := by
  have hrew : (fun x : ℝ ↦ x ^ 2 * normPropagator Dα α lam mu 0 x t) =
      fun x : ℝ ↦ (1 / totalMass lam mu t) * (x ^ 2 * rmPropagator Dα α lam mu 0 x t) := by
    ext x
    rw [normPropagator_def]
    ring
  rw [hrew, integral_const_mul, integral_sq_mul_rmPropagator_zero hD hα ht,
    ← rmMsd_at_zero hα hmu ht.le, rmMsd_def]
  have hp : 0 < anomExponent α := anomExponent_pos hα
  have h2p : 0 < 2 / anomExponent α := div_pos two_pos hp
  have hfree (s : ℝ) : freeMsd Dα α 0 s = freeMsdAtZero Dα α s := by
    simp [freeMsd_def, Real.zero_rpow h2p.ne']
  simp [hfree]

/-- Second moment of the normalized density `P_N(x, t)` for arbitrary `x₀` equals
`rmMsd Dα α lam mu x₀ t`. -/
theorem integral_sq_mul_normPropagator {Dα α lam mu x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * normPropagator Dα α lam mu x₀ x t) = rmMsd Dα α lam mu x₀ t := by
  have hrew : (fun x : ℝ ↦ x ^ 2 * normPropagator Dα α lam mu x₀ x t) =
      fun x : ℝ ↦ (1 / totalMass lam mu t) * (x ^ 2 * rmPropagator Dα α lam mu x₀ x t) := by
    ext x
    rw [normPropagator_def]
    ring
  rw [hrew, integral_const_mul, integral_sq_mul_rmPropagator hD hα ht, rmMsd_def]

/-! ### 5. Long-time MSD saturation independent of `λ` -/

private lemma tendsto_rpow_mul_exp_neg_atTop {p mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun t : ℝ ↦ Real.exp (-mu * t) * t ^ p) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p mu hmu
  simpa only [mul_comm (Real.exp (-mu * _)) _] using h

private lemma tendsto_kummer_factor_atTop {Dα α x₀ : ℝ} (hD : 0 < Dα) (hα : α < 2) :
    Tendsto
      (fun t : ℝ ↦
        (Complex.kummerM (-anomExponent α : ℂ) ((1 / 2 : ℝ) : ℂ)
          ((-(anomExponent α ^ 2 * Real.rpow |x₀| (2 / anomExponent α) /
            (4 * Dα * t)) : ℝ) : ℂ)).re)
      atTop (𝓝 1) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  have hb : ∀ n : ℕ, ((1 / 2 : ℝ) : ℂ) + (n : ℂ) ≠ 0 := by
    intro n h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ) z).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      ((Complex.analyticOnNhd_kummerM (-p : ℂ) hb 0 (mem_univ 0)).continuousAt)
  have harg0 : Tendsto (fun t : ℝ ↦
      -(p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα * t))) atTop (𝓝 0) := by
    have hD_ne : Dα ≠ 0 := hD.ne'
    have hdiv : Tendsto (fun t : ℝ ↦
        (p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα)) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hrew : (fun t : ℝ ↦ -(p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα * t))) =
        fun t : ℝ ↦ -((p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα)) / t) := by
      ext t; field_simp [hD_ne]
    rw [hrew]
    simpa only [neg_zero] using hdiv.neg
  have hlim : Tendsto (fun t : ℝ ↦
      (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ)
        ((-(p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα * t)) : ℝ) : ℂ)).re)
      atTop (𝓝 (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ) 0).re) :=
    hcont.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.comp harg0)
  simpa [Complex.kummerM_zero_right] using hlim

private lemma tendsto_freeMsd_mul_exp_atTop {Dα α mu x₀ : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hmu : 0 < mu) :
    Tendsto (fun t : ℝ ↦ Real.exp (-mu * t) * freeMsd Dα α x₀ t) atTop (𝓝 0) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  set C := Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p))
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-mu * t) * t ^ p) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_atTop hmu
  have h2 := tendsto_kummer_factor_atTop (x₀ := x₀) hD hα
  have hfn : (fun t : ℝ ↦ Real.exp (-mu * t) * freeMsd Dα α x₀ t) =
      fun t : ℝ ↦ C * (Real.exp (-mu * t) * t ^ p) *
        (Complex.kummerM (-p : ℂ) ((1 / 2 : ℝ) : ℂ)
          ((-(p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα * t)) : ℝ) : ℂ)).re := by
    ext t
    rw [freeMsd_def, freeMsdAtZero_def]
    dsimp only [p, C]
    push_cast
    ring
  rw [hfn]
  simpa using ((tendsto_const_nhds.mul h1).mul h2)

/-- Long-time saturation of the `x₀ = 0` recruitment-mortality MSD to `stationaryMsd Dα α mu`,
independent of the recruitment rate `λ > 0`. -/
theorem tendsto_rmMsdAtZero {Dα α lam mu : ℝ} (hD : 0 < Dα) (hα : α < 2)
    (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (rmMsdAtZero Dα α lam mu) atTop (𝓝 (stationaryMsd Dα α mu)) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  have hN : Tendsto (totalMass lam mu) atTop (𝓝 (lam / mu)) := tendsto_totalMass hmu
  have hN_ne : lam / mu ≠ 0 := div_ne_zero hlam.ne' hmu.ne'
  have hinvN : Tendsto (fun t : ℝ ↦ 1 / totalMass lam mu t) atTop (𝓝 (1 / (lam / mu))) :=
    tendsto_const_nhds.div hN hN_ne
  have hdecay : Tendsto (fun t : ℝ ↦ Real.exp (-mu * t) * t ^ p) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_atTop hmu
  have hinc : Tendsto (fun t : ℝ ↦ TauCeti.lowerIncompleteGamma (p + 1) (mu * t)) atTop
      (𝓝 (Real.Gamma (p + 1))) :=
    (TauCeti.tendsto_lowerIncompleteGamma_atTop (by positivity)).comp
      (Tendsto.const_mul_atTop hmu tendsto_id)
  have hinner : Tendsto (fun t : ℝ ↦ Real.exp (-mu * t) * t ^ p +
      lam * (TauCeti.lowerIncompleteGamma (p + 1) (mu * t) / mu ^ (p + 1))) atTop
      (𝓝 (0 + lam * (Real.Gamma (p + 1) / mu ^ (p + 1)))) :=
    hdecay.add (tendsto_const_nhds.mul (hinc.div_const _))
  have hfull := (hinvN.mul_const
    (Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p)))).mul hinner
  have hfun_eq : rmMsdAtZero Dα α lam mu =
      fun t : ℝ ↦ (1 / totalMass lam mu t) *
        (Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p))) *
        (Real.exp (-mu * t) * t ^ p +
          lam * (TauCeti.lowerIncompleteGamma (p + 1) (mu * t) / mu ^ (p + 1))) :=
    funext (rmMsdAtZero_def Dα α lam mu)
  rw [hfun_eq]
  have hlim_eq :
      1 / (lam / mu) * (Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p))) *
          (0 + lam * (Real.Gamma (p + 1) / mu ^ (p + 1))) =
        stationaryMsd Dα α mu := by
    have hG1p : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hmup : mu ^ p ≠ 0 := (Real.rpow_pos_of_pos hmu p).ne'
    have hpp : p ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hadd : 1 + p = p + 1 := by ring
    have hmup1 : mu ^ (p + 1) = mu ^ p * mu := Real.rpow_add_one hmu.ne' p
    rw [stationaryMsd_def, hmup1]
    have hdiv : lam * (Real.Gamma (p + 1) / (mu ^ p * mu)) =
        lam * Real.Gamma (1 + p) / (mu ^ p * mu) := by
      rw [← hadd]
      ring
    rw [zero_add, hdiv]
    calc 1 / (lam / mu) * (Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p))) *
          (lam * Real.Gamma (1 + p) / (mu ^ p * mu))
        = Real.Gamma (1 + 2 * p) * Dα ^ p / (mu ^ p * p ^ (2 * p)) := by
          field_simp [hlam.ne', hmu.ne', hG1p, hmup, hpp]
      _ = Real.Gamma (1 + 2 * anomExponent α) * Dα ^ anomExponent α /
            (mu ^ anomExponent α * anomExponent α ^ (2 * anomExponent α)) := rfl
  rwa [hlim_eq] at hfull

/-- Long-time saturation of `rmMsd Dα α lam mu 0` to `stationaryMsd Dα α mu`. -/
theorem tendsto_rmMsd_zero {Dα α lam mu : ℝ} (hD : 0 < Dα) (hα : α < 2)
    (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (rmMsd Dα α lam mu 0) atTop (𝓝 (stationaryMsd Dα α mu)) := by
  refine (tendsto_rmMsdAtZero hD hα hlam hmu).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (rmMsd_at_zero hα hmu ht).symm

private lemma integrableOn_exp_mul_freeMsd_Ioi {Dα α mu x₀ : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hmu : 0 < mu) :
    IntegrableOn (fun t' : ℝ ↦ Real.exp (-mu * t') * freeMsd Dα α x₀ t') (Ioi 0) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  set p := anomExponent α
  set y₀ := effCoord α x₀
  set C := Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p))
  have hcont : ContinuousOn (fun t' : ℝ ↦ Real.exp (-mu * t') * freeMsd Dα α x₀ t') (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuous_freeMsd hD hα)
  have hmeas : AEStronglyMeasurable (fun t' : ℝ ↦ Real.exp (-mu * t') * freeMsd Dα α x₀ t')
      (volume.restrict (Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hgam : IntegrableOn (fun t' : ℝ ↦ t' ^ p * Real.exp (-mu * t')) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := p)
      (by linarith) one_pos hmu
    simpa only [Real.rpow_one, neg_mul] using h1
  have hexp_int : IntegrableOn (fun t' : ℝ ↦ Real.exp (-mu * t')) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (0 : ℝ))
      (by norm_num) one_pos hmu
    simpa only [Real.rpow_zero, one_mul, Real.rpow_one, neg_mul] using h1
  have hzero_int : IntegrableOn (fun t' : ℝ ↦ Real.exp (-mu * t') * freeMsdAtZero Dα α t')
      (Ioi 0) := by
    have hrew : (fun t' : ℝ ↦ Real.exp (-mu * t') * freeMsdAtZero Dα α t') =
        fun t' : ℝ ↦ C * (t' ^ p * Real.exp (-mu * t')) := by
      ext t'
      rw [freeMsdAtZero_def]
      dsimp only [p, C]
      ring
    rw [hrew]
    exact hgam.const_mul C
  have hdom : IntegrableOn (fun t' : ℝ ↦
      2 ^ (2 * p) * (Real.exp (-mu * t') * freeMsdAtZero Dα α t') +
        (2 ^ (2 * p) * |y₀| ^ (2 * p) / p ^ (2 * p)) * Real.exp (-mu * t')) (Ioi 0) :=
    (hzero_int.const_mul _).add (hexp_int.const_mul _)
  refine hdom.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t' ht' ↦ ?_
  have hnn : 0 ≤ Real.exp (-mu * t') * freeMsd Dα α x₀ t' :=
    mul_nonneg (Real.exp_pos _).le (freeMsd_nonneg hD hα ht')
  rw [Real.norm_of_nonneg hnn]
  have hle := freeMsd_le_bound (x₀ := x₀) hD hα ht'
  calc Real.exp (-mu * t') * freeMsd Dα α x₀ t'
      ≤ Real.exp (-mu * t') *
          (2 ^ (2 * p) * freeMsdAtZero Dα α t' + 2 ^ (2 * p) * |y₀| ^ (2 * p) / p ^ (2 * p)) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = _ := by ring

/-- For arbitrary initial position `x₀`, `rmMsd Dα α lam mu x₀ t` converges as `t → ∞` to the
`λ`-independent limit `μ ∫₀^∞ e^{-μ t'} <x²(t')>₀ dt'`, which equals `stationaryMsd Dα α mu`
when `x₀ = 0` but strictly exceeds it when `x₀ ≠ 0`. -/
theorem tendsto_rmMsd {Dα α lam mu x₀ : ℝ} (hD : 0 < Dα) (hα : α < 2)
    (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (rmMsd Dα α lam mu x₀) atTop
      (𝓝 (mu * ∫ t' in Ioi (0 : ℝ), Real.exp (-mu * t') * freeMsd Dα α x₀ t')) := by
  have hint_free := integrableOn_exp_mul_freeMsd_Ioi (x₀ := x₀) hD hα hmu
  have hint_tend : Tendsto
      (fun t : ℝ ↦ ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeMsd Dα α x₀ t')
      atTop (𝓝 (∫ t' in Ioi (0 : ℝ), Real.exp (-mu * t') * freeMsd Dα α x₀ t')) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_free tendsto_id
  have hN : Tendsto (totalMass lam mu) atTop (𝓝 (lam / mu)) := tendsto_totalMass hmu
  have hN_ne : lam / mu ≠ 0 := div_ne_zero hlam.ne' hmu.ne'
  have hinvN : Tendsto (fun t : ℝ ↦ 1 / totalMass lam mu t) atTop (𝓝 (1 / (lam / mu))) :=
    tendsto_const_nhds.div hN hN_ne
  have hdecay := tendsto_freeMsd_mul_exp_atTop (x₀ := x₀) hD hα hmu
  have hnum := hdecay.add (hint_tend.const_mul lam)
  have hfull := hinvN.mul hnum
  have hfun_eq : rmMsd Dα α lam mu x₀ =
      fun t : ℝ ↦ (1 / totalMass lam mu t) *
        (Real.exp (-mu * t) * freeMsd Dα α x₀ t +
          lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeMsd Dα α x₀ t') :=
    funext (rmMsd_def Dα α lam mu x₀)
  rw [hfun_eq]
  have hlim_eq :
      1 / (lam / mu) *
          (0 + lam * ∫ t' in Ioi (0 : ℝ), Real.exp (-mu * t') * freeMsd Dα α x₀ t') =
        mu * ∫ t' in Ioi (0 : ℝ), Real.exp (-mu * t') * freeMsd Dα α x₀ t' := by
    rw [zero_add]
    field_simp [hlam.ne', hmu.ne']
  rwa [hlim_eq] at hfull

/-- Explicit normal-diffusion (`α = 0`, `p = 1`) evaluation of the free MSD,
`<x²(t)>₀ = 2 D₀ t + x₀²`. -/
theorem freeMsd_zero_alpha {Dα x₀ t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    freeMsd Dα 0 x₀ t = 2 * Dα * t + x₀ ^ 2 := by
  have hp : anomExponent 0 = 1 := anomExponent_zero
  rw [freeMsd_def, freeMsdAtZero_def, hp]
  have hG2 : Real.Gamma (1 + 1) = 1 := by norm_num
  have hG3 : Real.Gamma (1 + 2 * 1) = 2 := by
    rw [show (1 + 2 * 1 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero]
    simp
  have hfree0 : Real.Gamma (1 + 2 * 1) / (1 : ℝ) ^ (2 * 1 : ℝ) *
      (Dα ^ (1 : ℝ) / Real.Gamma (1 + 1)) * t ^ (1 : ℝ) = 2 * Dα * t := by
    rw [hG3, hG2]
    norm_num
  have hkum : (Complex.kummerM (-1 : ℂ) ((1 / 2 : ℝ) : ℂ)
      ((-(1 ^ 2 * Real.rpow |x₀| (2 / 1) / (4 * Dα * t)) : ℝ) : ℂ)).re =
      1 + x₀ ^ 2 / (2 * Dα * t) := by
    have hb : ∀ n : ℕ, ((1 / 2 : ℝ) : ℂ) + (n : ℂ) ≠ 0 := by
      intro n h
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    set z : ℂ := ((-(1 ^ 2 * Real.rpow |x₀| (2 / 1) / (4 * Dα * t)) : ℝ) : ℂ)
    have hsum := Complex.hasSum_kummerM (-1 : ℂ) hb z
    have hvanish : ∀ n : ℕ, 2 ≤ n →
        (ascPochhammer ℂ n).eval (-1 : ℂ) /
          ((ascPochhammer ℂ n).eval ((1 / 2 : ℝ) : ℂ) * (n ! : ℂ)) * z ^ n = 0 := by
      intro n hn
      have hp0 : (ascPochhammer ℂ n).eval (-1 : ℂ) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]
        exact ⟨1, hn, by norm_num⟩
      simp [hp0]
    have hts : Complex.kummerM (-1 : ℂ) ((1 / 2 : ℝ) : ℂ) z =
        ∑ n ∈ Finset.range 2,
          (ascPochhammer ℂ n).eval (-1 : ℂ) /
            ((ascPochhammer ℂ n).eval ((1 / 2 : ℝ) : ℂ) * (n ! : ℂ)) * z ^ n := by
      rw [← hsum.tsum_eq]
      refine tsum_eq_sum fun n hn ↦ hvanish n ?_
      simp only [Finset.mem_range, not_lt] at hn
      exact hn
    rw [hts]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, mul_one, div_one]
    have hre : (1 + (-1 : ℂ) / ((1 / 2 : ℝ) : ℂ) * z).re =
        1 - 2 * (-(1 ^ 2 * Real.rpow |x₀| (2 / 1) / (4 * Dα * t))) := by
      have hz_re : z.re = -(1 ^ 2 * Real.rpow |x₀| (2 / 1) / (4 * Dα * t)) :=
        Complex.ofReal_re _
      have hdiv : (-1 : ℂ) / ((1 / 2 : ℝ) : ℂ) = (-2 : ℝ) := by norm_num
      rw [hdiv]
      change (1 + ((-2 : ℝ) : ℂ) * z).re = _
      rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hz_re]
      ring
    rw [hre]
    have hrpow : Real.rpow |x₀| (2 / 1) = x₀ ^ 2 := by
      have h2 : (2 / 1 : ℝ) = 2 := by norm_num
      rw [h2]
      exact (Real.rpow_two |x₀|).trans (sq_abs x₀)
    rw [hrpow]
    field_simp [hD.ne', ht.ne']
    ring
  rw [hfree0]
  push_cast at hkum ⊢
  rw [hkum]
  field_simp [hD.ne', ht.ne']

/-- For normal diffusion (`α = 0`) started at `x₀ ≠ 0`, `rmMsd Dα 0 lam mu x₀ t` converges to
`2 * Dα / mu + x₀ ^ 2`, which strictly exceeds `stationaryMsd Dα 0 mu = 2 * Dα / mu`. -/
theorem tendsto_rmMsd_zero_alpha_ne_stationary {Dα lam mu x₀ : ℝ}
    (hD : 0 < Dα) (hlam : 0 < lam) (hmu : 0 < mu) (hx₀ : x₀ ≠ 0) :
    Tendsto (rmMsd Dα 0 lam mu x₀) atTop (𝓝 (2 * Dα / mu + x₀ ^ 2)) ∧
      stationaryMsd Dα 0 mu < 2 * Dα / mu + x₀ ^ 2 := by
  have ht := tendsto_rmMsd (x₀ := x₀) hD (by norm_num : (0 : ℝ) < 2) hlam hmu
  have heval :
      (mu * ∫ t' in Ioi (0 : ℝ), Real.exp (-mu * t') * freeMsd Dα 0 x₀ t') =
        2 * Dα / mu + x₀ ^ 2 := by
    have hcongr : EqOn (fun t' : ℝ ↦ Real.exp (-mu * t') * freeMsd Dα 0 x₀ t')
        (fun t' : ℝ ↦ (2 * Dα) * (t' ^ (1 : ℝ) * Real.exp (-mu * t')) +
          x₀ ^ 2 * (t' ^ (0 : ℝ) * Real.exp (-mu * t'))) (Ioi 0) := by
      intro t' ht'
      dsimp only
      rw [freeMsd_zero_alpha hD (mem_Ioi.mp ht'), Real.rpow_one, Real.rpow_zero]
      ring
    have h1 : IntegrableOn (fun t' : ℝ ↦ t' ^ (1 : ℝ) * Real.exp (-mu * t')) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
        (by norm_num) one_pos hmu).congr_fun
        (fun t' _ ↦ by simp [neg_mul]) measurableSet_Ioi
    have h0 : IntegrableOn (fun t' : ℝ ↦ t' ^ (0 : ℝ) * Real.exp (-mu * t')) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (0 : ℝ))
        (by norm_num) one_pos hmu).congr_fun
        (fun t' _ ↦ by simp [neg_mul]) measurableSet_Ioi
    have hv1 : (∫ t' in Ioi (0 : ℝ), t' ^ (1 : ℝ) * Real.exp (-mu * t')) = 1 / mu ^ 2 := by
      have hg := integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (1 : ℝ)) (b := mu)
        one_pos (by norm_num) hmu
      have hg' : (∫ t' in Ioi (0 : ℝ), t' ^ (1 : ℝ) * Real.exp (-mu * t')) =
          mu ^ (-(2 : ℝ)) * Real.Gamma 2 := by
        convert hg using 1
        · congr 1 with t'
          simp [Real.rpow_one, neg_mul]
        · norm_num
      rw [hg', show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        Real.rpow_neg hmu.le, show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hmu.ne']
    have hv0 : (∫ t' in Ioi (0 : ℝ), t' ^ (0 : ℝ) * Real.exp (-mu * t')) = 1 / mu := by
      have hg := integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (0 : ℝ)) (b := mu)
        one_pos (by norm_num) hmu
      have hg' : (∫ t' in Ioi (0 : ℝ), t' ^ (0 : ℝ) * Real.exp (-mu * t')) =
          mu ^ (-1 : ℝ) * Real.Gamma 1 := by
        convert hg using 1
        · congr 1 with t'
          simp [Real.rpow_one, neg_mul]
        · norm_num
      rw [hg', Real.Gamma_one, Real.rpow_neg_one]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add (h1.const_mul _) (h0.const_mul _),
      integral_const_mul, integral_const_mul, hv1, hv0]
    field_simp [hmu.ne']
  rw [heval] at ht
  refine ⟨ht, ?_⟩
  rw [stationaryMsd_def, anomExponent_zero]
  have hG3 : Real.Gamma (1 + 2 * 1) = 2 := by
    rw [show (1 + 2 * 1 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero]
    simp
  have hstat : Real.Gamma (1 + 2 * 1) * Dα ^ (1 : ℝ) / (mu ^ (1 : ℝ) * (1 : ℝ) ^ (2 * 1 : ℝ)) =
      2 * Dα / mu := by
    rw [hG3]
    norm_num
  rw [hstat]
  linarith [sq_pos_iff.mpr hx₀]

end Papers.arxiv_2610_08022
