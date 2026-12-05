module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08314.IntegralOperators

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# 2D Surface Non-Vacuity Witnesses for Single-Layer Hyper-Singularity Cancellation

Genuine 2D flat unit-disk witnesses showing that for non-solenoidal surface currents
($\int_\Gamma \mathrm{div}_\Gamma j\,d\sigma \neq 0$) on a 2D surface embedded in $\mathbb{R}^3$,
3D ambient differentiability of the Newtonian single-layer potential fails because of the
normal-derivative jump across $\Gamma$, whereas the intrinsic tangential integrability and
differentiability hypotheses of `singleLayerOp_mueller_comb_eq_ext` and its matrix-level
hyper-singularity cancellation theorems hold.

## Main declarations

* `Papers.arxiv_2608_08314.exists_2dDisk_nonSolenoidal_singleLayer_witness`,
* `Papers.arxiv_2608_08314.exists_2dDisk_ae_nonSolenoidal_singleLayer_witness`.
-/

public section

namespace Papers.arxiv_2608_08314

open BoundaryElement Filter MeasureTheory Set
open scoped Topology

section TwoDDiskWitness

private noncomputable def diskEmbed (p : ℝ × ℝ) : Euclid3 :=
  WithLp.toLp 2 ![p.1, p.2, 0]

private def unitDisk2D : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

private noncomputable def diskMeasure : Measure Euclid3 :=
  Measure.map diskEmbed (volume.restrict unitDisk2D)

private lemma diskEmbed_zero (p : ℝ × ℝ) : diskEmbed p 0 = p.1 := rfl

private lemma diskEmbed_one (p : ℝ × ℝ) : diskEmbed p 1 = p.2 := rfl

private lemma diskEmbed_two (p : ℝ × ℝ) : diskEmbed p 2 = 0 := rfl

private lemma diskEmbed_origin : diskEmbed (0, 0) = 0 := by
  ext j; fin_cases j <;> rfl

private lemma diskEmbed_add (a b : ℝ × ℝ) :
    diskEmbed (a + b) = diskEmbed a + diskEmbed b := by
  ext j; fin_cases j <;> simp [diskEmbed]

private lemma diskEmbed_smul (c : ℝ) (a : ℝ × ℝ) :
    diskEmbed (c * a.1, c * a.2) = c • diskEmbed a := by
  ext j; fin_cases j <;> simp [diskEmbed]

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private lemma measurableSet_unitDisk2D : MeasurableSet unitDisk2D :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

private lemma measurableEmbedding_diskEmbed : MeasurableEmbedding diskEmbed where
  injective := fun _ _ h ↦
    Prod.ext (congr_fun (congr_arg WithLp.ofLp h) 0) (congr_fun (congr_arg WithLp.ofLp h) 1)
  measurable :=
    ((PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun j ↦ by
      fin_cases j
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const)).measurable
  measurableSet_image' := by
    intro s hs
    have himg : diskEmbed '' s =
        {x : Euclid3 | x 2 = 0} ∩ (fun x : Euclid3 ↦ (x 0, x 1)) ⁻¹' s := by
      ext x
      refine ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨rfl, hp⟩, fun ⟨hx2, hmem⟩ ↦ ⟨(x 0, x 1), hmem, ?_⟩⟩
      change x 2 = 0 at hx2
      ext j; fin_cases j <;> simp [diskEmbed, hx2]
    rw [himg]
    exact (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const).measurableSet.inter
      (((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).measurable hs)

private lemma volume_unitDisk2D_lt_top : volume unitDisk2D < ⊤ := by
  have hsub : unitDisk2D ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp ↦ by
    change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
      ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
  exact lt_of_le_of_lt (measure_mono hsub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

private lemma volume_unitDisk2D_pos : 0 < volume unitDisk2D := by
  have hsub : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2) ⊆ unitDisk2D := by
    rintro ⟨u, v⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩; change u ^ 2 + v ^ 2 ≤ 1; nlinarith
  have hpos : (0 : ENNReal) < volume (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]; positivity
  exact lt_of_lt_of_le hpos (measure_mono hsub)

private lemma nullSingletonClass_diskMeasure : NullSingletonClass diskMeasure := by
  refine ⟨fun y ↦ ?_⟩
  rw [diskMeasure,
    Measure.map_apply measurableEmbedding_diskEmbed.measurable (measurableSet_singleton y),
    Measure.restrict_apply (measurableEmbedding_diskEmbed.measurable (measurableSet_singleton y))]
  have hsub : diskEmbed ⁻¹' {y} ⊆ {(y 0, y 1)} := fun p hp ↦ by
    rw [mem_preimage, mem_singleton_iff] at hp
    exact mem_singleton_iff.mpr (Prod.ext (congr_fun (congr_arg WithLp.ofLp hp) 0)
      (congr_fun (congr_arg WithLp.ofLp hp) 1))
  exact measure_mono_null (inter_subset_left.trans hsub) (measure_singleton _)

private lemma norm_sub_diskEmbed (z : Euclid3) (p : ℝ × ℝ) :
    ‖z - diskEmbed p‖ = Real.sqrt ((z 0 - p.1) ^ 2 + (z 1 - p.2) ^ 2 + (z 2) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (z - diskEmbed p)), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  congr 1; simp [diskEmbed, Real.norm_eq_abs, sq_abs]

private lemma norm_diskEmbed_sub (q p : ℝ × ℝ) :
    ‖diskEmbed q - diskEmbed p‖ = Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
  rw [norm_sub_diskEmbed, diskEmbed_zero, diskEmbed_one, diskEmbed_two]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

private lemma staticGreen_diskEmbed_eq (z : Euclid3) (p : ℝ × ℝ) :
    staticGreen z (diskEmbed p) * 1 = ((1 / (4 * Real.pi * ‖z - diskEmbed p‖) : ℝ) : ℂ) := by
  rw [mul_one, staticGreen_def]; push_cast; rfl

private lemma polarCoord_symm_sq_sum (q : ℝ × ℝ) :
    (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
  simp only [polarCoord_symm_apply]
  calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
      = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
    _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma setIntegral_const_Ioo_pi (c : ℝ) :
    ∫ _θ in Ioo (-Real.pi) Real.pi, c = c * (2 * Real.pi) := by
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring

private lemma measurePreserving_swap_unitDisk2D :
    MeasurePreserving Prod.swap (volume.restrict unitDisk2D) (volume.restrict unitDisk2D) := by
  have hvol : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  refine ⟨measurable_swap, ?_⟩
  have hpre : Prod.swap ⁻¹' unitDisk2D = unitDisk2D := by ext ⟨u, v⟩; simp [unitDisk2D, add_comm]
  calc Measure.map Prod.swap (volume.restrict unitDisk2D)
      = Measure.map Prod.swap (volume.restrict (Prod.swap ⁻¹' unitDisk2D)) := by rw [hpre]
    _ = (Measure.map Prod.swap volume).restrict unitDisk2D :=
        (Measure.restrict_map measurable_swap measurableSet_unitDisk2D).symm
    _ = volume.restrict unitDisk2D := by rw [hvol.map_eq]

private lemma diskPotential_normal_re (t : ℝ) :
    (∫ y, staticGreen (t • EuclideanSpace.single 2 (1 : ℝ)) y * (1 : ℂ) ∂diskMeasure).re =
      (1 / 2) * (Real.sqrt (1 + t ^ 2) - |t|) := by
  rw [diskMeasure, measurableEmbedding_diskEmbed.integral_map]
  have hre : (∫ p in unitDisk2D,
      staticGreen (t • EuclideanSpace.single 2 (1 : ℝ)) (diskEmbed p) * (1 : ℂ)).re =
      ∫ p in unitDisk2D, 1 / (4 * Real.pi * Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + t ^ 2)) := by
    have hfun : (fun p : ℝ × ℝ ↦
        staticGreen (t • EuclideanSpace.single 2 (1 : ℝ)) (diskEmbed p) * (1 : ℂ)) =
        fun p ↦ ((1 / (4 * Real.pi * Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + t ^ 2)) : ℝ) : ℂ) := by
      ext p; rw [staticGreen_diskEmbed_eq, norm_sub_diskEmbed]; simp [EuclideanSpace.single]
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  rw [hre, ← integral_indicator measurableSet_unitDisk2D, ← integral_comp_polarCoord_symm]
  have hrect : ∫ q in polarCoord.target,
      q.1 • unitDisk2D.indicator
        (fun p : ℝ × ℝ ↦ 1 / (4 * Real.pi * Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + t ^ 2)))
        (polarCoord.symm q) =
      ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        (q.1 / (4 * Real.pi * Real.sqrt (q.1 ^ 2 + t ^ 2))) * (1 : ℝ) := by
    have hsub : Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rw [polarCoord_target]; exact prod_mono Ioc_subset_Ioi_self subset_rfl
    rw [← inter_eq_right.mpr hsub,
      ← setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
    have hr0 : 0 < q.1 := hq.1
    have hmem : polarCoord.symm q ∈ unitDisk2D ↔ q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      simp only [unitDisk2D, mem_ofPred_eq, polarCoord_symm_sq_sum, mem_prod, mem_Ioc, hr0, hq.2,
        true_and, and_true]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    by_cases hq' : q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem (hmem.mpr hq'), indicator_of_mem hq', polarCoord_symm_sq_sum,
        smul_eq_mul, mul_one, mul_one_div]
    · rw [indicator_of_notMem (mt hmem.mp hq'), indicator_of_notMem hq', smul_zero]
  rw [hrect, Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r : ℝ ↦ r / (4 * Real.pi * Real.sqrt (r ^ 2 + t ^ 2)))
      (g := fun _ : ℝ ↦ (1 : ℝ)),
    setIntegral_const_Ioo_pi, one_mul]
  have hrad : ∫ r in Ioc (0 : ℝ) 1, r / (4 * Real.pi * Real.sqrt (r ^ 2 + t ^ 2)) =
      (4 * Real.pi)⁻¹ * (Real.sqrt (1 + t ^ 2) - |t|) := by
    rw [show (fun r : ℝ ↦ r / (4 * Real.pi * Real.sqrt (r ^ 2 + t ^ 2))) =
        fun r ↦ (4 * Real.pi)⁻¹ * (r / Real.sqrt (r ^ 2 + t ^ 2)) from funext fun _ ↦ by ring,
      integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r : ℝ ↦ Real.sqrt (r ^ 2 + t ^ 2))
      (f' := fun r : ℝ ↦ r / Real.sqrt (r ^ 2 + t ^ 2)) zero_le_one
      (by fun_prop : Continuous fun r : ℝ ↦ Real.sqrt (r ^ 2 + t ^ 2)).continuousOn
      (fun r hr ↦ by
        have hr0 : 0 < r := hr.1
        have hpos : r ^ 2 + t ^ 2 ≠ 0 := by positivity
        have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + t ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).add_const (t ^ 2)
        convert h1.sqrt hpos using 1
        have hsq : Real.sqrt (r ^ 2 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [hsq])
      (by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        have hmeas : Measurable fun r : ℝ ↦ r / Real.sqrt (r ^ 2 + t ^ 2) := by fun_prop
        refine (integrableOn_const (C := (1 : ℝ)) (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
          hmeas.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
        have hr0 : 0 < r := hr.1
        have hden : 0 < Real.sqrt (r ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hle : r ≤ Real.sqrt (r ^ 2 + t ^ 2) :=
          calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0.le).symm
            _ ≤ Real.sqrt (r ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0.le hden.le)]
        exact (div_le_one hden).mpr hle)
    simpa [Real.sqrt_sq_eq_abs] using hftc
  rw [hrad]; field_simp [Real.pi_ne_zero]; ring

private lemma not_differentiableAt_diskPotential_zero :
    ¬ DifferentiableAt ℝ (fun z ↦ ∫ y, staticGreen z y * (1 : ℂ) ∂diskMeasure) 0 := by
  intro hDiff
  have hDiff0 : DifferentiableAt ℝ
      (fun z ↦ ∫ y, staticGreen z y * (1 : ℂ) ∂diskMeasure)
      ((0 : ℝ) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Euclid3)) := by
    simpa only [zero_smul] using hDiff
  have hline : DifferentiableAt ℝ
      (fun t : ℝ ↦ t • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Euclid3)) 0 :=
    differentiableAt_id.smul_const _
  have hcomp1 : DifferentiableAt ℝ
      (fun t : ℝ ↦ ∫ y, staticGreen (t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) y * (1 : ℂ)
        ∂diskMeasure) 0 :=
    DifferentiableAt.comp (g := fun z ↦ ∫ y, staticGreen z y * (1 : ℂ) ∂diskMeasure) 0 hDiff0 hline
  have hcomp : DifferentiableAt ℝ
      (fun t : ℝ ↦ (∫ y, staticGreen (t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) y * (1 : ℂ)
        ∂diskMeasure).re) 0 :=
    Complex.reCLM.differentiableAt.comp 0 hcomp1
  rw [funext diskPotential_normal_re] at hcomp
  have hsqrt : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 1
    exact (h1.sqrt (by norm_num)).differentiableAt
  exact not_differentiableAt_abs_zero (by
    convert hsqrt.sub (hcomp.const_mul 2) using 1
    ext t; simp only [Pi.sub_apply]; ring)

private lemma integrableOn_inv_norm_disk (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun q : ℝ × ℝ ↦ 1 / (4 * Real.pi * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)))
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} volume := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}
  let g : ℝ × ℝ → ℝ := fun q ↦ 1 / (4 * Real.pi * Real.sqrt (q.1 ^ 2 + q.2 ^ 2))
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  refine ⟨(by fun_prop : Measurable g).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, ← lintegral_indicator hS]
  have hnorm : (fun q ↦ S.indicator (fun q ↦ ENNReal.ofReal ‖g q‖) q) =
      fun q ↦ ENNReal.ofReal (S.indicator g q) := by
    ext q; by_cases hq : q ∈ S
    · simp [indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ g q)]
    · simp [indicator_of_notMem hq]
  rw [hnorm, ← lintegral_comp_polarCoord_symm]
  have hle : ∫⁻ u in polarCoord.target,
      ENNReal.ofReal u.1 • ENNReal.ofReal (S.indicator g (polarCoord.symm u)) ≤
      ∫⁻ u in Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal (1 / (4 * Real.pi)) := by
    rw [← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    refine (setLIntegral_mono' polarCoord.open_target.measurableSet fun u hu ↦ ?_).trans
      (setLIntegral_le_lintegral polarCoord.target _)
    have hr0 : 0 < u.1 := hu.1
    by_cases huR : u.1 ≤ R
    · have hS_mem : polarCoord.symm u ∈ S := by
        simp only [S, mem_ofPred_eq, polarCoord_symm_sq_sum]; nlinarith
      rw [indicator_of_mem hS_mem,
        indicator_of_mem (show u ∈ Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from ⟨⟨hr0, huR⟩, hu.2⟩),
        smul_eq_mul, ← ENNReal.ofReal_mul hr0.le]
      simp only [g, polarCoord_symm_sq_sum, Real.sqrt_sq hr0.le]
      rw [show u.1 * (1 / (4 * Real.pi * u.1)) = 1 / (4 * Real.pi) by
        field_simp [hr0.ne', Real.pi_ne_zero]]
    · have hS_not : polarCoord.symm u ∉ S := by
        simp only [S, mem_ofPred_eq, polarCoord_symm_sq_sum]; push Not; nlinarith
      rw [indicator_of_notMem hS_not, ENNReal.ofReal_zero, smul_zero]; exact bot_le
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
    Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma diskStaticGreen_shift_integrand (t : ℝ) (p : ℝ × ℝ) :
    staticGreen (diskEmbed (t, 0)) (diskEmbed p) * (1 : ℂ) =
      ((1 / (4 * Real.pi * Real.sqrt ((p.1 - t) ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) := by
  rw [staticGreen_diskEmbed_eq, norm_diskEmbed_sub]
  congr 4; ring

private lemma integrable_diskStaticGreen_at (q : ℝ × ℝ) :
    Integrable (fun y ↦ staticGreen (diskEmbed q) y * (1 : ℂ)) diskMeasure := by
  rw [diskMeasure, measurableEmbedding_diskEmbed.integrable_map_iff]
  change Integrable (fun p ↦ staticGreen (diskEmbed q) (diskEmbed p) * (1 : ℂ)) _
  have hfun : (fun p : ℝ × ℝ ↦ staticGreen (diskEmbed q) (diskEmbed p) * (1 : ℂ)) =
      fun p ↦ ((1 / (4 * Real.pi * Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) : ℝ) : ℂ) := by
    ext p; rw [staticGreen_diskEmbed_eq, norm_diskEmbed_sub]; congr 4; ring
  rw [hfun]
  refine Complex.ofRealCLM.integrable_comp ?_
  let S : Set (ℝ × ℝ) := {u : ℝ × ℝ | (u.1 + q.1) ^ 2 + (u.2 + q.2) ^ 2 ≤ 1}
  let g : ℝ × ℝ → ℝ := fun u ↦ 1 / (4 * Real.pi * Real.sqrt (u.1 ^ 2 + u.2 ^ 2))
  have hS_meas : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  let R : ℝ := 2 + q.1 ^ 2 + q.2 ^ 2
  have hsub : S ⊆ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ R ^ 2} := fun u hu ↦ by
    change u.1 ^ 2 + u.2 ^ 2 ≤ (2 + q.1 ^ 2 + q.2 ^ 2) ^ 2
    change (u.1 + q.1) ^ 2 + (u.2 + q.2) ^ 2 ≤ 1 at hu
    nlinarith [sq_nonneg (u.1 + 2 * q.1), sq_nonneg (u.2 + 2 * q.2),
      sq_nonneg (q.1 ^ 2 + q.2 ^ 2)]
  have hintS : Integrable (S.indicator g) volume :=
    (integrable_indicator_iff hS_meas).mpr
      ((integrableOn_inv_norm_disk R (by positivity)).mono_set hsub)
  refine (integrable_indicator_iff measurableSet_unitDisk2D).mp
    ((hintS.comp_sub_right q).congr (Filter.Eventually.of_forall fun p ↦ ?_))
  have hmemS : p - q ∈ S ↔ p ∈ unitDisk2D := by
    simp [S, unitDisk2D]
  dsimp only
  by_cases hp : p ∈ unitDisk2D
  · rw [indicator_of_mem (hmemS.mpr hp), indicator_of_mem hp]
    simp only [g, Prod.fst_sub, Prod.snd_sub]; rfl
  · rw [indicator_of_notMem (mt hmemS.mp hp), indicator_of_notMem hp]

private lemma integrable_diskStaticGreen_all (z : Euclid3) :
    Integrable (fun y ↦ staticGreen z y * (1 : ℂ)) diskMeasure := by
  let q : ℝ × ℝ := (z 0, z 1)
  have hq := (measurableEmbedding_diskEmbed.integrable_map_iff).mp
    (integrable_diskStaticGreen_at q)
  rw [diskMeasure, measurableEmbedding_diskEmbed.integrable_map_iff]
  change Integrable (fun p ↦ staticGreen z (diskEmbed p) * (1 : ℂ)) _
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ staticGreen z (diskEmbed p) * (1 : ℂ)) := by
    rw [show (fun p : ℝ × ℝ ↦ staticGreen z (diskEmbed p) * (1 : ℂ)) =
        fun p ↦ ((1 / (4 * Real.pi *
          Real.sqrt ((z 0 - p.1) ^ 2 + (z 1 - p.2) ^ 2 + (z 2) ^ 2)) : ℝ) : ℂ) from
      funext fun p ↦ by rw [staticGreen_diskEmbed_eq, norm_sub_diskEmbed]]
    fun_prop
  refine hq.norm.mono' hmeas.aestronglyMeasurable ?_
  have hne : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict unitDisk2D), p ≠ q := by
    rw [ae_iff]
    exact measure_mono_null (show {p : ℝ × ℝ | ¬ p ≠ q} ⊆ {q} from fun _ hp ↦ not_not.mp hp)
      (le_antisymm ((Measure.restrict_apply_le unitDisk2D {q}).trans_eq (measure_singleton q))
        bot_le)
  filter_upwards [hne] with p hp
  change ‖staticGreen z (diskEmbed p) * (1 : ℂ)‖ ≤
    ‖staticGreen (diskEmbed q) (diskEmbed p) * (1 : ℂ)‖
  rw [staticGreen_diskEmbed_eq, staticGreen_diskEmbed_eq, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), norm_sub_diskEmbed, norm_diskEmbed_sub]
  have hpos : 0 < (z 0 - p.1) ^ 2 + (z 1 - p.2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : z 0 - p.1 = 0 := by nlinarith [sq_nonneg (z 0 - p.1), sq_nonneg (z 1 - p.2)]
    have h2 : z 1 - p.2 = 0 := by nlinarith [sq_nonneg (z 0 - p.1), sq_nonneg (z 1 - p.2)]
    exact hp (Prod.ext (by linarith) (by linarith))
  have hsq_pos : 0 < Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq_le : Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ≤
      Real.sqrt ((z 0 - p.1) ^ 2 + (z 1 - p.2) ^ 2 + (z 2) ^ 2) :=
    Real.sqrt_le_sqrt (by dsimp only [q]; nlinarith [sq_nonneg (z 2)])
  gcongr

private lemma integrableOn_inv_norm_diskEmbed (z : Euclid3) {s : Set (ℝ × ℝ)}
    (hs : s ⊆ unitDisk2D) :
    IntegrableOn (fun p : ℝ × ℝ ↦ 1 / (4 * Real.pi * ‖z - diskEmbed p‖)) s volume := by
  have hz := (measurableEmbedding_diskEmbed.integrable_map_iff).mp
    (integrable_diskStaticGreen_all z)
  have hre : IntegrableOn (fun p : ℝ × ℝ ↦ (staticGreen z (diskEmbed p) * (1 : ℂ)).re)
      unitDisk2D volume := Complex.reCLM.integrable_comp hz
  have hre' : IntegrableOn (fun p : ℝ × ℝ ↦ 1 / (4 * Real.pi * ‖z - diskEmbed p‖))
      unitDisk2D volume :=
    hre.congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [staticGreen_diskEmbed_eq, Complex.ofReal_re])
  exact hre'.mono_set hs

private lemma diskPotential_shift_bounds {t : ℝ} (ht : |t| < 1) :
    (1 - t ^ 2) / 2 ≤
        ∫ p in unitDisk2D, 1 / (4 * Real.pi * Real.sqrt ((p.1 - t) ^ 2 + p.2 ^ 2)) ∧
      ∫ p in unitDisk2D, 1 / (4 * Real.pi * Real.sqrt ((p.1 - t) ^ 2 + p.2 ^ 2)) ≤ 1 / 2 := by
  let g : ℝ × ℝ → ℝ := fun q ↦ 1 / (4 * Real.pi * Real.sqrt (q.1 ^ 2 + q.2 ^ 2))
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.1 + t) ^ 2 + q.2 ^ 2 ≤ 1}
  let R : ℝ → ℝ := fun θ ↦ -t * Real.cos θ + Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2)
  have ht2 : t ^ 2 < 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hrad_lt : ∀ θ, |t * Real.cos θ| < Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2) := fun θ ↦ by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [← Real.sqrt_sq_eq_abs, show (t * Real.cos θ) ^ 2 = t ^ 2 * Real.cos θ ^ 2 by ring]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hR_pos : ∀ θ, 0 < R θ := fun θ ↦ by
    dsimp only [R]; linarith [hrad_lt θ, le_abs_self (t * Real.cos θ)]
  have hR_le : ∀ θ, R θ ≤ 2 := fun θ ↦ by
    have h1 : |t * Real.cos θ| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul ht.le (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
    have h2 : Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (t * Real.sin θ)])
    dsimp only [R]; linarith [neg_abs_le (t * Real.cos θ)]
  have hshift_eq : ∫ p in unitDisk2D, 1 / (4 * Real.pi * Real.sqrt ((p.1 - t) ^ 2 + p.2 ^ 2)) =
      ∫ q, S.indicator g q := by
    have hmemS : ∀ q : ℝ × ℝ, q + (t, (0 : ℝ)) ∈ unitDisk2D ↔ q ∈ S := fun q ↦ by
      simp [unitDisk2D, S]
    rw [← integral_indicator measurableSet_unitDisk2D, ← integral_add_right_eq_self _ (t, (0 : ℝ))]
    congr 1; ext q; by_cases hq : q ∈ S
    · rw [indicator_of_mem ((hmemS q).mpr hq), indicator_of_mem hq]; simp [g]
    · rw [indicator_of_notMem (mt (hmemS q).mp hq), indicator_of_notMem hq]
  let F : ℝ × ℝ → ℝ := fun u ↦ (Ioc (0 : ℝ) (R u.2)).indicator (fun _ ↦ 1 / (4 * Real.pi)) u.1
  have hpolar : ∫ q, S.indicator g q = ∫ u in polarCoord.target, F u := by
    rw [← integral_comp_polarCoord_symm]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun u hu ↦ ?_
    have hr0 : 0 < u.1 := hu.1
    have hiff : polarCoord.symm u ∈ S ↔ u.1 ∈ Ioc (0 : ℝ) (R u.2) := by
      simp only [S, mem_ofPred_eq, polarCoord_symm_apply, mem_Ioc, hr0, true_and]
      have hsc := Real.sin_sq_add_cos_sq u.2
      have hrad_nn : 0 ≤ 1 - t ^ 2 * Real.sin u.2 ^ 2 := by
        have := Real.sin_sq_le_one u.2; nlinarith [sq_nonneg t]
      have hlt_neg : -Real.sqrt (1 - t ^ 2 * Real.sin u.2 ^ 2) < u.1 + t * Real.cos u.2 := by
        linarith [hrad_lt u.2, neg_abs_le (t * Real.cos u.2)]
      have hident : (u.1 * Real.cos u.2 + t) ^ 2 + (u.1 * Real.sin u.2) ^ 2 - 1 =
          (u.1 + t * Real.cos u.2) ^ 2 - (Real.sqrt (1 - t ^ 2 * Real.sin u.2 ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hrad_nn]
        nlinarith [show u.1 ^ 2 * (Real.sin u.2 ^ 2 + Real.cos u.2 ^ 2) = u.1 ^ 2 by
            rw [hsc, mul_one],
          show t ^ 2 * (Real.sin u.2 ^ 2 + Real.cos u.2 ^ 2) = t ^ 2 by rw [hsc, mul_one]]
      constructor <;> intro h <;> dsimp only [R] at * <;>
        nlinarith [Real.sqrt_nonneg (1 - t ^ 2 * Real.sin u.2 ^ 2)]
    by_cases hmem : u.1 ∈ Ioc (0 : ℝ) (R u.2)
    · rw [indicator_of_mem (hiff.mpr hmem)]
      simp only [F, indicator_of_mem hmem, g, polarCoord_symm_sq_sum, Real.sqrt_sq hr0.le,
        smul_eq_mul]
      field_simp [hr0.ne', Real.pi_ne_zero]
    · rw [indicator_of_notMem (mt hiff.mp hmem), smul_zero]; simp only [F, indicator_of_notMem hmem]
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have hR_cont : Continuous R := by fun_prop
    have hset : MeasurableSet {u : ℝ × ℝ | 0 < u.1 ∧ u.1 ≤ R u.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (hR_cont.measurable.comp measurable_snd))
    have hF_meas : Measurable F := by
      rw [show F = ({u : ℝ × ℝ | 0 < u.1 ∧ u.1 ≤ R u.2}).indicator (fun _ ↦ 1 / (4 * Real.pi))
        from funext fun u ↦ by
          by_cases h : u.1 ∈ Ioc (0 : ℝ) (R u.2)
          · rw [show F u = 1 / (4 * Real.pi) from indicator_of_mem h _,
              indicator_of_mem (show u ∈ {u : ℝ × ℝ | 0 < u.1 ∧ u.1 ≤ R u.2} from h)]
          · rw [show F u = 0 from indicator_of_notMem h _,
              indicator_of_notMem (show u ∉ {u : ℝ × ℝ | 0 < u.1 ∧ u.1 ≤ R u.2} from h)]]
      exact measurable_const.indicator hset
    have hdom : Integrable ((Ioc (0 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun _ : ℝ × ℝ ↦ 1 / (4 * Real.pi)))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioo)).mpr
        ((integrableOn_const (C := 1 / (4 * Real.pi)) (hs := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne)).mono_measure
          Measure.restrict_le_self)
    refine hdom.mono' hF_meas.aestronglyMeasurable ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun u hu ↦ ?_
    by_cases hmem : u.1 ∈ Ioc (0 : ℝ) (R u.2)
    · simp only [F, indicator_of_mem hmem,
        indicator_of_mem (show u ∈ Ioc (0 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi from
          ⟨⟨hu.1, hmem.2.trans (hR_le u.2)⟩, hu.2⟩),
        Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi)), le_refl]
    · simp only [F, indicator_of_notMem hmem, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) u
  have hsq_int : IntegrableOn (fun θ : ℝ ↦ Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2))
      (Ioo (-Real.pi) Real.pi) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hfubini : ∫ u in polarCoord.target, F u =
      (1 / (4 * Real.pi)) * ∫ θ in Ioo (-Real.pi) Real.pi,
        Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2) := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm F hF_int]
    have hinner : ∀ θ, ∫ r in Ioi (0 : ℝ), F (r, θ) = (1 / (4 * Real.pi)) * R θ := fun θ ↦ by
      change ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) (R θ)).indicator (fun _ ↦ 1 / (4 * Real.pi)) r = _
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
        setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (hR_pos θ).le, smul_eq_mul, mul_comm]
    simp_rw [hinner]
    rw [integral_const_mul]
    congr 1
    have hcos_int : IntegrableOn (fun θ : ℝ ↦ -t * Real.cos θ) (Ioo (-Real.pi) Real.pi) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    have hcos0 : ∫ θ in Ioo (-Real.pi) Real.pi, (-t * Real.cos θ) = 0 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi, Real.sin_neg,
        Real.sin_pi]
      ring
    exact (integral_add hcos_int hsq_int).trans (by rw [hcos0, zero_add])
  rw [hshift_eq, hpolar, hfubini]
  have hfin : volume (Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
  have hlo : (1 - t ^ 2) * (2 * Real.pi) ≤
      ∫ θ in Ioo (-Real.pi) Real.pi, Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2) := by
    rw [← setIntegral_const_Ioo_pi]
    refine setIntegral_mono_on (integrableOn_const (hs := hfin)) hsq_int measurableSet_Ioo
      fun θ _ ↦ ?_
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - t ^ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg t])
  have hhi : ∫ θ in Ioo (-Real.pi) Real.pi, Real.sqrt (1 - t ^ 2 * Real.sin θ ^ 2) ≤
      2 * Real.pi := by
    rw [← one_mul (2 * Real.pi), ← setIntegral_const_Ioo_pi]
    refine setIntegral_mono_on hsq_int (integrableOn_const (hs := hfin)) measurableSet_Ioo
      fun θ _ ↦ Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (t * Real.sin θ)])
  have hpos_c : 0 < 1 / (4 * Real.pi) := by positivity
  exact ⟨by calc (1 - t ^ 2) / 2
              = (1 / (4 * Real.pi)) * ((1 - t ^ 2) * (2 * Real.pi)) := by
                  field_simp [Real.pi_ne_zero]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hlo hpos_c.le,
         by calc _ ≤ (1 / (4 * Real.pi)) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hhi hpos_c.le
            _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; ring⟩

private lemma differentiableAt_diskPotential_shift :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ ∫ y, staticGreen (diskEmbed (t, 0)) y * (1 : ℂ) ∂diskMeasure) 0 := by
  let Φ : ℝ → ℝ := fun t ↦
    ∫ p in unitDisk2D, 1 / (4 * Real.pi * Real.sqrt ((p.1 - t) ^ 2 + p.2 ^ 2))
  have hΦeq : (fun t : ℝ ↦ ∫ y, staticGreen (diskEmbed (t, 0)) y * (1 : ℂ) ∂diskMeasure) =
      fun t ↦ (Φ t : ℂ) := by
    ext t
    rw [diskMeasure, measurableEmbedding_diskEmbed.integral_map,
      show (fun p ↦ staticGreen (diskEmbed (t, 0)) (diskEmbed p) * (1 : ℂ)) = _ from
        funext (diskStaticGreen_shift_integrand t), integral_complex_ofReal]
  rw [hΦeq]
  have hΦ0 : Φ 0 = 1 / 2 := by
    have hb := diskPotential_shift_bounds (t := 0) (by norm_num); linarith
  have hderiv : HasDerivAt Φ 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (by positivity : 0 < 2 * c))]
      with t ht
    have ht1 : |t| < 1 := lt_of_lt_of_le (by simpa using ht) (min_le_left _ _)
    have htc : |t| ≤ 2 * c := le_of_lt (lt_of_lt_of_le (by simpa using ht) (min_le_right _ _))
    have hb := diskPotential_shift_bounds ht1
    simp only [zero_add, smul_zero, sub_zero, Real.norm_eq_abs]
    have hdiff : |Φ t - Φ 0| ≤ t ^ 2 / 2 := by rw [hΦ0, abs_le]; constructor <;> linarith
    calc |Φ t - Φ 0| ≤ t ^ 2 / 2 := hdiff
      _ = (|t| / 2) * |t| := by rw [← sq_abs t]; ring
      _ ≤ c * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
  exact Complex.ofRealCLM.differentiableAt.comp 0 hderiv.differentiableAt

private lemma tangentCrossDir_e2_zero (t : ℝ) :
    (0 : Euclid3) + t • tangentCrossDir (EuclideanSpace.single 2 (1 : ℝ)) 0 =
      diskEmbed (0, -t) := by
  ext j; fin_cases j <;> simp [diskEmbed, tangentCrossDir_eq, cross_apply, EuclideanSpace.single]

private lemma tangentCrossDir_e2_one (t : ℝ) :
    (0 : Euclid3) + t • tangentCrossDir (EuclideanSpace.single 2 (1 : ℝ)) 1 =
      diskEmbed (t, 0) := by
  ext j; fin_cases j <;> simp [diskEmbed, tangentCrossDir_eq, cross_apply, EuclideanSpace.single]

private lemma tangentCrossDir_e2_two (t : ℝ) :
    (0 : Euclid3) + t • tangentCrossDir (EuclideanSpace.single 2 (1 : ℝ)) 2 =
      diskEmbed (0, 0) := by
  ext j; fin_cases j <;> simp [diskEmbed, tangentCrossDir_eq, EuclideanSpace.single]

private lemma staticGreen_diskEmbed_swap (t : ℝ) (p : ℝ × ℝ) :
    staticGreen (diskEmbed (0, -t)) (diskEmbed p.swap) * (1 : ℂ) =
      staticGreen (diskEmbed (-t, 0)) (diskEmbed p) * (1 : ℂ) := by
  rw [staticGreen_diskEmbed_eq, staticGreen_diskEmbed_eq, norm_diskEmbed_sub, norm_diskEmbed_sub]
  simp only [Prod.fst_swap, Prod.snd_swap]; congr 4; ring

private lemma differentiableAt_diskPotential_tangent_origin (d : Fin 3) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ ∫ y, staticGreen
        ((0 : Euclid3) + t • tangentCrossDir (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) d) y *
        (1 : ℂ) ∂diskMeasure) 0 := by
  fin_cases d
  · change DifferentiableAt ℝ (fun t : ℝ ↦ ∫ y, staticGreen
      ((0 : Euclid3) + t • tangentCrossDir (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0) y *
      (1 : ℂ) ∂diskMeasure) 0
    have hfun : (fun t : ℝ ↦ ∫ y, staticGreen
        ((0 : Euclid3) + t • tangentCrossDir (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0) y *
        (1 : ℂ) ∂diskMeasure) =
        fun t ↦ ∫ y, staticGreen (diskEmbed (-t, 0)) y * (1 : ℂ) ∂diskMeasure := by
      ext t
      rw [tangentCrossDir_e2_zero, diskMeasure, measurableEmbedding_diskEmbed.integral_map,
        measurableEmbedding_diskEmbed.integral_map,
        ← measurePreserving_swap_unitDisk2D.integral_comp
          MeasurableEquiv.prodComm.measurableEmbedding]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ staticGreen_diskEmbed_swap t p)
    rw [hfun]
    have hneg : DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (diskEmbed (t, 0)) y * (1 : ℂ) ∂diskMeasure) (-0 : ℝ) := by
      simpa only [neg_zero] using differentiableAt_diskPotential_shift
    exact hneg.comp 0 differentiableAt_id.neg
  · change DifferentiableAt ℝ (fun t : ℝ ↦ ∫ y, staticGreen
      ((0 : Euclid3) + t • tangentCrossDir (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1) y *
      (1 : ℂ) ∂diskMeasure) 0
    simp_rw [tangentCrossDir_e2_one]; exact differentiableAt_diskPotential_shift
  · change DifferentiableAt ℝ (fun t : ℝ ↦ ∫ y, staticGreen
      ((0 : Euclid3) + t • tangentCrossDir (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2) y *
      (1 : ℂ) ∂diskMeasure) 0
    simp_rw [tangentCrossDir_e2_two]; exact differentiableAt_const _

/-- Genuine 2D flat unit-disk non-vacuity witness showing that the tangential hypotheses of
`singleLayerOp_mueller_comb_eq_ext` are simultaneously satisfied by a non-solenoidal surface current
(`∫ divJ ∂σ ≠ 0`) on a 2D surface in $\mathbb{R}^3$ where 3D ambient differentiability of the
static single-layer potential fails because of the normal-derivative jump across the surface. -/
theorem exists_2dDisk_nonSolenoidal_singleLayer_witness :
    ∃ (σ : Measure Euclid3) (_ : NullSingletonClass σ) (n : Euclid3 → Euclid3)
      (divJ : Euclid3 → ℂ),
      Integrable divJ σ ∧
      (∫ y, divJ y ∂σ) ≠ 0 ∧
      (¬ DifferentiableAt ℝ (fun z ↦ ∫ y, staticGreen z y * divJ y ∂σ) 0) ∧
      (∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        Integrable (fun y ↦ staticGreen (0 + t • tangentCrossDir (n 0) d) y * divJ y) σ) ∧
      (∀ d : Fin 3,
        DifferentiableAt ℝ
          (fun t : ℝ ↦ ∫ y, staticGreen (0 + t • tangentCrossDir (n 0) d) y * divJ y ∂σ) 0) := by
  refine ⟨diskMeasure, nullSingletonClass_diskMeasure,
    fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ), fun _ ↦ (1 : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [diskMeasure, measurableEmbedding_diskEmbed.integrable_map_iff]
    exact integrableOn_const (hs := volume_unitDisk2D_lt_top.ne)
  · rw [diskMeasure, measurableEmbedding_diskEmbed.integral_map, setIntegral_const,
      Measure.real_def, Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos volume_unitDisk2D_pos.ne' volume_unitDisk2D_lt_top.ne).ne'
  · exact not_differentiableAt_diskPotential_zero
  · intro d
    exact Filter.Eventually.of_forall fun t ↦ integrable_diskStaticGreen_all _
  · intro d
    exact differentiableAt_diskPotential_tangent_origin d

private def openDisk2D : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

private def closedDisk2D (p₀ : ℝ × ℝ) (r₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - p₀.1) ^ 2 + (p.2 - p₀.2) ^ 2 ≤ r₀ ^ 2}

private lemma measurableSet_closedDisk2D (p₀ : ℝ × ℝ) (r₀ : ℝ) :
    MeasurableSet (closedDisk2D p₀ r₀) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

private lemma volume_unitCircle2D_zero :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} = 0 := by
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}
  let Rset : Set (ℝ × ℝ) := ({(1 : ℝ)} : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hC : MeasurableSet C := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hR : MeasurableSet Rset := (measurableSet_singleton 1).prod measurableSet_Ioo
  have hle : volume C ≤ volume Rset := by
    rw [← lintegral_indicator_one hC, ← lintegral_indicator_one hR,
      ← lintegral_comp_polarCoord_symm]
    refine (setLIntegral_mono' polarCoord.open_target.measurableSet fun u hu ↦ ?_).trans
      (setLIntegral_le_lintegral polarCoord.target _)
    have hr0 : 0 < u.1 := hu.1
    by_cases hu1 : u.1 = 1
    · have hmemR : u ∈ Rset := ⟨hu1, hu.2⟩
      rw [indicator_of_mem hmemR, hu1, ENNReal.ofReal_one, one_smul]
      exact indicator_le_self' (fun _ _ ↦ bot_le) _
    · have hnotC : polarCoord.symm u ∉ C := by
        simp only [C, mem_ofPred_eq, polarCoord_symm_sq_sum]
        intro hsq
        have h1 : (u.1 - 1) * (u.1 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hsub | hadd
        · exact hu1 (sub_eq_zero.mp hsub)
        · linarith
      rw [indicator_of_notMem hnotC, smul_zero]; exact bot_le
  have hR0 : volume Rset = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  exact le_antisymm (hle.trans_eq hR0) bot_le

private lemma ae_diskMeasure_mem_openDisk2D :
    ∀ᵐ x ∂diskMeasure, ∃ p ∈ openDisk2D, x = diskEmbed p := by
  have hopen : MeasurableSet openDisk2D :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have himg : {x : Euclid3 | ∃ p ∈ openDisk2D, x = diskEmbed p} = diskEmbed '' openDisk2D := by
    ext x; simp [eq_comm]
  have hmeas : MeasurableSet {x : Euclid3 | ∃ p ∈ openDisk2D, x = diskEmbed p} := by
    rw [himg]; exact measurableEmbedding_diskEmbed.measurableSet_image.mpr hopen
  rw [diskMeasure, ae_map_iff measurableEmbedding_diskEmbed.measurable.aemeasurable hmeas,
    ae_restrict_iff' measurableSet_unitDisk2D]
  have hcirc : ∀ᵐ p : ℝ × ℝ ∂volume, p ∉ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
    rw [ae_iff]; simpa using volume_unitCircle2D_zero
  filter_upwards [hcirc] with p hp hdisk
  refine ⟨p, ?_, rfl⟩
  change p.1 ^ 2 + p.2 ^ 2 < 1
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hdisk
  change p.1 ^ 2 + p.2 ^ 2 ≠ 1 at hp
  exact lt_of_le_of_ne hdisk hp

private lemma closedDisk2D_subset_unitDisk2D {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ openDisk2D) :
    closedDisk2D p₀ ((1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2) ⊆ unitDisk2D := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1
  change (p.1 - p₀.1) ^ 2 + (p.2 - p₀.2) ^ 2 ≤
    ((1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2) ^ 2 at hp
  change p₀.1 ^ 2 + p₀.2 ^ 2 < 1 at hp₀
  have hr₀_pos : 0 < (1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2 := by
    have hlt : Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hp₀
    linarith
  have hdp : ‖diskEmbed p - diskEmbed p₀‖ ≤ (1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2 := by
    rw [norm_diskEmbed_sub]
    calc Real.sqrt ((p.1 - p₀.1) ^ 2 + (p.2 - p₀.2) ^ 2)
        ≤ Real.sqrt (((1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2) ^ 2) := Real.sqrt_le_sqrt hp
      _ = (1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2 := Real.sqrt_sq hr₀_pos.le
  have hp0_norm : ‖diskEmbed p₀‖ = Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) := by
    simpa [diskEmbed_origin] using norm_diskEmbed_sub p₀ (0, 0)
  have hp_norm : ‖diskEmbed p‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    simpa [diskEmbed_origin] using norm_diskEmbed_sub p (0, 0)
  have hle1 : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ 1 := by
    calc Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
        = ‖(diskEmbed p - diskEmbed p₀) + diskEmbed p₀‖ := by rw [sub_add_cancel, hp_norm]
      _ ≤ ‖diskEmbed p - diskEmbed p₀‖ + ‖diskEmbed p₀‖ := norm_add_le _ _
      _ ≤ (1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2 + Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) := by
          rw [hp0_norm]; linarith
      _ ≤ 1 := by
          have hlt : Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) < 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hp₀
          linarith
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle1
  rwa [Real.mul_self_sqrt (by positivity), one_mul] at hsq

private lemma integral_prod_scale {r₀ : ℝ} (hr₀ : 0 < r₀) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume)
    (hf_sc : Integrable (fun u : ℝ × ℝ ↦ f (r₀ * u.1, r₀ * u.2)) volume) :
    ∫ q : ℝ × ℝ, f q = r₀ ^ 2 * ∫ u : ℝ × ℝ, f (r₀ * u.1, r₀ * u.2) := by
  have h1 : ∀ g : ℝ → ℝ, ∫ x : ℝ, g x = r₀ * ∫ u : ℝ, g (r₀ * u) := fun g ↦ by
    rw [Measure.integral_comp_mul_left g r₀, smul_eq_mul, abs_of_pos (inv_pos.mpr hr₀)]
    field_simp [hr₀.ne']
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, f (x, y) = r₀ * ∫ v : ℝ, f (x, r₀ * v) := fun x ↦
    h1 (fun y ↦ f (x, y))
  simp_rw [hinner]
  rw [integral_const_mul, h1 (fun x ↦ ∫ v : ℝ, f (x, r₀ * v))]
  ring

private lemma setIntegral_closedDisk2D_eq_scale (p₀ : ℝ × ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : closedDisk2D p₀ r₀ ⊆ unitDisk2D) (w : Euclid3) :
    ∫ p in closedDisk2D p₀ r₀, staticGreen (diskEmbed p₀ + w) (diskEmbed p) * (1 : ℂ) =
      (r₀ : ℂ) * ∫ y, staticGreen (r₀⁻¹ • w) y * (1 : ℂ) ∂diskMeasure := by
  have hlhs : ∫ p in closedDisk2D p₀ r₀, staticGreen (diskEmbed p₀ + w) (diskEmbed p) * (1 : ℂ) =
      ((∫ p in closedDisk2D p₀ r₀,
        1 / (4 * Real.pi * ‖(diskEmbed p₀ + w) - diskEmbed p‖) : ℝ) : ℂ) := by
    rw [show (fun p : ℝ × ℝ ↦ staticGreen (diskEmbed p₀ + w) (diskEmbed p) * (1 : ℂ)) =
        fun p ↦ ((1 / (4 * Real.pi * ‖(diskEmbed p₀ + w) - diskEmbed p‖) : ℝ) : ℂ) from
      funext fun p ↦ staticGreen_diskEmbed_eq _ p, integral_complex_ofReal]
  have hrhs : ∫ y, staticGreen (r₀⁻¹ • w) y * (1 : ℂ) ∂diskMeasure =
      ((∫ u in unitDisk2D, 1 / (4 * Real.pi * ‖r₀⁻¹ • w - diskEmbed u‖) : ℝ) : ℂ) := by
    rw [diskMeasure, measurableEmbedding_diskEmbed.integral_map,
      show (fun u : ℝ × ℝ ↦ staticGreen (r₀⁻¹ • w) (diskEmbed u) * (1 : ℂ)) =
        fun u ↦ ((1 / (4 * Real.pi * ‖r₀⁻¹ • w - diskEmbed u‖) : ℝ) : ℂ) from
      funext fun u ↦ staticGreen_diskEmbed_eq _ u, integral_complex_ofReal]
  rw [hlhs, hrhs, ← Complex.ofReal_mul]
  congr 1
  let f : ℝ × ℝ → ℝ := (closedDisk2D (0, 0) r₀).indicator
    (fun q ↦ 1 / (4 * Real.pi * ‖w - diskEmbed q‖))
  have htrans : ∫ p in closedDisk2D p₀ r₀,
      1 / (4 * Real.pi * ‖(diskEmbed p₀ + w) - diskEmbed p‖) = ∫ q : ℝ × ℝ, f q := by
    rw [← integral_indicator (measurableSet_closedDisk2D p₀ r₀),
      ← integral_add_right_eq_self _ p₀]
    congr 1; ext q
    have hmem : q + p₀ ∈ closedDisk2D p₀ r₀ ↔ q ∈ closedDisk2D (0, 0) r₀ := by
      simp [closedDisk2D]
    have hnorm : ‖(diskEmbed p₀ + w) - diskEmbed (q + p₀)‖ = ‖w - diskEmbed q‖ := by
      congr 1; rw [diskEmbed_add]; abel
    by_cases hq : q ∈ closedDisk2D (0, 0) r₀
    · rw [indicator_of_mem (hmem.mpr hq), show f q = 1 / (4 * Real.pi * ‖w - diskEmbed q‖) from
        indicator_of_mem hq _, hnorm]
    · rw [indicator_of_notMem (mt hmem.mp hq), show f q = 0 from indicator_of_notMem hq _]
  have hf_int : Integrable f volume := by
    have horig : Integrable ((closedDisk2D p₀ r₀).indicator
        (fun p ↦ 1 / (4 * Real.pi * ‖(diskEmbed p₀ + w) - diskEmbed p‖))) volume :=
      (integrable_indicator_iff (measurableSet_closedDisk2D p₀ r₀)).mpr
        (integrableOn_inv_norm_diskEmbed (diskEmbed p₀ + w) hsub)
    refine (horig.comp_add_right p₀).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    have hmem : q + p₀ ∈ closedDisk2D p₀ r₀ ↔ q ∈ closedDisk2D (0, 0) r₀ := by
      simp [closedDisk2D]
    have hnorm : ‖(diskEmbed p₀ + w) - diskEmbed (q + p₀)‖ = ‖w - diskEmbed q‖ := by
      congr 1; rw [diskEmbed_add]; abel
    dsimp only
    by_cases hq : q ∈ closedDisk2D (0, 0) r₀
    · rw [indicator_of_mem (hmem.mpr hq), show f q = 1 / (4 * Real.pi * ‖w - diskEmbed q‖) from
        indicator_of_mem hq _, hnorm]
    · rw [indicator_of_notMem (mt hmem.mp hq), show f q = 0 from indicator_of_notMem hq _]
  have hsc_eq : (fun u : ℝ × ℝ ↦ f (r₀ * u.1, r₀ * u.2)) =
      fun u ↦ r₀⁻¹ * unitDisk2D.indicator
        (fun u ↦ 1 / (4 * Real.pi * ‖r₀⁻¹ • w - diskEmbed u‖)) u := by
    ext u
    have hmem : (r₀ * u.1, r₀ * u.2) ∈ closedDisk2D (0, 0) r₀ ↔ u ∈ unitDisk2D := by
      simp only [closedDisk2D, unitDisk2D, mem_ofPred_eq, sub_zero]
      have hmul : (r₀ * u.1) ^ 2 + (r₀ * u.2) ^ 2 = r₀ ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
      rw [hmul]
      have hr2 : 0 < r₀ ^ 2 := by positivity
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hnorm : ‖w - diskEmbed (r₀ * u.1, r₀ * u.2)‖ = r₀ * ‖r₀⁻¹ • w - diskEmbed u‖ := by
      calc ‖w - diskEmbed (r₀ * u.1, r₀ * u.2)‖
          = ‖r₀ • (r₀⁻¹ • w - diskEmbed u)‖ := by
            congr 1; rw [smul_sub, smul_inv_smul₀ hr₀.ne', diskEmbed_smul]
        _ = r₀ * ‖r₀⁻¹ • w - diskEmbed u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
    by_cases hu : u ∈ unitDisk2D
    · rw [show f (r₀ * u.1, r₀ * u.2) =
          1 / (4 * Real.pi * ‖w - diskEmbed (r₀ * u.1, r₀ * u.2)‖) from
        indicator_of_mem (hmem.mpr hu) _, indicator_of_mem hu, hnorm]
      simp only [one_div, mul_inv]; ring
    · rw [show f (r₀ * u.1, r₀ * u.2) = 0 from indicator_of_notMem (mt hmem.mp hu) _,
        indicator_of_notMem hu, mul_zero]
  have hf_sc_int : Integrable (fun u : ℝ × ℝ ↦ f (r₀ * u.1, r₀ * u.2)) volume := by
    rw [hsc_eq]
    exact ((integrable_indicator_iff measurableSet_unitDisk2D).mpr
      (integrableOn_inv_norm_diskEmbed (r₀⁻¹ • w) subset_rfl)).const_mul r₀⁻¹
  rw [htrans, integral_prod_scale hr₀ hf_int hf_sc_int, hsc_eq, integral_const_mul,
    integral_indicator measurableSet_unitDisk2D]
  field_simp [hr₀.ne']

private lemma diskPotential_split (p₀ : ℝ × ℝ) {r₀ : ℝ}
    (hsub : closedDisk2D p₀ r₀ ⊆ unitDisk2D) (z : Euclid3) :
    ∫ y, staticGreen z y * (1 : ℂ) ∂diskMeasure =
      (∫ p in closedDisk2D p₀ r₀, staticGreen z (diskEmbed p) * (1 : ℂ)) +
        (∫ p in unitDisk2D \ closedDisk2D p₀ r₀, staticGreen z (diskEmbed p) * (1 : ℂ)) := by
  rw [diskMeasure, measurableEmbedding_diskEmbed.integral_map]
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ staticGreen z (diskEmbed p) * (1 : ℂ))
      unitDisk2D volume :=
    (measurableEmbedding_diskEmbed.integrable_map_iff).mp (integrable_diskStaticGreen_all z)
  calc ∫ p in unitDisk2D, staticGreen z (diskEmbed p) * (1 : ℂ)
      = ∫ p in closedDisk2D p₀ r₀ ∪ (unitDisk2D \ closedDisk2D p₀ r₀),
          staticGreen z (diskEmbed p) * (1 : ℂ) := by rw [union_sdiff_cancel hsub]
    _ = _ := setIntegral_union disjoint_sdiff_self_right
          (measurableSet_unitDisk2D.diff (measurableSet_closedDisk2D p₀ r₀))
          (hint.mono_set hsub) (hint.mono_set sdiff_subset)

private lemma norm_e2_le_one :
    ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Euclid3)‖ ≤ 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [EuclideanSpace.single]

private lemma norm_tangentCrossDir_e2_le_one (d : Fin 3) :
    ‖tangentCrossDir (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) d‖ ≤ 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases d
  · simp [tangentCrossDir_eq, cross_apply, EuclideanSpace.single]
  · simp [tangentCrossDir_eq, cross_apply, EuclideanSpace.single]
  · simp [tangentCrossDir_eq, EuclideanSpace.single]

private lemma differentiableAt_outerDisk_line (p₀ : ℝ × ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {v : Euclid3} (hv : ‖v‖ ≤ 1) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ ∫ p in unitDisk2D \ closedDisk2D p₀ r₀,
        staticGreen (diskEmbed p₀ + t • v) (diskEmbed p) * (1 : ℂ)) 0 := by
  let C : Set (ℝ × ℝ) := unitDisk2D \ closedDisk2D p₀ r₀
  have hC_meas : MeasurableSet C :=
    measurableSet_unitDisk2D.diff (measurableSet_closedDisk2D p₀ r₀)
  have hC_fin : volume C ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset) volume_unitDisk2D_lt_top).ne
  let Q : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    (p₀.1 + t * v 0 - p.1) ^ 2 + (p₀.2 + t * v 1 - p.2) ^ 2 + (t * v 2) ^ 2
  let Q' : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    2 * ((p₀.1 + t * v 0 - p.1) * v 0 + (p₀.2 + t * v 1 - p.2) * v 1 + (t * v 2) * v 2)
  let F : ℝ → ℝ × ℝ → ℝ := fun t p ↦ 1 / (4 * Real.pi * Real.sqrt (Q t p))
  let F' : ℝ → ℝ × ℝ → ℝ := fun t p ↦ -(Q' t p) / (8 * Real.pi * Real.sqrt (Q t p) ^ 3)
  have hnorm_Q : ∀ t p, ‖(diskEmbed p₀ + t • v) - diskEmbed p‖ = Real.sqrt (Q t p) := fun t p ↦ by
    rw [norm_sub_diskEmbed]
    congr 1
    simp [Q, diskEmbed]
  have hfun_eq : (fun t : ℝ ↦ ∫ p in C,
      staticGreen (diskEmbed p₀ + t • v) (diskEmbed p) * (1 : ℂ)) =
      fun t ↦ ((∫ p in C, F t p : ℝ) : ℂ) := by
    ext t
    rw [show (fun p : ℝ × ℝ ↦ staticGreen (diskEmbed p₀ + t • v) (diskEmbed p) * (1 : ℂ)) =
        fun p ↦ ((F t p : ℝ) : ℂ) from funext fun p ↦ by
      rw [staticGreen_diskEmbed_eq, hnorm_Q], integral_complex_ofReal]
  rw [hfun_eq]
  refine Complex.ofRealCLM.differentiableAt.comp 0 ?_
  have hQ_ge : ∀ p ∈ C, ∀ t ∈ Metric.ball (0 : ℝ) (r₀ / 2),
      r₀ / 2 ≤ Real.sqrt (Q t p) := fun p hp t ht ↦ by
    have ht_abs : |t| < r₀ / 2 := by simpa [Real.dist_eq] using ht
    have hp_not : r₀ ^ 2 < (p.1 - p₀.1) ^ 2 + (p.2 - p₀.2) ^ 2 := by
      have := hp.2; simp only [closedDisk2D, mem_ofPred_eq, not_le] at this; exact this
    have hp_out : r₀ < ‖diskEmbed p₀ - diskEmbed p‖ := by
      rw [norm_diskEmbed_sub]
      calc r₀ = Real.sqrt (r₀ ^ 2) := (Real.sqrt_sq hr₀.le).symm
        _ < Real.sqrt ((p₀.1 - p.1) ^ 2 + (p₀.2 - p.2) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have htri : ‖diskEmbed p₀ - diskEmbed p‖ ≤
        ‖(diskEmbed p₀ + t • v) - diskEmbed p‖ + ‖t • v‖ := by
      calc ‖diskEmbed p₀ - diskEmbed p‖
          = ‖((diskEmbed p₀ + t • v) - diskEmbed p) - t • v‖ := by congr 1; abel
        _ ≤ ‖(diskEmbed p₀ + t • v) - diskEmbed p‖ + ‖t • v‖ := norm_sub_le _ _
    have htv : ‖t • v‖ ≤ |t| := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (abs_nonneg t)
    rw [← hnorm_Q]; linarith
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 := by
    have h1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict C) (F := F) (F' := F') (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) (r₀ / 2))
    (bound := fun _ ↦ 1 / (4 * Real.pi * (r₀ / 2) ^ 2))
    (Metric.ball_mem_nhds (0 : ℝ) (by positivity))
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Measurable (F t)).aestronglyMeasurable)
    (by
      have h0 : F 0 = fun p ↦ 1 / (4 * Real.pi * ‖diskEmbed p₀ - diskEmbed p‖) := by
        ext p; simp only [F, ← hnorm_Q, zero_smul, add_zero]
      rw [h0]; exact integrableOn_inv_norm_diskEmbed (diskEmbed p₀) sdiff_subset)
    (by fun_prop : Measurable (F' 0)).aestronglyMeasurable
    (ae_restrict_of_forall_mem hC_meas fun p hp t ht ↦ by
      have hsq_ge : r₀ / 2 ≤ Real.sqrt (Q t p) := hQ_ge p hp t ht
      have hsq_pos : 0 < Real.sqrt (Q t p) := lt_of_lt_of_le (by positivity) hsq_ge
      have hQ_nn : 0 ≤ Q t p := by dsimp only [Q]; positivity
      have hQ_ge2 : (r₀ / 2) ^ 2 ≤ Q t p := by
        have h := mul_self_le_mul_self (by positivity) hsq_ge
        rwa [Real.mul_self_sqrt hQ_nn, ← sq] at h
      have hQ_pos : 0 < Q t p := lt_of_lt_of_le (by positivity) hQ_ge2
      let a := p₀.1 + t * v 0 - p.1
      let b := p₀.2 + t * v 1 - p.2
      let c := t * v 2
      have hlag : (a * v 0 + b * v 1 + c * v 2) ^ 2 ≤
          (a ^ 2 + b ^ 2 + c ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
        nlinarith [sq_nonneg (a * v 1 - b * v 0), sq_nonneg (b * v 2 - c * v 1),
          sq_nonneg (c * v 0 - a * v 2)]
      have hcs : |a * v 0 + b * v 1 + c * v 2| ≤ Real.sqrt (Q t p) := by
        have hsq_le : (a * v 0 + b * v 1 + c * v 2) ^ 2 ≤ Real.sqrt (Q t p) ^ 2 := by
          rw [Real.sq_sqrt hQ_nn]
          exact hlag.trans (by nlinarith [show a ^ 2 + b ^ 2 + c ^ 2 = Q t p from rfl])
        exact abs_le_of_sq_le_sq hsq_le hsq_pos.le
      have hQ'_abs : |Q' t p| ≤ 2 * Real.sqrt (Q t p) := by
        change |2 * (a * v 0 + b * v 1 + c * v 2)| ≤ 2 * Real.sqrt (Q t p)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [Real.norm_eq_abs]
      change |-(Q' t p) / (8 * Real.pi * Real.sqrt (Q t p) ^ 3)| ≤ _
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 8 * Real.pi * Real.sqrt (Q t p) ^ 3)]
      have hQ3 : Real.sqrt (Q t p) ^ 3 = Q t p * Real.sqrt (Q t p) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt hQ_nn]
      calc |Q' t p| / (8 * Real.pi * Real.sqrt (Q t p) ^ 3)
          ≤ (2 * Real.sqrt (Q t p)) / (8 * Real.pi * Real.sqrt (Q t p) ^ 3) := by gcongr
        _ = 1 / (4 * Real.pi * Q t p) := by
            rw [hQ3]; field_simp [Real.pi_ne_zero, hsq_pos.ne']; ring
        _ ≤ 1 / (4 * Real.pi * (r₀ / 2) ^ 2) := by gcongr)
    (integrableOn_const (hs := hC_fin))
    (ae_restrict_of_forall_mem hC_meas fun p hp t ht ↦ by
      have hsq_ge : r₀ / 2 ≤ Real.sqrt (Q t p) := hQ_ge p hp t ht
      have hsq_pos : 0 < Real.sqrt (Q t p) := lt_of_lt_of_le (by positivity) hsq_ge
      have hQ_nn : 0 ≤ Q t p := by dsimp only [Q]; positivity
      have hQ_pos : 0 < Q t p := by
        have h := mul_self_le_mul_self (by positivity) hsq_ge
        rw [Real.mul_self_sqrt hQ_nn, ← sq] at h
        exact lt_of_lt_of_le (by positivity) h
      have h0 : HasDerivAt (fun s : ℝ ↦ p₀.1 + s * v 0 - p.1) (v 0) t := by
        simpa using ((hasDerivAt_id t).mul_const (v 0)).const_add p₀.1 |>.sub_const p.1
      have h1 : HasDerivAt (fun s : ℝ ↦ p₀.2 + s * v 1 - p.2) (v 1) t := by
        simpa using ((hasDerivAt_id t).mul_const (v 1)).const_add p₀.2 |>.sub_const p.2
      have h2 : HasDerivAt (fun s : ℝ ↦ s * v 2) (v 2) t := by
        simpa using (hasDerivAt_id t).mul_const (v 2)
      have hQ_d : HasDerivAt (fun s : ℝ ↦ Q s p) (Q' t p) t := by
        convert ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2) using 1
        dsimp only [Q']; ring
      have hden_d : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * Real.sqrt (Q s p))
          (4 * Real.pi * (Q' t p / (2 * Real.sqrt (Q t p)))) t :=
        (hQ_d.sqrt hQ_pos.ne').const_mul (4 * Real.pi)
      have hden_ne : 4 * Real.pi * Real.sqrt (Q t p) ≠ 0 := by positivity
      have hF_inv : (fun s : ℝ ↦ F s p) = fun s ↦ (4 * Real.pi * Real.sqrt (Q s p))⁻¹ := by
        ext s; simp only [F, one_div]
      rw [hF_inv]
      convert hden_d.inv hden_ne using 1
      have hQ3 : Real.sqrt (Q t p) ^ 3 = Q t p * Real.sqrt (Q t p) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt hQ_nn]
      dsimp only [F']
      rw [hQ3, mul_pow, mul_pow, Real.sq_sqrt hQ_nn]
      field_simp [Real.pi_ne_zero, hsq_pos.ne', hQ_pos.ne']; ring)
  exact hparam.2.differentiableAt

private lemma not_differentiableAt_diskPotential_openDisk {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ openDisk2D) :
    ¬ DifferentiableAt ℝ (fun z ↦ ∫ y, staticGreen z y * (1 : ℂ) ∂diskMeasure) (diskEmbed p₀) := by
  intro hDiff
  let r₀ : ℝ := (1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2
  have hr₀ : 0 < r₀ := by
    have hlt : Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hp₀
    dsimp only [r₀]; linarith
  have hsub : closedDisk2D p₀ r₀ ⊆ unitDisk2D := closedDisk2D_subset_unitDisk2D hp₀
  let e2 : Euclid3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hDiff0 : DifferentiableAt ℝ (fun z ↦ ∫ y, staticGreen z y * (1 : ℂ) ∂diskMeasure)
      (diskEmbed p₀ + (0 : ℝ) • e2) := by
    simpa only [zero_smul, add_zero] using hDiff
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ diskEmbed p₀ + t • e2) 0 :=
    (differentiableAt_id.smul_const e2).const_add (diskEmbed p₀)
  have hfull : DifferentiableAt ℝ
      (fun t : ℝ ↦ (∫ y, staticGreen (diskEmbed p₀ + t • e2) y * (1 : ℂ) ∂diskMeasure).re) 0 :=
    Complex.reCLM.differentiableAt.comp 0
      (DifferentiableAt.comp (g := fun z ↦ ∫ y, staticGreen z y * (1 : ℂ) ∂diskMeasure)
        0 hDiff0 hline)
  have houter : DifferentiableAt ℝ
      (fun t : ℝ ↦ (∫ p in unitDisk2D \ closedDisk2D p₀ r₀,
        staticGreen (diskEmbed p₀ + t • e2) (diskEmbed p) * (1 : ℂ)).re) 0 :=
    Complex.reCLM.differentiableAt.comp 0
      (differentiableAt_outerDisk_line p₀ hr₀ norm_e2_le_one)
  have hinner : DifferentiableAt ℝ
      (fun t : ℝ ↦ (∫ p in closedDisk2D p₀ r₀,
        staticGreen (diskEmbed p₀ + t • e2) (diskEmbed p) * (1 : ℂ)).re) 0 := by
    convert hfull.sub houter using 1
    ext t
    simp only [Pi.sub_apply]
    rw [diskPotential_split p₀ hsub (diskEmbed p₀ + t • e2), Complex.add_re, add_sub_cancel_right]
  have hinner_eq : (fun t : ℝ ↦ (∫ p in closedDisk2D p₀ r₀,
      staticGreen (diskEmbed p₀ + t • e2) (diskEmbed p) * (1 : ℂ)).re) =
      fun t : ℝ ↦ (r₀ / 2) * Real.sqrt (1 + (t / r₀) ^ 2) - (1 / 2) * |t| := by
    ext t
    rw [setIntegral_closedDisk2D_eq_scale p₀ hr₀ hsub (t • e2), Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show r₀⁻¹ • (t • e2) = (t / r₀) • e2 by rw [smul_smul, div_eq_inv_mul, mul_comm],
      diskPotential_normal_re (t / r₀)]
    have habs : r₀ * |t / r₀| = |t| := by
      rw [abs_div, abs_of_pos hr₀, mul_div_cancel₀ _ hr₀.ne']
    nlinarith
  rw [hinner_eq] at hinner
  have hsqrt : DifferentiableAt ℝ (fun t : ℝ ↦ (r₀ / 2) * Real.sqrt (1 + (t / r₀) ^ 2)) 0 := by
    have hq : HasDerivAt (fun t : ℝ ↦ t / r₀) (1 / r₀) 0 :=
      (hasDerivAt_id (0 : ℝ)).div_const r₀
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + (t / r₀) ^ 2) (2 * ((0 : ℝ) / r₀) ^ (2 - 1) * (1 / r₀))
        0 := (hq.pow 2).const_add 1
    exact ((h1.sqrt (by norm_num)).const_mul (r₀ / 2)).differentiableAt
  exact not_differentiableAt_abs_zero (by
    convert (hsqrt.sub hinner).const_mul 2 using 1
    ext t; simp only [Pi.sub_apply]; ring)

private lemma differentiableAt_diskPotential_tangent_openDisk {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ openDisk2D)
    (d : Fin 3) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ ∫ y, staticGreen
        (diskEmbed p₀ + t • tangentCrossDir (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) d) y *
        (1 : ℂ) ∂diskMeasure) 0 := by
  let r₀ : ℝ := (1 - Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2)) / 2
  have hr₀ : 0 < r₀ := by
    have hlt : Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hp₀
    dsimp only [r₀]; linarith
  have hsub : closedDisk2D p₀ r₀ ⊆ unitDisk2D := closedDisk2D_subset_unitDisk2D hp₀
  let v : Euclid3 := tangentCrossDir (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) d
  have hsplit : (fun t : ℝ ↦ ∫ y, staticGreen (diskEmbed p₀ + t • v) y * (1 : ℂ) ∂diskMeasure) =
      (fun t : ℝ ↦ ∫ p in closedDisk2D p₀ r₀,
          staticGreen (diskEmbed p₀ + t • v) (diskEmbed p) * (1 : ℂ)) +
        (fun t : ℝ ↦ ∫ p in unitDisk2D \ closedDisk2D p₀ r₀,
          staticGreen (diskEmbed p₀ + t • v) (diskEmbed p) * (1 : ℂ)) := by
    ext t; exact diskPotential_split p₀ hsub (diskEmbed p₀ + t • v)
  rw [hsplit]
  have hinner : DifferentiableAt ℝ
      (fun t : ℝ ↦ ∫ p in closedDisk2D p₀ r₀,
        staticGreen (diskEmbed p₀ + t • v) (diskEmbed p) * (1 : ℂ)) 0 := by
    have heq : (fun t : ℝ ↦ ∫ p in closedDisk2D p₀ r₀,
        staticGreen (diskEmbed p₀ + t • v) (diskEmbed p) * (1 : ℂ)) =
        fun t : ℝ ↦ (r₀ : ℂ) * ∫ y, staticGreen ((0 : Euclid3) + (t / r₀) • v) y * (1 : ℂ)
          ∂diskMeasure := by
      ext t
      rw [setIntegral_closedDisk2D_eq_scale p₀ hr₀ hsub (t • v), zero_add,
        show r₀⁻¹ • (t • v) = (t / r₀) • v by rw [smul_smul, div_eq_inv_mul, mul_comm]]
    rw [heq]
    have h0 : DifferentiableAt ℝ
        (fun s : ℝ ↦ ∫ y, staticGreen ((0 : Euclid3) + s • v) y * (1 : ℂ) ∂diskMeasure)
        ((0 : ℝ) / r₀) := by
      simpa only [zero_div] using differentiableAt_diskPotential_tangent_origin d
    have hcomp : DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen ((0 : Euclid3) + (t / r₀) • v) y * (1 : ℂ) ∂diskMeasure)
        0 :=
      DifferentiableAt.comp
        (g := fun s : ℝ ↦ ∫ y, staticGreen ((0 : Euclid3) + s • v) y * (1 : ℂ) ∂diskMeasure)
        0 h0 (differentiableAt_id.div_const r₀)
    exact hcomp.const_mul (r₀ : ℂ)
  have houter : DifferentiableAt ℝ
      (fun t : ℝ ↦ ∫ p in unitDisk2D \ closedDisk2D p₀ r₀,
        staticGreen (diskEmbed p₀ + t • v) (diskEmbed p) * (1 : ℂ)) 0 :=
    differentiableAt_outerDisk_line p₀ hr₀ (norm_tangentCrossDir_e2_le_one d)
  exact hinner.add houter

/-- Almost-everywhere 2D flat unit-disk non-vacuity witness showing that at $\sigma$-a.e. point
$x$ of the flat unit disk in $\mathbb{R}^3$ with constant non-solenoidal surface divergence
$\mathrm{div}_\Gamma j \equiv 1$, 3D ambient differentiability of the static single-layer
potential fails while all intrinsic tangential integrability and differentiability hypotheses
hold. -/
theorem exists_2dDisk_ae_nonSolenoidal_singleLayer_witness :
    ∃ (σ : Measure Euclid3) (_ : NullSingletonClass σ) (n : Euclid3 → Euclid3)
      (divJ : Euclid3 → ℂ),
      Integrable divJ σ ∧
      (∫ y, divJ y ∂σ) ≠ 0 ∧
      (∀ᵐ x ∂σ, ¬ DifferentiableAt ℝ (fun z ↦ ∫ y, staticGreen z y * divJ y ∂σ) x) ∧
      (∀ᵐ x ∂σ, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (n x) d) y * divJ y) σ) ∧
      (∀ᵐ x ∂σ, ∀ d : Fin 3,
        DifferentiableAt ℝ
          (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (n x) d) y * divJ y ∂σ) 0) := by
  refine ⟨diskMeasure, nullSingletonClass_diskMeasure,
    fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ), fun _ ↦ (1 : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [diskMeasure, measurableEmbedding_diskEmbed.integrable_map_iff]
    exact integrableOn_const (hs := volume_unitDisk2D_lt_top.ne)
  · rw [diskMeasure, measurableEmbedding_diskEmbed.integral_map, setIntegral_const,
      Measure.real_def, Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos volume_unitDisk2D_pos.ne' volume_unitDisk2D_lt_top.ne).ne'
  · exact ae_diskMeasure_mem_openDisk2D.mono fun x ⟨p, hp, hx⟩ ↦
      hx ▸ not_differentiableAt_diskPotential_openDisk hp
  · exact Filter.Eventually.of_forall fun _ _ ↦
      Filter.Eventually.of_forall fun _ ↦ integrable_diskStaticGreen_all _
  · exact ae_diskMeasure_mem_openDisk2D.mono fun x ⟨p, hp, hx⟩ d ↦
      hx ▸ differentiableAt_diskPotential_tangent_openDisk hp d

end TwoDDiskWitness

end Papers.arxiv_2608_08314
