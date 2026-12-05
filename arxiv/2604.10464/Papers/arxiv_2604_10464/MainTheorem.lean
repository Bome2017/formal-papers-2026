/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerang Li, Zipeng Wang, "On the converse of
   the Shimorin--Peláez--Rättyä--Wick theorem", arXiv:2604.10464,
   https://arxiv.org/abs/2604.10464, DOI: https://doi.org/10.4153/s0008439526102562. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_10464/README.md.
-/

public import Papers.arxiv_2604_10464.BergmanRepresentation
public import Papers.arxiv_2604_10464.LogSubharmonicConvexity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Characterization of Radial Logarithmically Subharmonic Shimorin-Type Kernels

Formalizes the main characterization theorems from Sections 1 and 3 of Yuerang Li and Zipeng Wang,
*On the converse of the Shimorin–Peláez–Rättyä–Wick theorem* (`arXiv:2604.10464`,
`2026-Shimorin_kernel-v7.tex`), proved under standard Lean axioms:

1. **Predicates and weighted Bergman measure** (`IsLogConvexOnIoiZero`, `diskWeightMeasure`,
   `IsRadialLogSubharmonicBergmanKernel`): formalizes strictly positive logarithmically convex
   functions $h : (0, \infty) \to (0, \infty)$ (guarding `Real.log` against nonpositive inputs),
   weighted normalized area measures $\sigma \,\mathrm{d}A$ on the unit disc, and Bergman kernels
   induced by radial logarithmically subharmonic weights.
2. **RKHS equivalence for radial logarithmically subharmonic weights**
   (`isBergmanRKHS_diskWeightMeasure_iff_of_radial_isLogSubharmonicOn`): a radial logarithmically
   subharmonic function $\omega$ on `Metric.ball (0 : ℂ) 1` defines a Bergman reproducing kernel
   Hilbert space `Complex.IsBergmanRKHS (diskWeightMeasure ω)` if and only if
   $r \mapsto r \omega(r)$ is integrable on $(0, 1)$ and $\omega$ does not vanish identically on
   the disc.
3. **Change of variables $r = e^{-t/2}$** (`two_mul_integral_pow_odd_eq_laplace`,
   `integrableOn_mul_radial_iff_Ioi`,
   `two_mul_integral_pow_odd_radialLogConvexWeightExt`): relates radial odd moments
   $2 \int_0^1 r^{2n+1} \omega(r)\,\mathrm{d}r$ to Laplace moments
   $\int_0^\infty e^{-nt} h(t)\,\mathrm{d}t$ with $h(t) = e^{-t}\omega(e^{-t/2})$.
4. **Main characterization theorems**
   (`exists_radial_logSubharmonic_bergmanKernel_eq_shimorinKernel_iff`,
   `isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff_of_prw`,
   `isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff`): characterizes when the Shimorin-type
   kernel $S_\nu$ is the Bergman kernel of a radial logarithmically subharmonic weight on the unit
   disc, both under the Peláez–Rättyä–Wick hypothesis and unconditionally for any finite Borel
   measure $\nu$ on $[0, 1]$. The moment factor
   `HarmonicMoment.harmonicBernsteinTransform ν ((n : ℝ) + 1)` evaluates the continuous extension
   $\sum_{k=0}^n r^k$ of $(1 - r^{n+1}) / (1 - r)$ at $r = 1$ (avoiding `0 / 0 = 0` totalization
   when $\nu(\{1\}) > 0$).
5. **Non-vacuity witnesses**: verifies joint satisfiability for the unweighted Bergman kernel
   ($\nu = \delta_1$, $\omega \equiv 1$, $h(t) = e^{-t}$), for the singular-at-origin radial
   weight $\omega(z) = 2 \|z\|^2$ ($\nu = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1$,
   $h(t) = 2 e^{-2t}$, where $\log \omega(0) = -\infty$), and refutation for the Szegő kernel
   ($\nu = \delta_0$).

## Main declarations

* `Papers.arxiv_2604_10464.IsLogConvexOnIoiZero`: strictly positive log-convexity on `(0, ∞)`.
* `Papers.arxiv_2604_10464.diskWeightMeasure`: weighted normalized disc area measure.
* `Papers.arxiv_2604_10464.IsRadialLogSubharmonicBergmanKernel`: Bergman kernel of a radial
  logarithmically subharmonic weight on the unit disc.
* `Papers.arxiv_2604_10464.isBergmanRKHS_diskWeightMeasure_iff_of_radial_isLogSubharmonicOn`:
  RKHS characterization for radial logarithmically subharmonic weights.
* `Papers.arxiv_2604_10464.exists_radial_logSubharmonic_bergmanKernel_eq_shimorinKernel_iff`:
  characterization in terms of integrable radial log-subharmonic weights and log-convex Laplace
  profiles.
* `Papers.arxiv_2604_10464.isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff_of_prw` and
  `Papers.arxiv_2604_10464.isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff`:
  characterization of Shimorin-type radial log-subharmonic Bergman kernels (with and without the
  Peláez–Rättyä–Wick assumption).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_10464

open Complex HarmonicMoment MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

/-! ### Predicates and Weighted Bergman Measure -/

/-- A function `h : ℝ → ℝ` is logarithmically convex on `(0, ∞)` if it is strictly positive on
`Set.Ioi 0` and `t ↦ Real.log (h t)` is convex on `Set.Ioi 0`. -/
def IsLogConvexOnIoiZero (h : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioi (0 : ℝ), 0 < h t) ∧ ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ Real.log (h t))

/-- Definitional unfolding of `IsLogConvexOnIoiZero`. -/
theorem isLogConvexOnIoiZero_def (h : ℝ → ℝ) :
    IsLogConvexOnIoiZero h =
      ((∀ t ∈ Ioi (0 : ℝ), 0 < h t) ∧ ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ Real.log (h t))) := by
  rfl

/-- Characterization of `IsLogConvexOnIoiZero`. -/
@[simp, grind =]
theorem isLogConvexOnIoiZero_iff {h : ℝ → ℝ} :
    IsLogConvexOnIoiZero h ↔
      (∀ t ∈ Ioi (0 : ℝ), 0 < h t) ∧ ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ Real.log (h t)) := by
  exact Iff.rfl

/-- The weighted normalized area measure `σ dA` on the complex plane induced by a real-valued
weight `σ : ℂ → ℝ` via `Complex.diskAreaMeasure.withDensity`. -/
def diskWeightMeasure (σ : ℂ → ℝ) : Measure ℂ :=
  diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (σ z))

/-- Definitional unfolding of `diskWeightMeasure`. -/
theorem diskWeightMeasure_def (σ : ℂ → ℝ) :
    diskWeightMeasure σ = diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (σ z)) := by
  rfl

/-- The constant weight `1` induces the unweighted normalized area measure `diskAreaMeasure`. -/
@[simp]
theorem diskWeightMeasure_one : diskWeightMeasure (fun _ : ℂ ↦ (1 : ℝ)) = diskAreaMeasure := by
  simp [diskWeightMeasure_def]

/-- The zero weight induces the zero measure. -/
@[simp]
theorem diskWeightMeasure_zero : diskWeightMeasure (fun _ : ℂ ↦ (0 : ℝ)) = 0 := by
  simp [diskWeightMeasure_def]

/-- A kernel `K : ℂ → ℂ → ℂ` is the reproducing kernel of a radial logarithmically subharmonic
weighted Bergman space on the open unit disc if there exists a radial logarithmically subharmonic
weight `ω` on `Metric.ball (0 : ℂ) 1` such that `diskWeightMeasure ω` satisfies
`Complex.IsBergmanRKHS` and its Bergman kernel agrees with `K` on the disc. -/
def IsRadialLogSubharmonicBergmanKernel (K : ℂ → ℂ → ℂ) : Prop :=
  ∃ ω : ℂ → ℝ,
    IsLogSubharmonicOn ω (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ)) ∧
    IsBergmanRKHS (diskWeightMeasure ω) ∧
    ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      measureBergmanKernel (diskWeightMeasure ω) z w = K z w

/-- Definitional unfolding of `IsRadialLogSubharmonicBergmanKernel`. -/
theorem isRadialLogSubharmonicBergmanKernel_def (K : ℂ → ℂ → ℂ) :
    IsRadialLogSubharmonicBergmanKernel K =
      (∃ ω : ℂ → ℝ,
        IsLogSubharmonicOn ω (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ)) ∧
        IsBergmanRKHS (diskWeightMeasure ω) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
          measureBergmanKernel (diskWeightMeasure ω) z w = K z w) := by
  rfl

/-- Characterization of `IsRadialLogSubharmonicBergmanKernel`. -/
@[simp, grind =]
theorem isRadialLogSubharmonicBergmanKernel_iff {K : ℂ → ℂ → ℂ} :
    IsRadialLogSubharmonicBergmanKernel K ↔
      ∃ ω : ℂ → ℝ,
        IsLogSubharmonicOn ω (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ)) ∧
        IsBergmanRKHS (diskWeightMeasure ω) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
          measureBergmanKernel (diskWeightMeasure ω) z w = K z w := by
  exact Iff.rfl

/-- Every radial logarithmically subharmonic Bergman kernel is a Bergman kernel. -/
theorem IsRadialLogSubharmonicBergmanKernel.isBergmanKernel {K : ℂ → ℂ → ℂ}
    (hK : IsRadialLogSubharmonicBergmanKernel K) : IsBergmanKernel K := by
  obtain ⟨ω, _, _, hrkhs, hker⟩ := isRadialLogSubharmonicBergmanKernel_iff.mp hK
  exact isBergmanKernel_iff K |>.mpr ⟨diskWeightMeasure ω, hrkhs, hker⟩

/-! ### RKHS Equivalence for Radial Logarithmically Subharmonic Weights -/

private lemma mapsTo_ofReal_Ioo_ball :
    MapsTo (fun r : ℝ ↦ (r : ℂ)) (Ioo (0 : ℝ) 1) (ball (0 : ℂ) 1) := fun r hr ↦ by
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]
  exact hr.2

private lemma integrableOn_radial_of_mul_integrableOn {ω : ℂ → ℝ}
    (hω : IsLogSubharmonicOn ω (ball (0 : ℂ) 1))
    (hint : IntegrableOn (fun r : ℝ ↦ r * ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (fun r : ℝ ↦ ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume := by
  obtain ⟨r₀, hr₀, B, hB⟩ := exists_bddAbove_near_zero_of_isLogSubharmonicOn hω
  have hsplit : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) r₀ ∪ Ico r₀ 1 :=
    (Ioo_union_Ico_eq_Ioo hr₀.1 hr₀.2.le).symm
  have hmeas_all : AEStronglyMeasurable (fun r : ℝ ↦ ω (r : ℂ))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hω.radial_aestronglyMeasurable measurableSet_Ioo mapsTo_ofReal_Ioo_ball volume
  have hsub1 : Ioo (0 : ℝ) r₀ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hr₀.2.le
  have hsub2 : Ico r₀ 1 ⊆ Ioo (0 : ℝ) 1 := Ico_subset_Ioo_left hr₀.1
  have hint1 : IntegrableOn (fun r : ℝ ↦ ω (r : ℂ)) (Ioo (0 : ℝ) r₀) volume := by
    refine Integrable.mono' (integrableOn_const (C := max B 0) measure_Ioo_lt_top.ne)
      (hmeas_all.mono_measure (Measure.restrict_mono hsub1 le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hmem_r₀ : (r : ℂ) ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
    have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := mapsTo_ofReal_Ioo_ball (hsub1 hr)
    rw [Real.norm_of_nonneg (hω.nonneg hmem)]
    exact (hB _ hmem_r₀).trans (le_max_left B 0)
  have hint2 : IntegrableOn (fun r : ℝ ↦ ω (r : ℂ)) (Ico r₀ 1) volume := by
    refine Integrable.mono' ((hint.mono_set hsub2).const_mul r₀⁻¹)
      (hmeas_all.mono_measure (Measure.restrict_mono hsub2 le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := mapsTo_ofReal_Ioo_ball (hsub2 hr)
    have hnonneg : 0 ≤ ω (r : ℂ) := hω.nonneg hmem
    have hr_pos : 0 < r := hr₀.1.trans_le hr.1
    rw [Real.norm_of_nonneg hnonneg]
    calc
      ω (r : ℂ) = r⁻¹ * (r * ω (r : ℂ)) := by field_simp [hr_pos.ne']
      _ ≤ r₀⁻¹ * (r * ω (r : ℂ)) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hr₀.1 hr.1) (mul_nonneg hr_pos.le hnonneg)
  rw [hsplit]
  exact hint1.union hint2

private lemma diskWeightMeasure_univ_eq {ω : ℂ → ℝ}
    (hω : IsLogSubharmonicOn ω (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ)) :
    diskWeightMeasure ω univ = 2 * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * ω (r : ℂ)) := by
  rw [diskWeightMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hind_eq : (∫⁻ z, ENNReal.ofReal (ω z) ∂diskAreaMeasure) =
      ∫⁻ z, ENNReal.ofReal ((ball (0 : ℂ) 1).indicator ω z) ∂diskAreaMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [indicator_of_mem hz]
  have hmeas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((ball (0 : ℂ) 1).indicator ω z)) :=
    ENNReal.measurable_ofReal.comp (hω.measurable_indicator isOpen_ball.measurableSet)
  rw [hind_eq, lintegral_diskAreaMeasure_eq_polar _ hmeas]
  have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal r *
          (∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ((ball (0 : ℂ) 1).indicator ω (circleMap 0 r θ))) =
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * ω (r : ℂ)) := fun r hr ↦ by
    have hconst : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ((ball (0 : ℂ) 1).indicator ω (circleMap 0 r θ))) =
        ENNReal.ofReal (ω (r : ℂ)) * ENNReal.ofReal (2 * Real.pi) := by
      have hcongr : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((ball (0 : ℂ) 1).indicator ω (circleMap 0 r θ))) =
          ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (ω (r : ℂ)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
        have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, hnorm]; exact hr.2
        rw [indicator_of_mem hmem, hrad _ hmem, hnorm]
      rw [hcongr, setLIntegral_const, Real.volume_Ioo]
      ring_nf
    rw [hconst, ← mul_assoc, ← ENNReal.ofReal_mul hr.1.le, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  have hpi : Real.pi⁻¹ * (2 * Real.pi) = 2 := by field_simp [Real.pi_ne_zero]
  rw [hpi, ENNReal.ofReal_ofNat]

/-- A radial logarithmically subharmonic function `ω` on `Metric.ball (0 : ℂ) 1` defines a Bergman
reproducing kernel Hilbert space `Complex.IsBergmanRKHS (diskWeightMeasure ω)` if and only if
`r ↦ r * ω r` is integrable on `(0, 1)` and `ω` is not identically zero on the disc. -/
theorem isBergmanRKHS_diskWeightMeasure_iff_of_radial_isLogSubharmonicOn
    {ω : ℂ → ℝ} (hω : IsLogSubharmonicOn ω (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ)) :
    IsBergmanRKHS (diskWeightMeasure ω) ↔
      IntegrableOn (fun r : ℝ ↦ r * ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume ∧
        ∃ z₀ ∈ ball (0 : ℂ) 1, ω z₀ ≠ 0 := by
  constructor
  · intro hrkhs
    have hfin : IsFiniteMeasure (diskWeightMeasure ω) := hrkhs.isFiniteMeasure
    refine ⟨?_, ?_⟩
    · have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r * ω (r : ℂ))
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        continuous_id.aestronglyMeasurable.mul
          (hω.radial_aestronglyMeasurable measurableSet_Ioo mapsTo_ofReal_Ioo_ball volume)
      refine ⟨hmeas, ?_⟩
      have htop : diskWeightMeasure ω univ < ⊤ := measure_lt_top _ _
      rw [diskWeightMeasure_univ_eq hω hrad] at htop
      have hlin_lt : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * ω (r : ℂ))) < ⊤ := by
        by_contra hnot
        have heq : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * ω (r : ℂ))) = ⊤ :=
          top_le_iff.mp (le_of_not_gt hnot)
        rw [heq, ENNReal.mul_top (by norm_num)] at htop
        exact lt_irrefl ⊤ htop
      have hcongr : (∫⁻ r in Ioo (0 : ℝ) 1, ‖r * ω (r : ℂ)‖ₑ) =
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r * ω (r : ℂ)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := mapsTo_ofReal_Ioo_ball hr
        rw [Real.eNorm_eq_ofReal (mul_nonneg hr.1.le (hω.nonneg hmem))]
      rw [hasFiniteIntegral_iff_eNorm, hcongr]
      exact hlin_lt
    · by_contra hzero
      push Not at hzero
      have hμ0 : diskWeightMeasure ω = 0 := by
        rw [diskWeightMeasure_def]
        have hae : (fun z : ℂ ↦ ENNReal.ofReal (ω z)) =ᵐ[diskAreaMeasure] 0 := by
          filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
          simp [hzero z hz]
        rw [withDensity_congr_ae hae, withDensity_zero]
      have hint0 : ∀ g : ℂ → ℝ, ∫ z, g z ∂(diskWeightMeasure ω) = 0 := fun g ↦ by
        rw [hμ0, integral_zero_measure]
      let f : MeasureBergmanSpace (diskWeightMeasure ω) :=
        MeasureBergmanSpace.monomial (diskWeightMeasure ω) 0
      have hnorm : ‖f‖ = 0 := by
        have hsq : ‖f‖ ^ 2 = 0 := by
          rw [MeasureBergmanSpace.norm_sq_eq_integral, hint0]
        exact sq_eq_zero_iff.mp hsq
      obtain ⟨C, _, hC⟩ :=
        MeasureBergmanSpace.exists_norm_eval_le (μ := diskWeightMeasure ω) 0 (by simp)
      have hle : ‖f 0‖ ≤ 0 := by
        have := hC f
        rwa [hnorm, mul_zero] at this
      have hval : ‖f 0‖ = 1 := by
        simp [f, MeasureBergmanSpace.monomial_apply_of_mem]
      linarith
  · rintro ⟨hint, hne⟩
    exact isBergmanRKHS_of_radial_withDensity (fun _ hz ↦ hω.nonneg hz) hrad
      (hω.measurable_indicator isOpen_ball.measurableSet)
      (integrableOn_radial_of_mul_integrableOn hω hint)
      (pos_of_radial_isLogSubharmonicOn hω hrad hne)

/-- Power-series expansion of the Bergman kernel for a non-vanishing integrable radial
logarithmically subharmonic weight `ω` on the open unit disc. -/
theorem hasSum_measureBergmanKernel_diskWeightMeasure_of_radial_isLogSubharmonicOn
    {ω : ℂ → ℝ} (hω : IsLogSubharmonicOn ω (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ))
    (hint : IntegrableOn (fun r : ℝ ↦ r * ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume)
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, ω z₀ ≠ 0)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        ((2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * ω (r : ℂ))⁻¹ : ℂ) * (z * star w) ^ n)
      (measureBergmanKernel (diskWeightMeasure ω) z w) :=
  hasSum_measureBergmanKernel_radial_withDensity (fun _ hz' ↦ hω.nonneg hz') hrad
    (hω.measurable_indicator isOpen_ball.measurableSet)
    (integrableOn_radial_of_mul_integrableOn hω hint)
    (pos_of_radial_isLogSubharmonicOn hω hrad hne) hz hw

/-- If a non-vanishing integrable radial logarithmically subharmonic weight `ω` has Bergman kernel
equal to `shimorinKernel ν` on the disc, then its odd radial moments are reciprocal to the
harmonic Bernstein transform of `ν`. -/
theorem harmonicBernsteinTransform_mul_two_mul_integral_pow_odd_eq_one
    (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {ω : ℂ → ℝ} (hω : IsLogSubharmonicOn ω (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ))
    (hint : IntegrableOn (fun r : ℝ ↦ r * ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume)
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, ω z₀ ≠ 0)
    (hker : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      measureBergmanKernel (diskWeightMeasure ω) z w = shimorinKernel ν z w)
    (n : ℕ) :
    harmonicBernsteinTransform ν ((n : ℝ) + 1) *
        (2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * ω (r : ℂ)) = 1 := by
  have hrkhs : IsBergmanRKHS (diskWeightMeasure ω) :=
    (isBergmanRKHS_diskWeightMeasure_iff_of_radial_isLogSubharmonicOn hω hrad).mpr ⟨hint, hne⟩
  let c₁ : ℕ → ℝ := fun k ↦ harmonicBernsteinTransform ν ((k : ℝ) + 1)
  let c₂ : ℕ → ℝ := fun k ↦ (2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * k + 1) * ω (r : ℂ))⁻¹
  have hsum₁ : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (c₁ k : ℂ) * (z * star w) ^ k)
        (measureBergmanKernel (diskWeightMeasure ω) z w) := fun z hz w hw ↦ by
    rw [hker z hz w hw]
    exact hasSum_shimorinKernel ν hz hw
  have hsum₂ : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (c₂ k : ℂ) * (z * star w) ^ k)
        (measureBergmanKernel (diskWeightMeasure ω) z w) := fun z hz w hw ↦ by
    refine (hasSum_measureBergmanKernel_diskWeightMeasure_of_radial_isLogSubharmonicOn
      hω hrad hint hne hz hw).congr_fun fun k ↦ ?_
    simp [c₂]
  have hId₁ := integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum hsum₁ n
  have hId₂ := integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum hsum₂ n
  have hI_ne : (∫ w : ℂ, ‖w‖ ^ (2 * n) ∂(diskWeightMeasure ω)) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hId₁
    exact zero_ne_one hId₁
  have hc_eq : c₁ n = c₂ n := mul_right_cancel₀ hI_ne (hId₁.trans hId₂.symm)
  have hc₁_ne : c₁ n ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hId₁
    exact zero_ne_one hId₁
  have hmom_ne : 2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * ω (r : ℂ) ≠ 0 := fun h0 ↦ by
    apply hc₁_ne
    rw [hc_eq]
    dsimp only [c₂]
    rw [h0, inv_zero]
  rw [show harmonicBernsteinTransform ν ((n : ℝ) + 1) = c₁ n from rfl, hc_eq]
  exact inv_mul_cancel₀ hmom_ne

/-! ### Change of Variables `r = exp (-t / 2)` -/

private lemma image_exp_neg_half_Ioi :
    (fun t : ℝ ↦ Real.exp (-t / 2)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    linarith [mem_Ioi.mp ht]
  · rintro ⟨hr0, hr1⟩
    refine ⟨-2 * Real.log r, mem_Ioi.mpr ?_, ?_⟩
    · have hlog : Real.log r < 0 := Real.log_neg hr0 hr1
      linarith
    · dsimp only
      have harg : -(-2 * Real.log r) / 2 = Real.log r := by ring
      rw [harg, Real.exp_log hr0]

private lemma injOn_exp_neg_half_Ioi :
    InjOn (fun t : ℝ ↦ Real.exp (-t / 2)) (Ioi (0 : ℝ)) := fun x _ y _ hxy ↦ by
  have h := Real.exp_injective hxy
  linarith

private lemma hasDerivWithinAt_exp_neg_half (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u / 2))
      (Real.exp (-t / 2) * (-(1 / 2 : ℝ))) (Ioi (0 : ℝ)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -u / 2) (-(1 / 2 : ℝ)) t := by
    simpa [neg_div] using (hasDerivAt_id t).neg.div_const 2
  exact ((Real.hasDerivAt_exp (-t / 2)).comp t hlin).hasDerivWithinAt

private lemma abs_deriv_exp_neg_half (t : ℝ) :
    |Real.exp (-t / 2) * (-(1 / 2 : ℝ))| = (1 / 2 : ℝ) * Real.exp (-t / 2) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    mul_comm]

/-- Change of variables `r = exp (-t / 2)` for Lebesgue integrability on `(0, 1)`. -/
theorem integrableOn_Ioo_iff_exp_neg_half (g : ℝ → ℝ) :
    IntegrableOn g (Ioo (0 : ℝ) 1) volume ↔
      IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t / 2) * g (Real.exp (-t / 2)))
        (Ioi (0 : ℝ)) volume := by
  rw [← image_exp_neg_half_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_exp_neg_half t) injOn_exp_neg_half_Ioi g]
  simp only [abs_deriv_exp_neg_half, smul_eq_mul]

/-- Change of variables `r = exp (-t / 2)` for the Bochner integral on `(0, 1)`. -/
theorem integral_Ioo_eq_integral_Ioi_exp_neg_half (g : ℝ → ℝ) :
    ∫ r in Ioo (0 : ℝ) 1, g r =
      ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * Real.exp (-t / 2) * g (Real.exp (-t / 2)) := by
  rw [← image_exp_neg_half_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_exp_neg_half t) injOn_exp_neg_half_Ioi g]
  simp only [abs_deriv_exp_neg_half, smul_eq_mul]

private lemma exp_neg_half_mul_pow_odd (n : ℕ) (t : ℝ) :
    Real.exp (-t / 2) * Real.exp (-t / 2) ^ (2 * n + 1) =
      Real.exp (-(n : ℝ) * t) * Real.exp (-t) := by
  rw [← pow_succ', ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Odd radial moments of `ω` equal Laplace moments of `t ↦ exp (-t) * ω (exp (-t / 2))`. -/
theorem two_mul_integral_pow_odd_eq_laplace (ω : ℂ → ℝ) (n : ℕ) :
    2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * ω (r : ℂ) =
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-(n : ℝ) * t) * (Real.exp (-t) * ω ((Real.exp (-t / 2) : ℝ) : ℂ)) := by
  rw [integral_Ioo_eq_integral_Ioi_exp_neg_half, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  calc
    2 * ((1 / 2 : ℝ) * Real.exp (-t / 2) *
        (Real.exp (-t / 2) ^ (2 * n + 1) * ω ((Real.exp (-t / 2) : ℝ) : ℂ)))
      = (Real.exp (-t / 2) * Real.exp (-t / 2) ^ (2 * n + 1)) *
          ω ((Real.exp (-t / 2) : ℝ) : ℂ) := by ring
    _ = (Real.exp (-(n : ℝ) * t) * Real.exp (-t)) * ω ((Real.exp (-t / 2) : ℝ) : ℂ) := by
        rw [exp_neg_half_mul_pow_odd]
    _ = Real.exp (-(n : ℝ) * t) * (Real.exp (-t) * ω ((Real.exp (-t / 2) : ℝ) : ℂ)) := by
        ring

/-- Integrability of `r ↦ r * ω r` on `(0, 1)` is equivalent to integrability of
`t ↦ exp (-t) * ω (exp (-t / 2))` on `(0, ∞)`. -/
theorem integrableOn_mul_radial_iff_Ioi (ω : ℂ → ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume ↔
      IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * ω ((Real.exp (-t / 2) : ℝ) : ℂ))
        (Ioi (0 : ℝ)) volume := by
  rw [integrableOn_Ioo_iff_exp_neg_half]
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t / 2) *
        (Real.exp (-t / 2) * ω ((Real.exp (-t / 2) : ℝ) : ℂ))) =
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (-t) * ω ((Real.exp (-t / 2) : ℝ) : ℂ))) := by
    funext t
    have hexp : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (1 / 2 : ℝ) * Real.exp (-t / 2) *
          (Real.exp (-t / 2) * ω ((Real.exp (-t / 2) : ℝ) : ℂ))
        = (1 / 2 : ℝ) * ((Real.exp (-t / 2) * Real.exp (-t / 2)) *
            ω ((Real.exp (-t / 2) : ℝ) : ℂ)) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (-t) * ω ((Real.exp (-t / 2) : ℝ) : ℂ)) := by rw [hexp]
  rw [hfun]
  exact integrable_const_mul_iff (by norm_num : (1 / 2 : ℝ) ≠ 0).isUnit _

private lemma exp_neg_mul_radialLogConvexWeightExt (h : ℝ → ℝ) (t : ℝ) :
    Real.exp (-t) * radialLogConvexWeightExt h ((Real.exp (-t / 2) : ℝ) : ℂ) = h t := by
  have hpos : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hne : ((Real.exp (-t / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [radialLogConvexWeightExt_of_ne h hne, radialLogConvexWeight_apply,
    Complex.norm_of_nonneg hpos.le, Real.log_exp]
  have harg : -2 * (-t / 2) = t := by ring
  have hsq : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [harg, hsq, mul_div_cancel₀ _ (Real.exp_ne_zero _)]

/-- Odd radial moments of `radialLogConvexWeightExt h` equal the Laplace moments of `h`. -/
theorem two_mul_integral_pow_odd_radialLogConvexWeightExt (h : ℝ → ℝ) (n : ℕ) :
    2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * radialLogConvexWeightExt h (r : ℂ) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t := by
  rw [two_mul_integral_pow_odd_eq_laplace]
  simp_rw [exp_neg_mul_radialLogConvexWeightExt]

/-- Radial area integrability of `radialLogConvexWeightExt h` is equivalent to integrability of
`h` on `(0, ∞)`. -/
theorem integrableOn_mul_radialLogConvexWeightExt_iff (h : ℝ → ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * radialLogConvexWeightExt h (r : ℂ)) (Ioo (0 : ℝ) 1) volume ↔
      IntegrableOn h (Ioi (0 : ℝ)) volume := by
  rw [integrableOn_mul_radial_iff_Ioi]
  simp_rw [exp_neg_mul_radialLogConvexWeightExt]

/-! ### Main Characterization Theorems -/

/-- If a finite positive Borel measure `ν` on `[0, 1]` has harmonic Bernstein moments reciprocal
to the Laplace moments of a positive function `h` on `(0, ∞)`, then `ν` automatically satisfies
the Peláez–Rättyä–Wick divergence condition. -/
theorem isPelaezRattyaWick_of_exists_laplace_reciprocal
    (ν : Measure unitInterval) [IsFiniteMeasure ν] {h : ℝ → ℝ}
    (hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t)
    (hmom : ∀ n : ℕ,
      harmonicBernsteinTransform ν ((n : ℝ) + 1) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t) = 1) :
    IsPelaezRattyaWick ν := by
  have h0 : harmonicBernsteinTransform ν 1 * (∫ t in Ioi (0 : ℝ), h t) = 1 := by
    simpa using hmom 0
  have hint_ne : (∫ t in Ioi (0 : ℝ), h t) ≠ 0 := fun hz ↦ by
    rw [hz, mul_zero] at h0
    exact zero_ne_one h0
  have hh_int : IntegrableOn h (Ioi (0 : ℝ)) volume := by
    by_contra hnot
    exact hint_ne (integral_undef hnot)
  have hν_ne : ν ≠ 0 := by
    intro hν0
    rw [hν0, harmonicBernsteinTransform_zero_measure, zero_mul] at h0
    exact zero_ne_one h0
  have htend_zero :
      Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t)
        atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ h t)
      (F := fun (n : ℕ) (t : ℝ) ↦ Real.exp (-(n : ℝ) * t) * h t)
      (f := fun _ : ℝ ↦ (0 : ℝ))
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun n ↦ (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hh_int.aestronglyMeasurable)
      hh_int
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        have hnonneg : 0 ≤ Real.exp (-(n : ℝ) * t) * h t :=
          mul_nonneg (Real.exp_nonneg _) (hh_pos t ht).le
        rw [Real.norm_of_nonneg hnonneg]
        have hexp_le : Real.exp (-(n : ℝ) * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        nlinarith [hh_pos t ht])
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        have hmul : Tendsto (fun n : ℕ ↦ -((n : ℝ) * t)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const ht_pos)
        have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * t))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hmul
        have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * t)) atTop (𝓝 0) :=
          hexp1.congr fun n ↦ by rw [neg_mul]
        simpa using hexp.mul_const (h t))
    simpa using hlim
  have hpos_int : ∀ n : ℕ, 0 < ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t := fun n ↦ by
    have hfn : 0 < harmonicBernsteinTransform ν ((n : ℝ) + 1) :=
      harmonicBernsteinTransform_pos ν hν_ne (by positivity)
    have hprod := hmom n
    by_contra hle
    push Not at hle
    have : harmonicBernsteinTransform ν ((n : ℝ) + 1) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfn.le hle
    linarith
  have htend_within :
      Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t)
        atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_zero
      (Eventually.of_forall hpos_int)
  have htend_inv :
      Tendsto (fun n : ℕ ↦ (∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t)⁻¹)
        atTop atTop :=
    htend_within.inv_tendsto_nhdsGT_zero
  rw [isPelaezRattyaWick_iff_tendsto_harmonicBernsteinTransform]
  refine htend_inv.congr fun n ↦ ?_
  exact (eq_inv_of_mul_eq_one_left (hmom n)).symm

private lemma isBergmanRKHS_diskWeightMeasure_of_kernel_eq_shimorinKernel
    (ν : Measure unitInterval) [IsFiniteMeasure ν] (hν : IsPelaezRattyaWick ν) {ω : ℂ → ℝ}
    (hker : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      measureBergmanKernel (diskWeightMeasure ω) z w = shimorinKernel ν z w) :
    IsBergmanRKHS (diskWeightMeasure ω) := by
  by_contra hnot
  have h0 := hker 0 (by simp) 0 (by simp)
  rw [measureBergmanKernel_of_not_isBergmanRKHS hnot, shimorinKernel_zero_left] at h0
  exact hν.measure_univ_pos.ne' (Complex.ofReal_eq_zero.mp h0.symm)

private lemma measureBergmanKernel_diskWeightMeasure_eq_shimorinKernel_of_moments
    (ν : Measure unitInterval) [IsFiniteMeasure ν] {ω : ℂ → ℝ}
    (hω : IsLogSubharmonicOn ω (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ))
    (hint : IntegrableOn (fun r : ℝ ↦ r * ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume)
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, ω z₀ ≠ 0)
    (hmom : ∀ n : ℕ,
      harmonicBernsteinTransform ν ((n : ℝ) + 1) *
        (2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * ω (r : ℂ)) = 1)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    measureBergmanKernel (diskWeightMeasure ω) z w = shimorinKernel ν z w := by
  have hsum_ω := hasSum_measureBergmanKernel_diskWeightMeasure_of_radial_isLogSubharmonicOn
    hω hrad hint hne hz hw
  have hsum_ω' : HasSum
      (fun n : ℕ ↦ (harmonicBernsteinTransform ν ((n : ℝ) + 1) : ℂ) * (z * star w) ^ n)
      (measureBergmanKernel (diskWeightMeasure ω) z w) := by
    refine hsum_ω.congr_fun fun n ↦ ?_
    have hinv : (2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * ω (r : ℂ))⁻¹ =
        harmonicBernsteinTransform ν ((n : ℝ) + 1) :=
      (eq_inv_of_mul_eq_one_left (hmom n)).symm
    have hcast :
        ((2 : ℂ) * ((∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * ω (r : ℂ) : ℝ) : ℂ))⁻¹ =
          (harmonicBernsteinTransform ν ((n : ℝ) + 1) : ℂ) := by
      have := congrArg (fun x : ℝ ↦ (x : ℂ)) hinv
      simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using this
    rw [hcast]
  exact hsum_ω'.unique (hasSum_shimorinKernel ν hz hw)

/-- Characterization of when a Shimorin-type kernel `shimorinKernel ν` (with `ν` satisfying the
Peláez–Rättyä–Wick condition) is the Bergman kernel of an integrable radial logarithmically
subharmonic weight `ω` on the unit disc, in terms of a logarithmically convex Laplace profile
`h : (0, ∞) → (0, ∞)` with `sup_{t ≥ T} exp t * h t < ∞`. -/
theorem exists_radial_logSubharmonic_bergmanKernel_eq_shimorinKernel_iff
    (ν : Measure unitInterval) [IsFiniteMeasure ν] (hν : IsPelaezRattyaWick ν) :
    (∃ ω : ℂ → ℝ,
      IsLogSubharmonicOn ω (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ)) ∧
      IntegrableOn (fun r : ℝ ↦ r * ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        measureBergmanKernel (diskWeightMeasure ω) z w = shimorinKernel ν z w) ↔
    ∃ h : ℝ → ℝ,
      IsLogConvexOnIoiZero h ∧
      (∀ n : ℕ,
        harmonicBernsteinTransform ν ((n : ℝ) + 1) *
          (∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t) = 1) ∧
      ∃ T > (0 : ℝ), BddAbove ((fun t : ℝ ↦ Real.exp t * h t) '' Ici T) := by
  constructor
  · rintro ⟨ω, hω, hrad, hint, hker⟩
    have hrkhs := isBergmanRKHS_diskWeightMeasure_of_kernel_eq_shimorinKernel ν hν hker
    have hne : ∃ z₀ ∈ ball (0 : ℂ) 1, ω z₀ ≠ 0 :=
      ((isBergmanRKHS_diskWeightMeasure_iff_of_radial_isLogSubharmonicOn hω hrad).mp hrkhs).2
    let h : ℝ → ℝ := fun t ↦ Real.exp (-t) * ω ((Real.exp (-t / 2) : ℝ) : ℂ)
    refine ⟨h, ?_, ?_, ?_⟩
    · rw [isLogConvexOnIoiZero_iff]
      have hpos_r := pos_of_radial_isLogSubharmonicOn hω hrad hne
      have hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t := fun t ht ↦ by
        have hr_mem : Real.exp (-t / 2) ∈ Ioo (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp ht])⟩
        exact mul_pos (Real.exp_pos _) (hpos_r _ hr_mem)
      refine ⟨hh_pos, ?_⟩
      have hconv_ω := convexOn_log_radial_of_isLogSubharmonicOn hω hrad hne
      have hconv_sum := hconv_ω.add (concaveOn_id (convex_Ioi (0 : ℝ))).neg
      refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hlog_eq : ∀ u ∈ Ioi (0 : ℝ),
          Real.log (h u) = Real.log (ω ((Real.exp (-u / 2) : ℝ) : ℂ)) + (-u) := fun u hu ↦ by
        have hr_mem : Real.exp (-u / 2) ∈ Ioo (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hu])⟩
        dsimp only [h]
        rw [Real.log_mul (Real.exp_ne_zero _) (hpos_r _ hr_mem).ne', Real.log_exp, add_comm]
      have hcomb : a • x + b • y ∈ Ioi (0 : ℝ) := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
      dsimp only
      rw [hlog_eq _ hcomb, hlog_eq x hx, hlog_eq y hy]
      exact hconv_sum.2 hx hy ha hb hab
    · intro n
      rw [← two_mul_integral_pow_odd_eq_laplace ω n]
      exact harmonicBernsteinTransform_mul_two_mul_integral_pow_odd_eq_one
        ν hω hrad hint hne hker n
    · obtain ⟨r₀, hr₀, B, hB⟩ := exists_bddAbove_near_zero_of_isLogSubharmonicOn hω
      have hT_pos : 0 < -2 * Real.log r₀ + 1 := by
        linarith [Real.log_neg hr₀.1 hr₀.2]
      refine ⟨-2 * Real.log r₀ + 1, hT_pos, B, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hlt : -t / 2 < Real.log r₀ := by linarith [mem_Ici.mp ht]
      have hmem : ((Real.exp (-t / 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) r₀ := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg (Real.exp_nonneg _)]
        exact (Real.exp_lt_exp.mpr hlt).trans_eq (Real.exp_log hr₀.1)
      dsimp only
      have hcancel : Real.exp t * h t = ω ((Real.exp (-t / 2) : ℝ) : ℂ) := by
        dsimp only [h]
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hcancel]
      exact hB _ hmem
  · rintro ⟨h, hh, hmom, hbdd⟩
    obtain ⟨hh_pos, hh_conv⟩ := isLogConvexOnIoiZero_iff.mp hh
    let ω : ℂ → ℝ := radialLogConvexWeightExt h
    have hω : IsLogSubharmonicOn ω (ball (0 : ℂ) 1) :=
      isLogSubharmonicOn_radialLogConvexWeightExt (fun t ht ↦ hh_pos t ht) hh_conv hbdd
    have hrad : ∀ z ∈ ball (0 : ℂ) 1, ω z = ω (‖z‖ : ℂ) := fun z _ ↦
      radialLogConvexWeightExt_radial h z
    have hne : ∃ z₀ ∈ ball (0 : ℂ) 1, ω z₀ ≠ 0 := by
      refine ⟨((1 / 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]; norm_num
      · exact (radialLogConvexWeightExt_pos_of_mem_Ioo (fun t ht ↦ hh_pos t ht)
          (by constructor <;> norm_num)).ne'
    have hh_int : IntegrableOn h (Ioi (0 : ℝ)) volume := by
      have h0 : harmonicBernsteinTransform ν 1 * (∫ t in Ioi (0 : ℝ), h t) = 1 := by
        simpa using hmom 0
      by_contra hnot
      rw [integral_undef hnot, mul_zero] at h0
      exact zero_ne_one h0
    have hint : IntegrableOn (fun r : ℝ ↦ r * ω (r : ℂ)) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_mul_radialLogConvexWeightExt_iff h).mpr hh_int
    refine ⟨ω, hω, hrad, hint, fun z hz w hw ↦
      measureBergmanKernel_diskWeightMeasure_eq_shimorinKernel_of_moments
        ν hω hrad hint hne (fun n ↦ ?_) hz hw⟩
    rw [two_mul_integral_pow_odd_radialLogConvexWeightExt h n]
    exact hmom n

/-- Characterization of when a Shimorin-type kernel `shimorinKernel ν` (with `ν` satisfying the
Peláez–Rättyä–Wick condition) is the Bergman kernel of a radial logarithmically subharmonic
weighted Bergman space on the unit disc. -/
theorem isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff_of_prw
    (ν : Measure unitInterval) [IsFiniteMeasure ν] (hν : IsPelaezRattyaWick ν) :
    IsRadialLogSubharmonicBergmanKernel (shimorinKernel ν) ↔
      ∃ h : ℝ → ℝ,
        IsLogConvexOnIoiZero h ∧
        (∀ n : ℕ,
          harmonicBernsteinTransform ν ((n : ℝ) + 1) *
            (∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t) = 1) ∧
        ∃ T > (0 : ℝ), BddAbove ((fun t : ℝ ↦ Real.exp t * h t) '' Ici T) := by
  rw [← exists_radial_logSubharmonic_bergmanKernel_eq_shimorinKernel_iff ν hν,
    isRadialLogSubharmonicBergmanKernel_iff]
  exact ⟨fun ⟨ω, hω, hrad, hrkhs, hker⟩ ↦
      ⟨ω, hω, hrad,
        ((isBergmanRKHS_diskWeightMeasure_iff_of_radial_isLogSubharmonicOn hω hrad).mp hrkhs).1,
        hker⟩,
    fun ⟨ω, hω, hrad, _, hker⟩ ↦
      ⟨ω, hω, hrad, isBergmanRKHS_diskWeightMeasure_of_kernel_eq_shimorinKernel ν hν hker, hker⟩⟩

/-- Unconditional characterization of when a Shimorin-type kernel `shimorinKernel ν` for any
finite positive Borel measure `ν` on `[0, 1]` is the Bergman kernel of a radial logarithmically
subharmonic weighted Bergman space on the unit disc. -/
theorem isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff
    (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    IsRadialLogSubharmonicBergmanKernel (shimorinKernel ν) ↔
      ∃ h : ℝ → ℝ,
        IsLogConvexOnIoiZero h ∧
        (∀ n : ℕ,
          harmonicBernsteinTransform ν ((n : ℝ) + 1) *
            (∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t) = 1) ∧
        ∃ T > (0 : ℝ), BddAbove ((fun t : ℝ ↦ Real.exp t * h t) '' Ici T) := by
  constructor
  · intro hK
    have hν : IsPelaezRattyaWick ν :=
      (isBergmanKernel_shimorinKernel_iff ν).mp hK.isBergmanKernel
    exact (isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff_of_prw ν hν).mp hK
  · rintro ⟨h, hh, hmom, hbdd⟩
    have hν : IsPelaezRattyaWick ν :=
      isPelaezRattyaWick_of_exists_laplace_reciprocal ν (isLogConvexOnIoiZero_iff.mp hh).1 hmom
    exact (isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff_of_prw ν hν).mpr
      ⟨h, hh, hmom, hbdd⟩

/-! ### Non-Vacuity and Intended-Domain Witnesses -/

/-- The exponential profile `t ↦ exp (-t)` is logarithmically convex on `(0, ∞)`. -/
theorem isLogConvexOnIoiZero_exp_neg : IsLogConvexOnIoiZero (fun t : ℝ ↦ Real.exp (-t)) := by
  rw [isLogConvexOnIoiZero_iff]
  refine ⟨fun t _ ↦ Real.exp_pos _, ⟨convex_Ioi (0 : ℝ), fun x _ y _ a b _ _ _ ↦ ?_⟩⟩
  simp only [Real.log_exp, smul_eq_mul]
  linarith

/-- Non-vacuity witness (unweighted Bergman kernel): for `ν = Measure.dirac 1`, `shimorinKernel ν`
is the Bergman kernel of the constant radial log-subharmonic weight `1` (Laplace profile
`h(t) = exp (-t)`). -/
theorem isRadialLogSubharmonicBergmanKernel_shimorinKernel_dirac_one :
    IsRadialLogSubharmonicBergmanKernel (shimorinKernel (Measure.dirac (1 : unitInterval))) := by
  rw [isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff_of_prw
    (Measure.dirac (1 : unitInterval)) isPelaezRattyaWick_dirac_one]
  refine ⟨fun t : ℝ ↦ Real.exp (-t), isLogConvexOnIoiZero_exp_neg, ?_, ?_⟩
  · intro n
    rw [harmonicBernsteinTransform_dirac_one]
    have hexp : (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) * Real.exp (-t)) =
        (fun t : ℝ ↦ Real.exp (-((n : ℝ) + 1) * t)) := by
      funext t; rw [← Real.exp_add]; congr 1; ring
    have ha : -((n : ℝ) + 1) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hexp, integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  · refine ⟨1, zero_lt_one, 1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Direct kernel agreement for the unweighted Bergman kernel witness `ν = Measure.dirac 1`. -/
theorem measureBergmanKernel_diskWeightMeasure_one_eq_shimorinKernel_dirac_one
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    measureBergmanKernel (diskWeightMeasure (fun _ : ℂ ↦ (1 : ℝ))) z w =
      shimorinKernel (Measure.dirac (1 : unitInterval)) z w := by
  rw [diskWeightMeasure_one, measureBergmanKernel_diskAreaMeasure hz hw, shimorinKernel_dirac_one]

/-- The scaled exponential profile `t ↦ 2 * exp (-2 * t)` is logarithmically convex on
`(0, ∞)`. -/
theorem isLogConvexOnIoiZero_two_mul_exp_neg_two :
    IsLogConvexOnIoiZero (fun t : ℝ ↦ 2 * Real.exp (-2 * t)) := by
  rw [isLogConvexOnIoiZero_iff]
  refine ⟨fun t _ ↦ mul_pos two_pos (Real.exp_pos _),
    ⟨convex_Ioi (0 : ℝ), fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
  dsimp only
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _),
    Real.log_mul two_ne_zero (Real.exp_ne_zero _),
    Real.log_mul two_ne_zero (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp, Real.log_exp]
  simp only [smul_eq_mul]
  have hcomb : a * Real.log 2 + b * Real.log 2 = Real.log 2 := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma radialLogConvexWeightExt_two_mul_exp_neg_two :
    radialLogConvexWeightExt (fun t : ℝ ↦ 2 * Real.exp (-2 * t)) =
      fun z : ℂ ↦ 2 * ‖z‖ ^ 2 := by
  have hne_eq : ∀ z : ℂ, z ≠ 0 →
      radialLogConvexWeight (fun t : ℝ ↦ 2 * Real.exp (-2 * t)) z = 2 * ‖z‖ ^ 2 := fun z hz ↦ by
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [radialLogConvexWeight_apply]
    have harg : -2 * (-2 * Real.log ‖z‖) = ((4 : ℕ) : ℝ) * Real.log ‖z‖ := by
      push_cast; ring
    rw [harg, Real.exp_nat_mul, Real.exp_log hnorm_pos]
    field_simp [hnorm_pos.ne']
  funext z
  by_cases hz : z = 0
  · subst hz
    rw [radialLogConvexWeightExt_zero, norm_zero, sq, mul_zero, mul_zero]
    have hcont : Continuous (fun w : ℂ ↦ 2 * ‖w‖ ^ 2) :=
      continuous_const.mul (continuous_norm.pow 2)
    have htend : Tendsto (fun w : ℂ ↦ 2 * ‖w‖ ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
      have h0 : (2 : ℝ) * ‖(0 : ℂ)‖ ^ 2 = 0 := by simp
      simpa only [h0] using
        (hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend_w : Tendsto (radialLogConvexWeight (fun t : ℝ ↦ 2 * Real.exp (-2 * t)))
        (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) :=
      htend.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun w hw ↦ (hne_eq w hw).symm)
    exact htend_w.limsup_eq
  · rw [radialLogConvexWeightExt_of_ne _ hz, hne_eq z hz]

private lemma harmonicBernsteinTransform_half_dirac_zero_add_dirac_one (s : ℝ) (hs : 0 ≤ s) :
    harmonicBernsteinTransform
        ((1 / 2 : ℝ≥0) • Measure.dirac (0 : unitInterval) +
          (1 / 2 : ℝ≥0) • Measure.dirac (1 : unitInterval)) s =
      (1 + s) / 2 := by
  have hint0 : Integrable (fun t : unitInterval ↦ harmonicBernsteinKernel s (t : ℝ))
      ((1 / 2 : ℝ≥0) • Measure.dirac (0 : unitInterval)) :=
    integrable_harmonicBernsteinKernel _ hs
  have hint1 : Integrable (fun t : unitInterval ↦ harmonicBernsteinKernel s (t : ℝ))
      ((1 / 2 : ℝ≥0) • Measure.dirac (1 : unitInterval)) :=
    integrable_harmonicBernsteinKernel _ hs
  rw [harmonicBernsteinTransform_def, integral_add_measure hint0 hint1,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac]
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [h0, h1, harmonicBernsteinKernel_zero_right, harmonicBernsteinKernel_one_right]
  simp only [NNReal.smul_def, smul_eq_mul]
  norm_num
  ring

/-- Non-vacuity witness with genuine origin singularity (`ω(0) = 0`, `log ω(0) = -∞`):
the two-point mixture `ν = (1/2) • δ₀ + (1/2) • δ₁` satisfies the Peláez–Rättyä–Wick condition,
and its Shimorin-type kernel is the Bergman kernel of the radial logarithmically subharmonic
weight `ω(z) = 2 * ‖z‖ ^ 2` (Laplace profile `h(t) = 2 * exp (-2 * t)`). -/
theorem isRadialLogSubharmonicBergmanKernel_shimorinKernel_half_dirac_zero_add_dirac_one :
    let ν : Measure unitInterval :=
      (1 / 2 : ℝ≥0) • Measure.dirac (0 : unitInterval) +
        (1 / 2 : ℝ≥0) • Measure.dirac (1 : unitInterval)
    IsPelaezRattyaWick ν ∧
      IsLogSubharmonicOn (fun z : ℂ ↦ 2 * ‖z‖ ^ 2) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        measureBergmanKernel (diskWeightMeasure (fun z : ℂ ↦ 2 * ‖z‖ ^ 2)) z w =
          shimorinKernel ν z w) ∧
      IsRadialLogSubharmonicBergmanKernel (shimorinKernel ν) := by
  let ν : Measure unitInterval :=
    (1 / 2 : ℝ≥0) • Measure.dirac (0 : unitInterval) +
      (1 / 2 : ℝ≥0) • Measure.dirac (1 : unitInterval)
  let h : ℝ → ℝ := fun t ↦ 2 * Real.exp (-2 * t)
  have hh : IsLogConvexOnIoiZero h := isLogConvexOnIoiZero_two_mul_exp_neg_two
  have hmom : ∀ n : ℕ,
      harmonicBernsteinTransform ν ((n : ℝ) + 1) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t) = 1 := fun n ↦ by
    rw [harmonicBernsteinTransform_half_dirac_zero_add_dirac_one ((n : ℝ) + 1) (by positivity)]
    have hexp : (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) * h t) =
        (fun t : ℝ ↦ 2 * Real.exp (-((n : ℝ) + 2) * t)) := by
      funext t
      dsimp only [h]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have ha : -((n : ℝ) + 2) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hexp, integral_const_mul, integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hbdd : ∃ T > (0 : ℝ), BddAbove ((fun t : ℝ ↦ Real.exp t * h t) '' Ici T) := by
    refine ⟨1, zero_lt_one, 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [h]
    have hsimp : Real.exp t * (2 * Real.exp (-2 * t)) = 2 * Real.exp (-t) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hsimp]
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith [mem_Ici.mp ht])]
  have hν : IsPelaezRattyaWick ν :=
    isPelaezRattyaWick_of_exists_laplace_reciprocal ν (isLogConvexOnIoiZero_iff.mp hh).1 hmom
  have hω_sub : IsLogSubharmonicOn (fun z : ℂ ↦ 2 * ‖z‖ ^ 2) (ball (0 : ℂ) 1) := by
    rw [← radialLogConvexWeightExt_two_mul_exp_neg_two]
    exact isLogSubharmonicOn_radialLogConvexWeightExt
      (fun t ht ↦ (isLogConvexOnIoiZero_iff.mp hh).1 t ht)
      (isLogConvexOnIoiZero_iff.mp hh).2 hbdd
  have hrad : ∀ z ∈ ball (0 : ℂ) 1, (2 : ℝ) * ‖z‖ ^ 2 = 2 * ‖((‖z‖ : ℝ) : ℂ)‖ ^ 2 := fun z _ ↦ by
    rw [Complex.norm_of_nonneg (norm_nonneg z)]
  have hint : IntegrableOn (fun r : ℝ ↦ r * (2 * ‖(r : ℂ)‖ ^ 2)) (Ioo (0 : ℝ) 1) volume :=
    ((continuous_id.mul (continuous_const.mul
      ((Complex.continuous_ofReal.norm).pow 2))).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hne : ∃ z₀ ∈ ball (0 : ℂ) 1, (2 : ℝ) * ‖z₀‖ ^ 2 ≠ 0 := by
    refine ⟨((1 / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]; norm_num
    · rw [Complex.norm_of_nonneg (by positivity)]; norm_num
  have hker : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      measureBergmanKernel (diskWeightMeasure (fun z : ℂ ↦ 2 * ‖z‖ ^ 2)) z w =
        shimorinKernel ν z w := fun z hz w hw ↦
    measureBergmanKernel_diskWeightMeasure_eq_shimorinKernel_of_moments
      ν hω_sub hrad hint hne (fun n ↦ by
        rw [show (2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * (2 * ‖(r : ℂ)‖ ^ 2)) =
            ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * h t by
          rw [← two_mul_integral_pow_odd_radialLogConvexWeightExt h n,
            radialLogConvexWeightExt_two_mul_exp_neg_two]]
        exact hmom n) hz hw
  have hrkhs : IsBergmanRKHS (diskWeightMeasure (fun z : ℂ ↦ 2 * ‖z‖ ^ 2)) :=
    (isBergmanRKHS_diskWeightMeasure_iff_of_radial_isLogSubharmonicOn hω_sub hrad).mpr ⟨hint, hne⟩
  exact ⟨hν, hω_sub, hker,
    isRadialLogSubharmonicBergmanKernel_iff.mpr ⟨_, hω_sub, hrad, hrkhs, hker⟩⟩

/-- Negative witness (Szegő kernel): for `ν = Measure.dirac 0`, `shimorinKernel ν` is not the
Bergman kernel of any radial logarithmically subharmonic weighted Bergman space on the disc. -/
theorem not_isRadialLogSubharmonicBergmanKernel_shimorinKernel_dirac_zero :
    ¬ IsRadialLogSubharmonicBergmanKernel
        (shimorinKernel (Measure.dirac (0 : unitInterval))) := fun hK ↦
  not_isBergmanKernel_shimorinKernel_dirac_zero hK.isBergmanKernel

end Papers.arxiv_2604_10464

end
