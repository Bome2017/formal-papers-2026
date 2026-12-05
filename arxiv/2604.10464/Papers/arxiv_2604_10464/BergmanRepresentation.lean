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

public import Papers.arxiv_2604_10464.ShimorinKernel
public import PaperLib.Analysis.Complex.RadialBergman.Doubling
public import PaperLib.Analysis.Complex.RadialBergman.ReproducingKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Radial Bergman Representation of Shimorin-Type Kernels

Formalizes the radial Bergman reproducing-kernel characterization of Shimorin-type kernels and the
general Bergman kernel criterion from Sections 1–2 of Yuerang Li and Zipeng Wang, *On the converse
of the Shimorin–Peláez–Rättyä–Wick theorem* (`arXiv:2604.10464`,
`2026-Shimorin_kernel-v7.tex`), proved under standard Lean axioms:

1. **Radial RKHS tail criterion**
   (`Papers.arxiv_2604_10464.isBergmanRKHS_radialDiskMeasure_iff_tail_pos`): for a radial weight
   $\omega$ finite on $[0, 1)$, the weighted Bergman space $L_a^2(\omega)$ is a reproducing kernel
   Hilbert space if and only if $\omega([r, 1)) > 0$ for every $0 < r < 1$.
2. **Shimorin radial measure construction** (`Papers.arxiv_2604_10464.shimorinRadialMeasure`):
   associated to a finite positive Borel measure $\nu$ on $[0, 1]$ via the Berg–Durán harmonic
   reciprocal measure $\mu$ pushed forward along $\psi(r) = \sqrt{r}$ after weighting by
   $\frac{1}{2} r^{-1/2}$, together with its four structural properties:
   * finiteness via $\int_0^1 r^{-1/2} \,\mathrm{d}\mu(r) = 1 / f(1/2) < \infty$,
   * vanishing of the atom at $1$ and support in $[0, 1)$ under `IsPelaezRattyaWick ν`,
   * strict tail positivity $\omega([r, 1)) > 0$ on $(0, 1)$ under `IsPelaezRattyaWick ν`, and
   * exact radial moments $\omega_n = (2 f((n + 1) / 2))^{-1}$ for $n \ge 1$, the odd/even
     Bernstein inequality $f(n + 1/2) \le 2 f((n + 1) / 2)$, and $\widehat{\mathcal{D}}$-weight
     doubling $\omega_n \le 2 \omega_{2n}$.
3. **Radial Bergman representation theorem**: a finite positive Borel measure $\nu$ on $[0, 1]$
   admits a finite radial measure $\omega$ on $[0, 1)$ with positive tails and
   $K_\omega = S_\nu$ on $\mathbb{D}$ if and only if `IsPelaezRattyaWick ν` holds; moreover, every
   such radial representing measure $\omega$ is automatically a $\widehat{\mathcal{D}}$-weight.
4. **General Bergman kernel characterization**: for any finite positive Borel measure $\nu$ on
   $[0, 1]$, `Complex.IsBergmanKernel (shimorinKernel ν)` holds if and only if
   `IsPelaezRattyaWick ν` holds, with $\delta_0$ (the Hardy/Szegő kernel) and $\delta_1$ (the
   classical Bergman kernel) providing negative and positive witnesses.

## Main declarations

* `Papers.arxiv_2604_10464.isBergmanRKHS_radialDiskMeasure_iff_tail_pos`.
* `Papers.arxiv_2604_10464.shimorinRadialMeasure`,
  `Papers.arxiv_2604_10464.shimorinRadialMeasure_def`,
  `Papers.arxiv_2604_10464.shimorinRadialMeasure_zero`,
  `Papers.arxiv_2604_10464.integral_rpow_neg_half_harmonicReciprocalMeasure`,
  `Papers.arxiv_2604_10464.isFiniteMeasure_shimorinRadialMeasure`,
  `Papers.arxiv_2604_10464.harmonicReciprocalMeasure_singleton_one`,
  `Papers.arxiv_2604_10464.shimorinRadialMeasure_singleton_one`,
  `Papers.arxiv_2604_10464.shimorinRadialMeasure_compl_Ico`,
  `Papers.arxiv_2604_10464.harmonicReciprocalMeasure_Ico_pos`,
  `Papers.arxiv_2604_10464.shimorinRadialMeasure_Ico_pos`,
  `Papers.arxiv_2604_10464.integral_pow_shimorinRadialMeasure`,
  `Papers.arxiv_2604_10464.two_mul_integral_pow_odd_shimorinRadialMeasure`,
  `Papers.arxiv_2604_10464.harmonicBernsteinTransform_add_half_le_two_mul_cases`,
  `Papers.arxiv_2604_10464.integral_pow_shimorinRadialMeasure_le_two_mul`,
  `Papers.arxiv_2604_10464.isDhatWeight_shimorinRadialMeasure`.
* `Papers.arxiv_2604_10464.measureBergmanKernel_shimorinRadialMeasure`,
  `Papers.arxiv_2604_10464.isDhatWeight_of_measureBergmanKernel_eq_shimorinKernel`,
  `Papers.arxiv_2604_10464.exists_radialDiskMeasure_bergmanKernel_eq_shimorinKernel_iff`,
  `Papers.arxiv_2604_10464.exists_dhatWeight_bergmanKernel_eq_shimorinKernel_iff`.
* `Papers.arxiv_2604_10464.isBergmanKernel_shimorinKernel_iff`,
  `Papers.arxiv_2604_10464.not_isBergmanKernel_shimorinKernel_dirac_zero`,
  `Papers.arxiv_2604_10464.isBergmanKernel_shimorinKernel_dirac_one`.

## Source correspondence

`2026-Shimorin_kernel-v7.tex` (`arXiv:2604.10464`):

* Section 1 (ll. 218–221, 230–235): `isBergmanKernel_shimorinKernel_iff`,
  `not_isBergmanKernel_shimorinKernel_dirac_zero`, `isBergmanKernel_shimorinKernel_dirac_one`.
* Section 2, Remark (ll. 288–290): `isBergmanRKHS_radialDiskMeasure_iff_tail_pos`.
* Section 2, Theorem `\label{new-representation of K_v}` and its proof (`\eqref{e:measuremu}`,
  ll. 271–282, 342–539): `shimorinRadialMeasure`,
  `integral_rpow_neg_half_harmonicReciprocalMeasure`, `isFiniteMeasure_shimorinRadialMeasure`,
  `harmonicReciprocalMeasure_singleton_one`, `shimorinRadialMeasure_compl_Ico`,
  `harmonicReciprocalMeasure_Ico_pos`, `shimorinRadialMeasure_Ico_pos`,
  `integral_pow_shimorinRadialMeasure`, `harmonicBernsteinTransform_add_half_le_two_mul_cases`,
  `integral_pow_shimorinRadialMeasure_le_two_mul`, `isDhatWeight_shimorinRadialMeasure`,
  `isDhatWeight_of_measureBergmanKernel_eq_shimorinKernel`,
  `exists_radialDiskMeasure_bergmanKernel_eq_shimorinKernel_iff`,
  `exists_dhatWeight_bergmanKernel_eq_shimorinKernel_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter HarmonicMoment MeasureTheory Metric Set Topology
open scoped ENNReal NNReal unitInterval ComplexConjugate

namespace Papers.arxiv_2604_10464

/-! ### 1. Radial RKHS tail positivity criterion -/

section RadialRKHSCriterion

/-- For any Borel measure `ω` on `ℝ` finite on `Set.Ico (0 : ℝ) 1`, the radial weighted Bergman
space `MeasureBergmanSpace (radialDiskMeasure ω)` is a reproducing kernel Hilbert space if and
only if `0 < ω (Set.Ico r 1)` for every `r ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isBergmanRKHS_radialDiskMeasure_iff_tail_pos (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] :
    IsBergmanRKHS (radialDiskMeasure ω) ↔ ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1) :=
  isBergmanRKHS_radialDiskMeasure_iff

end RadialRKHSCriterion

/-! ### 2. The Shimorin radial measure construction and structural properties -/

section ShimorinRadialMeasure

/-- The radial Borel measure `ω` on `ℝ` associated to a Borel measure `ν` on `unitInterval`,
obtained by weighting `HarmonicMoment.harmonicReciprocalMeasure ν` with density
`(1 / 2) * r ^ (-1 / 2)` and pushing forward along `r ↦ Real.sqrt (r : ℝ)`. -/
def shimorinRadialMeasure (ν : Measure unitInterval) : Measure ℝ :=
  ((harmonicReciprocalMeasure ν).withDensity
      (fun r : unitInterval ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ * (r : ℝ) ^ (-(1 / 2 : ℝ))))).map
    (fun r : unitInterval ↦ Real.sqrt (r : ℝ))

/-- Definitional unfolding of `shimorinRadialMeasure`. -/
theorem shimorinRadialMeasure_def (ν : Measure unitInterval) :
    shimorinRadialMeasure ν =
      ((harmonicReciprocalMeasure ν).withDensity
          (fun r : unitInterval ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ * (r : ℝ) ^ (-(1 / 2 : ℝ))))).map
        (fun r : unitInterval ↦ Real.sqrt (r : ℝ)) := by
  rfl

/-- For the zero measure, `shimorinRadialMeasure 0` vanishes. -/
@[simp, grind =]
theorem shimorinRadialMeasure_zero : shimorinRadialMeasure 0 = 0 := by
  simp [shimorinRadialMeasure_def, harmonicReciprocalMeasure_zero]

private lemma measurable_rpow_neg_half :
    Measurable (fun r : unitInterval ↦ (r : ℝ) ^ (-(1 / 2 : ℝ))) :=
  (measurable_subtype_coe.pow_const (-(1 / 2 : ℝ)))

private lemma measurable_shimorinDensity :
    Measurable (fun r : unitInterval ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ * (r : ℝ) ^ (-(1 / 2 : ℝ)))) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_rpow_neg_half)

private lemma measurable_sqrt_coe :
    Measurable (fun r : unitInterval ↦ Real.sqrt (r : ℝ)) :=
  Real.continuous_sqrt.measurable.comp measurable_subtype_coe

/-- Lebesgue integral of `r ^ (-1 / 2)` against `harmonicReciprocalMeasure ν`: for any nonzero
finite Borel measure `ν` on `unitInterval`,
`∫⁻ r, ENNReal.ofReal ((r : ℝ) ^ (-1 / 2)) ∂(harmonicReciprocalMeasure ν)` equals
`ENNReal.ofReal ((harmonicBernsteinTransform ν (1 / 2))⁻¹)`. -/
theorem lintegral_rpow_neg_half_harmonicReciprocalMeasure (ν : Measure unitInterval)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∫⁻ r : unitInterval, ENNReal.ofReal ((r : ℝ) ^ (-(1 / 2 : ℝ)))
        ∂(harmonicReciprocalMeasure ν) =
      ENNReal.ofReal ((harmonicBernsteinTransform ν (1 / 2))⁻¹) := by
  classical
  let f : ℝ → ℝ := harmonicBernsteinTransform ν
  let κ : Measure unitInterval := unitIntervalPotentialMeasure f
  have hf_bern : TauCeti.IsBernsteinFunction f := isBernsteinFunction_harmonicBernsteinTransform ν
  have hf_pos : ∀ s : ℝ, 0 < s → 0 < f s := fun _ hs ↦ harmonicBernsteinTransform_pos ν hν hs
  have hrec : harmonicReciprocalMeasure ν =
      κ.withDensity (fun t : unitInterval ↦ ENNReal.ofReal (t : ℝ)) := by
    rw [harmonicReciprocalMeasure_def, ite_eq_right_iff.mpr fun h0 ↦ (hν h0).elim]
  have hm1 : Measurable (fun t : unitInterval ↦ ENNReal.ofReal (t : ℝ)) :=
    ENNReal.measurable_ofReal.comp measurable_subtype_coe
  have hm2 : Measurable (fun r : unitInterval ↦ ENNReal.ofReal ((r : ℝ) ^ (-(1 / 2 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp measurable_rpow_neg_half
  rw [hrec, lintegral_withDensity_eq_lintegral_mul κ hm1 hm2]
  have hcongr :
      ((fun t : unitInterval ↦ ENNReal.ofReal (t : ℝ)) *
          fun r : unitInterval ↦ ENNReal.ofReal ((r : ℝ) ^ (-(1 / 2 : ℝ))))
        =ᵐ[κ] (fun r : unitInterval ↦ ENNReal.ofReal ((r : ℝ) ^ (1 / 2 : ℝ))) := by
    have h0 : ∀ᵐ r ∂κ, r ≠ (0 : unitInterval) := by
      rw [ae_iff]
      have hset : {r : unitInterval | ¬ r ≠ 0} = {(0 : unitInterval)} := by ext r; simp
      rw [hset]
      exact unitIntervalPotentialMeasure_singleton_zero f
    filter_upwards [h0] with r hr0
    simp only [Pi.mul_apply]
    have hr_pos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 fun h ↦ hr0 (Subtype.ext h.symm)
    rw [← ENNReal.ofReal_mul r.2.1]
    congr 1
    rw [← Real.rpow_one_add' hr_pos.le (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0)]
    norm_num
  rw [lintegral_congr_ae hcongr]
  have hint := integrable_rpow_unitIntervalPotentialMeasure hf_bern hf_pos
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun r ↦ Real.rpow_nonneg r.2.1 _),
    integral_rpow_unitIntervalPotentialMeasure hf_bern hf_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Bochner integral of `r ^ (-1 / 2)` against `harmonicReciprocalMeasure ν`: for any nonzero
finite Borel measure `ν` on `unitInterval`,
`∫ r, (r : ℝ) ^ (-1 / 2) ∂(harmonicReciprocalMeasure ν) = (harmonicBernsteinTransform ν (1 / 2))⁻¹`.
-/
theorem integral_rpow_neg_half_harmonicReciprocalMeasure (ν : Measure unitInterval)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∫ r : unitInterval, (r : ℝ) ^ (-(1 / 2 : ℝ)) ∂(harmonicReciprocalMeasure ν) =
      (harmonicBernsteinTransform ν (1 / 2))⁻¹ := by
  have hlin := lintegral_rpow_neg_half_harmonicReciprocalMeasure ν hν
  have hf_pos : 0 < harmonicBernsteinTransform ν (1 / 2) :=
    harmonicBernsteinTransform_pos ν hν (by norm_num)
  have hint : Integrable (fun r : unitInterval ↦ (r : ℝ) ^ (-(1 / 2 : ℝ)))
      (harmonicReciprocalMeasure ν) := by
    refine ⟨measurable_rpow_neg_half.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (fun r : unitInterval ↦ ENNReal.ofReal ‖(r : ℝ) ^ (-(1 / 2 : ℝ))‖) =
        fun r : unitInterval ↦ ENNReal.ofReal ((r : ℝ) ^ (-(1 / 2 : ℝ))) := by
      ext r
      rw [Real.norm_of_nonneg (Real.rpow_nonneg r.2.1 _)]
    rw [hnorm, hlin]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun r ↦ Real.rpow_nonneg r.2.1 _) hint.aestronglyMeasurable,
    hlin, ENNReal.toReal_ofReal (inv_nonneg.mpr hf_pos.le)]

/-- Total mass of `shimorinRadialMeasure ν`: for any nonzero finite Borel measure `ν` on
`unitInterval`, `shimorinRadialMeasure ν Set.univ` equals
`ENNReal.ofReal ((2 * harmonicBernsteinTransform ν (1 / 2))⁻¹)`. -/
theorem shimorinRadialMeasure_univ (ν : Measure unitInterval) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    shimorinRadialMeasure ν Set.univ =
      ENNReal.ofReal ((2 * harmonicBernsteinTransform ν (1 / 2))⁻¹) := by
  rw [shimorinRadialMeasure_def, Measure.map_apply measurable_sqrt_coe MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hm2 : Measurable (fun r : unitInterval ↦ ENNReal.ofReal ((r : ℝ) ^ (-(1 / 2 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp measurable_rpow_neg_half
  have hmul : (fun r : unitInterval ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ * (r : ℝ) ^ (-(1 / 2 : ℝ)))) =
      fun r : unitInterval ↦
        ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal ((r : ℝ) ^ (-(1 / 2 : ℝ))) := by
    ext r
    exact ENNReal.ofReal_mul (by positivity)
  rw [hmul, lintegral_const_mul (ENNReal.ofReal (2 : ℝ)⁻¹) hm2,
    lintegral_rpow_neg_half_harmonicReciprocalMeasure ν hν,
    ← ENNReal.ofReal_mul (by positivity), mul_inv]

/-- For any finite Borel measure `ν` on `unitInterval`, `shimorinRadialMeasure ν` is a finite
measure on `ℝ`. -/
instance isFiniteMeasure_shimorinRadialMeasure (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    IsFiniteMeasure (shimorinRadialMeasure ν) := by
  constructor
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  · rw [shimorinRadialMeasure_univ ν hν]
    exact ENNReal.ofReal_lt_top

/-- Under `IsPelaezRattyaWick ν`, `harmonicReciprocalMeasure ν` assigns zero mass to `{1}`. -/
theorem harmonicReciprocalMeasure_singleton_one (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) :
    harmonicReciprocalMeasure ν {(1 : unitInterval)} = 0 := by
  let μ := harmonicReciprocalMeasure ν
  by_contra h1_ne
  have h1_pos : 0 < μ.real {(1 : unitInterval)} := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos h1_ne (measure_ne_top μ _)
  have hmom_ge : ∀ n : ℕ, μ.real {(1 : unitInterval)} ≤ ∫ r : unitInterval, (r : ℝ) ^ n ∂μ :=
    fun n ↦ by
      have hint : Integrable (fun r : unitInterval ↦ (r : ℝ) ^ n) μ :=
        (continuous_subtype_val.pow n).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        μ.real {(1 : unitInterval)}
            = ∫ r in {(1 : unitInterval)}, (r : ℝ) ^ n ∂μ := by
                have hcongr : ∫ r in {(1 : unitInterval)}, (r : ℝ) ^ n ∂μ =
                    ∫ _ in {(1 : unitInterval)}, (1 : ℝ) ∂μ := by
                  refine integral_congr_ae
                    ((ae_restrict_mem (measurableSet_singleton 1)).mono fun r hr ↦ ?_)
                  rw [Set.mem_singleton_iff.mp hr]; simp
                rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ r : unitInterval, (r : ℝ) ^ n ∂μ :=
              setIntegral_le_integral hint (Filter.Eventually.of_forall fun r ↦ pow_nonneg r.2.1 n)
  have htend := (isPelaezRattyaWick_iff_tendsto_harmonicBernsteinTransform ν).mp hν
  obtain ⟨N, _⟩ := (Filter.tendsto_atTop.mp htend ((μ.real {(1 : unitInterval)})⁻¹ + 1)).exists
  have hfN_gt : (μ.real {(1 : unitInterval)})⁻¹ < harmonicBernsteinTransform ν ((N : ℝ) + 1) := by
    linarith [inv_pos.mpr h1_pos]
  have hprod : harmonicBernsteinTransform ν ((N : ℝ) + 1) *
      ∫ r : unitInterval, (r : ℝ) ^ N ∂μ = 1 := by
    have hm := integral_rpow_harmonicReciprocalMeasure ν hν.ne_zero (Nat.cast_nonneg N)
    have hpow : (fun r : unitInterval ↦ (r : ℝ) ^ (N : ℝ)) =
        fun r : unitInterval ↦ (r : ℝ) ^ N := by
      ext r; exact Real.rpow_natCast (r : ℝ) N
    rw [hpow] at hm
    have hfpos := harmonicBernsteinTransform_pos ν hν.ne_zero (by positivity : 0 < (N : ℝ) + 1)
    change harmonicBernsteinTransform ν ((N : ℝ) + 1) *
        ∫ r : unitInterval, (r : ℝ) ^ N ∂(harmonicReciprocalMeasure ν) = 1
    rw [hm, mul_inv_cancel₀ hfpos.ne']
  have hgt1 : 1 < harmonicBernsteinTransform ν ((N : ℝ) + 1) *
      ∫ r : unitInterval, (r : ℝ) ^ N ∂μ := by
    calc
      1 = (μ.real {(1 : unitInterval)})⁻¹ * μ.real {(1 : unitInterval)} :=
        (inv_mul_cancel₀ h1_pos.ne').symm
      _ < harmonicBernsteinTransform ν ((N : ℝ) + 1) * μ.real {(1 : unitInterval)} :=
        mul_lt_mul_of_pos_right hfN_gt h1_pos
      _ ≤ harmonicBernsteinTransform ν ((N : ℝ) + 1) * ∫ r : unitInterval, (r : ℝ) ^ N ∂μ :=
        mul_le_mul_of_nonneg_left (hmom_ge N)
          (harmonicBernsteinTransform_pos ν hν.ne_zero (by positivity)).le
  linarith

/-- Under `IsPelaezRattyaWick ν`, `shimorinRadialMeasure ν` assigns zero mass to `{(1 : ℝ)}`. -/
theorem shimorinRadialMeasure_singleton_one (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) :
    shimorinRadialMeasure ν {(1 : ℝ)} = 0 := by
  rw [shimorinRadialMeasure_def,
    Measure.map_apply measurable_sqrt_coe (measurableSet_singleton (1 : ℝ))]
  have hpre : (fun r : unitInterval ↦ Real.sqrt (r : ℝ)) ⁻¹' {(1 : ℝ)} = {(1 : unitInterval)} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hs
      apply Subtype.ext
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hs
      simpa [Real.sq_sqrt r.2.1] using hsq
    · rintro rfl
      simp
  rw [hpre, withDensity_apply _ (measurableSet_singleton 1)]
  exact setLIntegral_measure_zero _ _ (harmonicReciprocalMeasure_singleton_one ν hν)

/-- For any Borel measure `ν` on `unitInterval`, `shimorinRadialMeasure ν` is supported in
`Set.Icc (0 : ℝ) 1`. -/
theorem shimorinRadialMeasure_compl_Icc (ν : Measure unitInterval) :
    shimorinRadialMeasure ν (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [shimorinRadialMeasure_def,
    Measure.map_apply measurable_sqrt_coe measurableSet_Icc.compl]
  have hpre : (fun r : unitInterval ↦ Real.sqrt (r : ℝ)) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext r
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, Decidable.not_not]
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr r.2.2⟩
  simp [hpre]

/-- Under `IsPelaezRattyaWick ν`, `shimorinRadialMeasure ν` is concentrated on `Set.Ico (0 : ℝ) 1`.
-/
theorem shimorinRadialMeasure_compl_Ico (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) :
    shimorinRadialMeasure ν (Ico (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Ico (0 : ℝ) 1)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ {(1 : ℝ)} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Ico] at hx
    by_cases hx0 : 0 ≤ x
    · rcases lt_or_ge x 1 with hx1 | hx1
      · exact (hx ⟨hx0, hx1⟩).elim
      · rcases eq_or_lt_of_le hx1 with rfl | hx_gt
        · exact Or.inr (Set.mem_singleton 1)
        · left
          simp only [Set.mem_compl_iff, Set.mem_Icc]
          intro h; linarith [h.2]
    · left
      simp only [Set.mem_compl_iff, Set.mem_Icc]
      intro h; exact hx0 h.1
  exact measure_mono_null hsub
    (measure_union_null (shimorinRadialMeasure_compl_Icc ν)
      (shimorinRadialMeasure_singleton_one ν hν))

/-- Under `IsPelaezRattyaWick ν`, for every `r ∈ Set.Ioo (0 : ℝ) 1`, `harmonicReciprocalMeasure ν`
assigns strictly positive mass to `{t : unitInterval | r ≤ (t : ℝ) ∧ (t : ℝ) < 1}`. -/
theorem harmonicReciprocalMeasure_Ico_pos (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < harmonicReciprocalMeasure ν {t : unitInterval | r ≤ (t : ℝ) ∧ (t : ℝ) < 1} := by
  let μ := harmonicReciprocalMeasure ν
  let S : Set unitInterval := {t : unitInterval | r ≤ (t : ℝ) ∧ (t : ℝ) < 1}
  let L : Set unitInterval := {t : unitInterval | (t : ℝ) < r}
  by_contra hS_not_pos
  have hS0 : μ S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hS_not_pos)
  have hcomplL : Lᶜ ⊆ S ∪ {(1 : unitInterval)} := by
    intro t ht
    have hnot : ¬ (t : ℝ) < r := ht
    have hge : r ≤ (t : ℝ) := not_lt.mp hnot
    rcases lt_or_eq_of_le t.2.2 with ht1 | ht1
    · exact Or.inl ⟨hge, ht1⟩
    · exact Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext ht1))
  have hcomplL_zero : μ Lᶜ = 0 :=
    measure_mono_null hcomplL
      (measure_union_null hS0 (harmonicReciprocalMeasure_singleton_one ν hν))
  have hmom_bd : ∀ n : ℕ, (∫ t : unitInterval, (t : ℝ) ^ n ∂μ) ≤ r ^ n * μ.real Set.univ :=
    fun n ↦ by
      have hint : Integrable (fun t : unitInterval ↦ (t : ℝ) ^ n) μ :=
        (continuous_subtype_val.pow n).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hae : (fun t : unitInterval ↦ (t : ℝ) ^ n) ≤ᵐ[μ] fun _ ↦ r ^ n := by
        have hmemL : ∀ᵐ t ∂μ, t ∈ L := by
          rw [ae_iff]
          exact hcomplL_zero
        filter_upwards [hmemL] with t ht
        exact pow_le_pow_left₀ t.2.1 (le_of_lt ht) n
      calc
        (∫ t : unitInterval, (t : ℝ) ^ n ∂μ)
            ≤ ∫ _ : unitInterval, r ^ n ∂μ := integral_mono_ae hint (integrable_const _) hae
        _ = r ^ n * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hf_bd : ∀ n : ℕ, harmonicBernsteinTransform ν ((n : ℝ) + 1) ≤
      ((n : ℝ) + 1) * ν.real Set.univ := fun n ↦ by
    rw [harmonicBernsteinTransform_natCast_add_one ν n]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (∫ t : unitInterval, (t : ℝ) ^ k ∂ν) ≤ ν.real Set.univ := fun k _ ↦ by
      calc
        (∫ t : unitInterval, (t : ℝ) ^ k ∂ν)
            ≤ ∫ _ : unitInterval, (1 : ℝ) ∂ν := by
              refine integral_mono
                ((continuous_subtype_val.pow k).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const 1) fun t ↦ pow_le_one₀ t.2.1 t.2.2
        _ = ν.real Set.univ := by simp
    calc
      (∑ k ∈ Finset.range (n + 1), ∫ t : unitInterval, (t : ℝ) ^ k ∂ν)
          ≤ ∑ _k ∈ Finset.range (n + 1), ν.real Set.univ := Finset.sum_le_sum hterm
      _ = ((n : ℝ) + 1) * ν.real Set.univ := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hprod_le : ∀ n : ℕ,
      (1 : ℝ) ≤ ((n : ℝ) + 1) * r ^ n * (μ.real Set.univ * ν.real Set.univ) := fun n ↦ by
    have hm := integral_rpow_harmonicReciprocalMeasure ν hν.ne_zero (Nat.cast_nonneg n)
    have hpow : (fun t : unitInterval ↦ (t : ℝ) ^ (n : ℝ)) =
        fun t : unitInterval ↦ (t : ℝ) ^ n := by
      ext t; exact Real.rpow_natCast (t : ℝ) n
    rw [hpow] at hm
    have hfpos := harmonicBernsteinTransform_pos ν hν.ne_zero (by positivity : 0 < (n : ℝ) + 1)
    have h1 : (1 : ℝ) = harmonicBernsteinTransform ν ((n : ℝ) + 1) *
        ∫ t : unitInterval, (t : ℝ) ^ n ∂μ := by
      change (1 : ℝ) = harmonicBernsteinTransform ν ((n : ℝ) + 1) *
        ∫ t : unitInterval, (t : ℝ) ^ n ∂(harmonicReciprocalMeasure ν)
      rw [hm, mul_inv_cancel₀ hfpos.ne']
    calc
      (1 : ℝ)
          = harmonicBernsteinTransform ν ((n : ℝ) + 1) * ∫ t : unitInterval, (t : ℝ) ^ n ∂μ := h1
      _ ≤ (((n : ℝ) + 1) * ν.real Set.univ) * (r ^ n * μ.real Set.univ) :=
            mul_le_mul (hf_bd n) (hmom_bd n)
              (integral_nonneg fun t ↦ pow_nonneg t.2.1 n) (by positivity)
      _ = ((n : ℝ) + 1) * r ^ n * (μ.real Set.univ * ν.real Set.univ) := by ring
  have htend0 : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n * (μ.real Set.univ * ν.real Set.univ))
      atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
    have hn_pow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) := by
      simpa [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.1.le hr.2
    have hsum0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) atTop (𝓝 0) := by
      have h := hn_pow0.add hpow0
      simpa [add_mul] using h
    simpa using hsum0.mul_const (μ.real Set.univ * ν.real Set.univ)
  have hle0 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto htend0 (Filter.Eventually.of_forall hprod_le)
  linarith

/-- Under `IsPelaezRattyaWick ν`, `shimorinRadialMeasure ν` has strictly positive tail mass
`0 < shimorinRadialMeasure ν (Set.Ico r 1)` for every `r ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem shimorinRadialMeasure_Ico_pos (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < shimorinRadialMeasure ν (Ico r 1) := by
  let μ := harmonicReciprocalMeasure ν
  rw [shimorinRadialMeasure_def, Measure.map_apply measurable_sqrt_coe measurableSet_Ico,
    withDensity_apply _ (measurable_sqrt_coe measurableSet_Ico)]
  let S : Set unitInterval := {s : unitInterval | r ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) < 1}
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hpre : (fun s : unitInterval ↦ Real.sqrt (s : ℝ)) ⁻¹' Ico r 1 = S := by
    ext s
    change (r ≤ Real.sqrt (s : ℝ) ∧ Real.sqrt (s : ℝ) < 1) ↔ (r ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) < 1)
    constructor
    · rintro ⟨hs_lo, hs_hi⟩
      refine ⟨?_, ?_⟩
      · calc
          r ^ 2 ≤ (Real.sqrt (s : ℝ)) ^ 2 := pow_le_pow_left₀ hr.1.le hs_lo 2
          _ = (s : ℝ) := Real.sq_sqrt s.2.1
      · by_contra hs1
        have heq1 : (s : ℝ) = 1 := le_antisymm s.2.2 (not_lt.mp hs1)
        rw [heq1, Real.sqrt_one] at hs_hi
        exact lt_irrefl 1 hs_hi
    · rintro ⟨hs_lo, hs_hi⟩
      refine ⟨?_, ?_⟩
      · calc
          r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.1.le).symm
          _ ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt hs_lo
      · calc
          Real.sqrt (s : ℝ) < Real.sqrt 1 := Real.sqrt_lt_sqrt s.2.1 hs_hi
          _ = 1 := Real.sqrt_one
  rw [hpre]
  have hge : ENNReal.ofReal (2 : ℝ)⁻¹ * μ S ≤
      ∫⁻ s in S, ENNReal.ofReal ((2 : ℝ)⁻¹ * (s : ℝ) ^ (-(1 / 2 : ℝ))) ∂μ := by
    calc
      ENNReal.ofReal (2 : ℝ)⁻¹ * μ S
          = ∫⁻ _ in S, ENNReal.ofReal (2 : ℝ)⁻¹ ∂μ := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ s in S, ENNReal.ofReal ((2 : ℝ)⁻¹ * (s : ℝ) ^ (-(1 / 2 : ℝ))) ∂μ := by
            refine setLIntegral_mono measurable_shimorinDensity fun s hs ↦ ?_
            apply ENNReal.ofReal_le_ofReal
            have hs_pos : 0 < (s : ℝ) := lt_of_lt_of_le hr2.1 hs.1
            have hpow_ge : 1 ≤ (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_neg hs_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hs_pos _)]
              exact Real.rpow_le_one s.2.1 s.2.2 (by positivity)
            linarith
  have hμS_pos : 0 < μ S := harmonicReciprocalMeasure_Ico_pos ν hν hr2
  have hc_pos : 0 < ENNReal.ofReal (2 : ℝ)⁻¹ := ENNReal.ofReal_pos.mpr (by positivity)
  exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hμS_pos.ne') hge

/-- **Radial moments of `shimorinRadialMeasure`**: for any nonzero finite Borel measure `ν` on
`unitInterval`, `IsPelaezRattyaWick ν`, and `n ≥ 1`,
`∫ r in Set.Ico (0 : ℝ) 1, r ^ n ∂(shimorinRadialMeasure ν) =`
`(2 * harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2))⁻¹`. -/
theorem integral_pow_shimorinRadialMeasure (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) {n : ℕ} (hn : 1 ≤ n) :
    ∫ r in Ico (0 : ℝ) 1, r ^ n ∂(shimorinRadialMeasure ν) =
      (2 * harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2))⁻¹ := by
  have hsupp : shimorinRadialMeasure ν (Ico (0 : ℝ) 1)ᶜ = 0 := shimorinRadialMeasure_compl_Ico ν hν
  have hrest : (shimorinRadialMeasure ν).restrict (Ico (0 : ℝ) 1) = shimorinRadialMeasure ν :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hsupp)
  change ∫ r, r ^ n ∂((shimorinRadialMeasure ν).restrict (Ico (0 : ℝ) 1)) = _
  rw [hrest, shimorinRadialMeasure_def,
    integral_map measurable_sqrt_coe.aemeasurable
      (continuous_pow n).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_shimorinDensity
      (Filter.Eventually.of_forall fun r ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (fun r : unitInterval ↦
          (ENNReal.ofReal ((2 : ℝ)⁻¹ * (r : ℝ) ^ (-(1 / 2 : ℝ)))).toReal •
            Real.sqrt (r : ℝ) ^ n) =ᵐ[harmonicReciprocalMeasure ν]
        (fun r : unitInterval ↦ (2 : ℝ)⁻¹ * (r : ℝ) ^ (((n : ℝ) - 1) / 2)) := by
    have h0 : ∀ᵐ r ∂(harmonicReciprocalMeasure ν), r ≠ (0 : unitInterval) := by
      rw [ae_iff]
      have hset : {r : unitInterval | ¬ r ≠ 0} = {(0 : unitInterval)} := by ext r; simp
      rw [hset]
      exact harmonicReciprocalMeasure_singleton_zero ν
    filter_upwards [h0] with r hr0
    have hr_pos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 fun h ↦ hr0 (Subtype.ext h.symm)
    have hd_nn : 0 ≤ (2 : ℝ)⁻¹ * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    rw [ENNReal.toReal_ofReal hd_nn, smul_eq_mul, mul_assoc]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((r : ℝ) ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
    congr 1
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]
  have hs_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [integral_rpow_harmonicReciprocalMeasure ν hν.ne_zero hs_nn]
  have harg : ((n : ℝ) - 1) / 2 + 1 = ((n : ℝ) + 1) / 2 := by ring
  rw [harg, mul_inv]

/-- Odd radial moment formula for `shimorinRadialMeasure ν`: under `IsPelaezRattyaWick ν`, for all
`n : ℕ`, `2 * ∫ r in Set.Ico 0 1, r ^ (2 * n + 1) ∂(shimorinRadialMeasure ν) =`
`(harmonicBernsteinTransform ν ((n : ℝ) + 1))⁻¹`. -/
theorem two_mul_integral_pow_odd_shimorinRadialMeasure (ν : Measure unitInterval)
    [IsFiniteMeasure ν] (hν : IsPelaezRattyaWick ν) (n : ℕ) :
    2 * (∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂(shimorinRadialMeasure ν)) =
      (harmonicBernsteinTransform ν ((n : ℝ) + 1))⁻¹ := by
  rw [integral_pow_shimorinRadialMeasure ν hν (by omega : 1 ≤ 2 * n + 1)]
  have harg : (((2 * n + 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 := by push_cast; ring
  rw [harg, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

/-- **Odd/even moment-sum proof of `f(n + 1 / 2) ≤ 2 f((n + 1) / 2)`**: for any finite Borel
measure `ν` on `unitInterval` and `n ≥ 1`,
`harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2) ≤`
`2 * harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2)`, proved via the odd (`n = 2m - 1`) and even
(`n = 2m`) Hausdorff moment-sum decomposition. -/
theorem harmonicBernsteinTransform_add_half_le_two_mul_cases (ν : Measure unitInterval)
    [IsFiniteMeasure ν] {n : ℕ} (hn : 1 ≤ n) :
    harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2) ≤
      2 * harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2) := by
  let νk : ℕ → ℝ := fun k ↦ ∫ r : unitInterval, (r : ℝ) ^ k ∂ν
  have hf_mono : MonotoneOn (harmonicBernsteinTransform ν) (Ici 0) :=
    (isBernsteinFunction_harmonicBernsteinTransform ν).monotoneOn
  have hνk_anti : Antitone νk := fun i j hij ↦ by
    refine integral_mono
      ((continuous_subtype_val.pow j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_subtype_val.pow i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun r ↦ pow_le_pow_of_le_one r.2.1 r.2.2 hij
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- Even case: `n = 2 * m` with `m ≥ 1`
    have hm1 : 1 ≤ m := by omega
    have hupper : harmonicBernsteinTransform ν (((2 * m : ℕ) : ℝ) + 1 / 2) ≤
        ∑ k ∈ Finset.range (2 * m + 1), νk k := by
      calc
        harmonicBernsteinTransform ν (((2 * m : ℕ) : ℝ) + 1 / 2)
            ≤ harmonicBernsteinTransform ν (((2 * m : ℕ) : ℝ) + 1) :=
              hf_mono (Set.mem_Ici.mpr (by positivity))
                (Set.mem_Ici.mpr (by positivity)) (by linarith)
        _ = ∑ k ∈ Finset.range (2 * m + 1), νk k :=
              harmonicBernsteinTransform_natCast_add_one ν (2 * m)
    have hpt_lower : ∀ r : unitInterval,
        (∑ k ∈ Finset.range m, (r : ℝ) ^ k) + (1 / 2 : ℝ) * (r : ℝ) ^ m ≤
          harmonicBernsteinKernel ((m : ℝ) + 1 / 2) (r : ℝ) := fun r ↦ by
      by_cases hr1 : (r : ℝ) = 1
      · rw [hr1, harmonicBernsteinKernel_one_right]
        simp [Finset.sum_const, nsmul_eq_mul]
      · by_cases hr0 : (r : ℝ) = 0
        · rw [hr0, harmonicBernsteinKernel_zero_right]
          have hm_ne : m ≠ 0 := by omega
          have hsum0 : (∑ k ∈ Finset.range m, (0 : ℝ) ^ k) = 1 := by
            rcases Nat.exists_eq_succ_of_ne_zero hm_ne with ⟨d, rfl⟩
            rw [Finset.sum_range_succ']
            simp [zero_pow]
          rw [hsum0, zero_pow hm_ne, mul_zero, add_zero]
        · have hr_pos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr0)
          have hr_lt1 : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 hr1
          have h1r : 0 < 1 - (r : ℝ) := sub_pos.mpr hr_lt1
          rw [harmonicBernsteinKernel_of_ne _ hr0 hr1]
          have hgeom : ∑ k ∈ Finset.range m, (r : ℝ) ^ k = (1 - (r : ℝ) ^ m) / (1 - (r : ℝ)) := by
            rw [geom_sum_eq hr1]
            have hne_sub : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hr1
            field_simp [hne_sub, h1r.ne']
            ring
          have hsplit : (1 - (r : ℝ) ^ ((m : ℝ) + 1 / 2)) / (1 - (r : ℝ)) =
              (1 - (r : ℝ) ^ m) / (1 - (r : ℝ)) +
                (r : ℝ) ^ m * ((1 - (r : ℝ) ^ (1 / 2 : ℝ)) / (1 - (r : ℝ))) := by
            rw [Real.rpow_add hr_pos, Real.rpow_natCast]
            ring
          have hfrac_ge : (1 / 2 : ℝ) ≤ (1 - (r : ℝ) ^ (1 / 2 : ℝ)) / (1 - (r : ℝ)) := by
            have hsq : ((r : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (r : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
            have hfac : 1 - (r : ℝ) =
                (1 - (r : ℝ) ^ (1 / 2 : ℝ)) * (1 + (r : ℝ) ^ (1 / 2 : ℝ)) := by
              nlinarith [hsq]
            have h1s_le2 : 1 + (r : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              have hle1 : (r : ℝ) ^ (1 / 2 : ℝ) ≤ 1 :=
                Real.rpow_le_one r.2.1 r.2.2 (by positivity)
              linarith
            rw [le_div_iff₀ h1r, hfac]
            nlinarith [Real.rpow_lt_one hr_pos.le hr_lt1 (by norm_num : (0 : ℝ) < 1 / 2)]
          have hmul_le : (1 / 2 : ℝ) * (r : ℝ) ^ m ≤
              (r : ℝ) ^ m * ((1 - (r : ℝ) ^ (1 / 2 : ℝ)) / (1 - (r : ℝ))) := by
            rw [mul_comm (1 / 2 : ℝ)]
            exact mul_le_mul_of_nonneg_left hfrac_ge (pow_nonneg r.2.1 m)
          rw [hgeom, hsplit]
          linarith
    have hlower : (∑ k ∈ Finset.range m, νk k) + (1 / 2 : ℝ) * νk m ≤
        harmonicBernsteinTransform ν ((((2 * m : ℕ) : ℝ) + 1) / 2) := by
      have harg : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
      rw [harg, harmonicBernsteinTransform_def]
      have hint_sum : Integrable (fun r : unitInterval ↦ ∑ k ∈ Finset.range m, (r : ℝ) ^ k) ν := by
        have hc : Continuous (fun r : unitInterval ↦ ∑ k ∈ Finset.range m, (r : ℝ) ^ k) := by
          fun_prop
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_term : Integrable (fun r : unitInterval ↦ (1 / 2 : ℝ) * (r : ℝ) ^ m) ν :=
        ((continuous_subtype_val.pow m).const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintR := integrable_harmonicBernsteinKernel ν (by positivity : 0 ≤ (m : ℝ) + 1 / 2)
      have hmono :
          (∫ r : unitInterval,
              ((∑ k ∈ Finset.range m, (r : ℝ) ^ k) + (1 / 2 : ℝ) * (r : ℝ) ^ m) ∂ν) ≤
            ∫ r : unitInterval, harmonicBernsteinKernel ((m : ℝ) + 1 / 2) (r : ℝ) ∂ν :=
        integral_mono (hint_sum.add hint_term) hintR hpt_lower
      have hsum_int :
          (∫ r : unitInterval, ∑ k ∈ Finset.range m, (r : ℝ) ^ k ∂ν) =
            ∑ k ∈ Finset.range m, νk k :=
        integral_finsetSum (Finset.range m) (f := fun k (r : unitInterval) ↦ (r : ℝ) ^ k)
          fun k _ ↦ (continuous_subtype_val.pow k).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint_sum hint_term, hsum_int, integral_const_mul] at hmono
      exact hmono
    have htail_le : ∑ j ∈ Finset.range m, νk (m + 1 + j) ≤ ∑ j ∈ Finset.range m, νk j :=
      Finset.sum_le_sum fun j _ ↦ hνk_anti (by omega)
    have hdecomp : ∑ k ∈ Finset.range (2 * m + 1), νk k =
        (∑ k ∈ Finset.range m, νk k) + νk m + ∑ j ∈ Finset.range m, νk (m + 1 + j) := by
      have h1 : 2 * m + 1 = (m + 1) + m := by omega
      rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
    linarith
  · -- Odd case: `n = 2 * m + 1`, i.e. `n = 2 * (m + 1) - 1`
    let M : ℕ := m + 1
    have harg1 : ((2 * m + 1 : ℕ) : ℝ) + 1 / 2 ≤ ((2 * M : ℕ) : ℝ) := by
      dsimp [M]; push_cast; linarith
    have hupper : harmonicBernsteinTransform ν (((2 * m + 1 : ℕ) : ℝ) + 1 / 2) ≤
        ∑ k ∈ Finset.range (2 * M), νk k := by
      calc
        harmonicBernsteinTransform ν (((2 * m + 1 : ℕ) : ℝ) + 1 / 2)
            ≤ harmonicBernsteinTransform ν (((2 * M : ℕ) : ℝ)) :=
              hf_mono (Set.mem_Ici.mpr (by positivity))
                (Set.mem_Ici.mpr (by positivity)) harg1
        _ = ∑ k ∈ Finset.range (2 * M), νk k := by
              have hcast : ((2 * M : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) + 1 := by
                dsimp [M]; push_cast; ring
              rw [hcast, harmonicBernsteinTransform_natCast_add_one ν (2 * m + 1)]
              have hrng : 2 * m + 1 + 1 = 2 * M := by dsimp [M]; omega
              rw [hrng]
    have heq_lower : harmonicBernsteinTransform ν ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) =
        ∑ k ∈ Finset.range M, νk k := by
      have hcast : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, harmonicBernsteinTransform_natCast_add_one ν m]
    have hsplit : ∑ k ∈ Finset.range (2 * M), νk k =
        (∑ k ∈ Finset.range M, νk k) + ∑ j ∈ Finset.range M, νk (M + j) := by
      have h2 : 2 * M = M + M := by ring
      rw [h2, Finset.sum_range_add]
    have htail_le : ∑ j ∈ Finset.range M, νk (M + j) ≤ ∑ j ∈ Finset.range M, νk j :=
      Finset.sum_le_sum fun j _ ↦ hνk_anti (by omega)
    linarith

/-- **Radial moment doubling for `shimorinRadialMeasure`**: under `IsPelaezRattyaWick ν`, for every
`n : ℕ`, `∫ r in Set.Ico 0 1, r ^ n ∂(shimorinRadialMeasure ν) ≤`
`2 * ∫ r in Set.Ico 0 1, r ^ (2 * n) ∂(shimorinRadialMeasure ν)`. -/
theorem integral_pow_shimorinRadialMeasure_le_two_mul (ν : Measure unitInterval)
    [IsFiniteMeasure ν] (hν : IsPelaezRattyaWick ν) (n : ℕ) :
    (∫ r in Ico (0 : ℝ) 1, r ^ n ∂(shimorinRadialMeasure ν)) ≤
      2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n) ∂(shimorinRadialMeasure ν) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero, mul_zero]
    have hnn : 0 ≤ ∫ _r in Ico (0 : ℝ) 1, (1 : ℝ) ∂(shimorinRadialMeasure ν) :=
      setIntegral_nonneg measurableSet_Ico fun _ _ ↦ zero_le_one
    linarith
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have h2n1 : 1 ≤ 2 * n := by omega
    rw [integral_pow_shimorinRadialMeasure ν hν hn1,
      integral_pow_shimorinRadialMeasure ν hν h2n1]
    have harg : (((2 * n : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 := by push_cast; ring
    rw [harg]
    have hf1_pos : 0 < harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2) :=
      harmonicBernsteinTransform_pos ν hν.ne_zero (by positivity)
    have hf2_pos : 0 < harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2) :=
      harmonicBernsteinTransform_pos ν hν.ne_zero (by positivity)
    have hineq := harmonicBernsteinTransform_add_half_le_two_mul_cases ν hn1
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc
      (1 : ℝ)
          = (harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2))⁻¹ *
              harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2) :=
            (inv_mul_cancel₀ hf2_pos.ne').symm
      _ ≤ (harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2))⁻¹ *
            (2 * harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hf2_pos.le)
      _ = 2 * (2 * harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2))⁻¹ *
            (2 * harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2)) := by
          field_simp

/-- Under `IsPelaezRattyaWick ν`, `shimorinRadialMeasure ν` is a `Complex.IsDhatWeight`. -/
theorem isDhatWeight_shimorinRadialMeasure (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) :
    IsDhatWeight (shimorinRadialMeasure ν) :=
  isDhatWeight_of_moment_le_mul_two
    (fun _ hr ↦ shimorinRadialMeasure_Ico_pos ν hν hr)
    (fun n _ ↦ integral_pow_shimorinRadialMeasure_le_two_mul ν hν n)

end ShimorinRadialMeasure

/-! ### 3. Radial Bergman representation of Shimorin-type kernels -/

section RadialBergmanRepresentation

/-- Under `IsPelaezRattyaWick ν`, the reproducing kernel of
`radialDiskMeasure (shimorinRadialMeasure ν)` agrees with `shimorinKernel ν` on
`Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`. -/
theorem measureBergmanKernel_shimorinRadialMeasure (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    measureBergmanKernel (radialDiskMeasure (shimorinRadialMeasure ν)) z w =
      shimorinKernel ν z w := by
  have hsumK := hasSum_measureBergmanKernel_radialDiskMeasure
    (ω := shimorinRadialMeasure ν) (fun _ hr ↦ shimorinRadialMeasure_Ico_pos ν hν hr) hz hw
  have hsumS := hasSum_shimorinKernel ν hz hw
  refine hsumK.unique (hsumS.congr_fun fun n ↦ ?_)
  have hmom := two_mul_integral_pow_odd_shimorinRadialMeasure ν hν n
  have hinv : ((2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂(shimorinRadialMeasure ν))⁻¹ : ℝ) =
      harmonicBernsteinTransform ν ((n : ℝ) + 1) := by
    rw [hmom, inv_inv]
  have hinvC :
      ((2 : ℂ) * ((∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂(shimorinRadialMeasure ν) : ℝ) : ℂ))⁻¹ =
        (harmonicBernsteinTransform ν ((n : ℝ) + 1) : ℂ) := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hinv
    simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using this
  rw [hinvC]

/-- Any radial Borel measure `ω` finite on `[0, 1)` with positive tails whose radial Bergman kernel
equals `shimorinKernel ν` on `Metric.ball (0 : ℂ) 1` has odd radial moments
`2 * ∫ r in Set.Ico 0 1, r ^ (2 * n + 1) ∂ω = (harmonicBernsteinTransform ν ((n : ℝ) + 1))⁻¹`. -/
theorem two_mul_integral_pow_odd_eq_of_measureBergmanKernel_eq_shimorinKernel
    (ν : Measure unitInterval) [IsFiniteMeasure ν] {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    (hker : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      measureBergmanKernel (radialDiskMeasure ω) z w = shimorinKernel ν z w)
    (n : ℕ) :
    2 * (∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω) =
      (harmonicBernsteinTransform ν ((n : ℝ) + 1))⁻¹ := by
  have _hrkhs : IsBergmanRKHS (radialDiskMeasure ω) := isBergmanRKHS_of_radialDiskMeasure hpos
  let c : ℕ → ℝ := fun k ↦ (2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * k + 1) ∂ω)⁻¹
  have hsumS : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      HasSum
        (fun k : ℕ ↦ (harmonicBernsteinTransform ν ((k : ℝ) + 1) : ℂ) * (z * star w) ^ k)
        (measureBergmanKernel (radialDiskMeasure ω) z w) := fun z hz w hw ↦ by
    rw [hker z hz w hw]
    exact hasSum_shimorinKernel ν hz hw
  have hsumK : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (c k : ℂ) * (z * star w) ^ k)
        (measureBergmanKernel (radialDiskMeasure ω) z w) := fun z hz w hw ↦ by
    refine (hasSum_measureBergmanKernel_radialDiskMeasure hpos hz hw).congr_fun fun k ↦ ?_
    simp [c]
  have hIdS := integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum hsumS n
  have hIdK := integral_norm_pow_eq_one_of_measureBergmanKernel_eq_tsum hsumK n
  have hI_ne : (∫ w : ℂ, ‖w‖ ^ (2 * n) ∂(radialDiskMeasure ω)) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hIdS
    exact zero_ne_one hIdS
  have heq_inv : c n = harmonicBernsteinTransform ν ((n : ℝ) + 1) :=
    mul_right_cancel₀ hI_ne (hIdK.trans hIdS.symm)
  have hinv := congrArg Inv.inv heq_inv
  simpa only [c, inv_inv] using hinv

/-- **Automatic $\widehat{\mathcal{D}}$-weight property**: EVERY Borel measure `ω` finite on
`[0, 1)` with `∀ r ∈ Set.Ioo 0 1, 0 < ω (Set.Ico r 1)` whose radial Bergman kernel agrees with
`shimorinKernel ν` on `Metric.ball (0 : ℂ) 1` is automatically a `Complex.IsDhatWeight`. -/
theorem isDhatWeight_of_measureBergmanKernel_eq_shimorinKernel
    (ν : Measure unitInterval) [IsFiniteMeasure ν] {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    (hker : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      measureBergmanKernel (radialDiskMeasure ω) z w = shimorinKernel ν z w) :
    IsDhatWeight ω := by
  have hodd : ∀ k : ℕ, ∫ r in Ico (0 : ℝ) 1, r ^ (2 * k + 1) ∂ω =
      (2 * harmonicBernsteinTransform ν ((k : ℝ) + 1))⁻¹ := fun k ↦ by
    have h := two_mul_integral_pow_odd_eq_of_measureBergmanKernel_eq_shimorinKernel ν hpos hker k
    calc
      (∫ r in Ico (0 : ℝ) 1, r ^ (2 * k + 1) ∂ω)
          = 2⁻¹ * (2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * k + 1) ∂ω) := by ring
      _ = 2⁻¹ * (harmonicBernsteinTransform ν ((k : ℝ) + 1))⁻¹ := by rw [h]
      _ = (2 * harmonicBernsteinTransform ν ((k : ℝ) + 1))⁻¹ := (mul_inv _ _).symm
  have hint_pow : ∀ k : ℕ, IntegrableOn (fun r : ℝ ↦ r ^ k) (Ico (0 : ℝ) 1) ω := fun k ↦ by
    refine (integrable_const (1 : ℝ)).mono' (continuous_pow k).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg hr.1 k)]
    exact pow_le_one₀ hr.1 hr.2.le
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h := two_mul_integral_pow_odd_eq_of_measureBergmanKernel_eq_shimorinKernel ν hpos hker 0
    rw [h0, harmonicBernsteinTransform_zero_measure, inv_zero] at h
    have hpos_mom : 0 < ∫ r in Ico (0 : ℝ) 1, r ^ 1 ∂ω := by
      let ω₀ := ω.restrict (Ico (0 : ℝ) 1)
      have hsub : Ico (1 / 2 : ℝ) 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left (by norm_num)
      have h12_pos : 0 < ω₀.real (Ico (1 / 2 : ℝ) 1) := by
        have hne : ω₀ (Ico (1 / 2 : ℝ) 1) ≠ 0 := by
          rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub]
          exact (hpos (1 / 2) (by norm_num)).ne'
        exact ENNReal.toReal_pos hne (measure_ne_top _ _)
      have hint_ω₀ : Integrable (fun r : ℝ ↦ r ^ 1) ω₀ := hint_pow 1
      calc
        0 < (1 / 2 : ℝ) * ω₀.real (Ico (1 / 2 : ℝ) 1) := by positivity
        _ = ∫ _r in Ico (1 / 2 : ℝ) 1, (1 / 2 : ℝ) ∂ω₀ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ r in Ico (1 / 2 : ℝ) 1, r ^ 1 ∂ω₀ := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                hint_ω₀.integrableOn measurableSet_Ico fun r hr ↦ ?_
              simpa using hr.1
        _ ≤ ∫ r, r ^ 1 ∂ω₀ :=
              setIntegral_le_integral hint_ω₀
                ((ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ pow_nonneg hr.1 1)
    linarith
  have hmom_anti : ∀ i j : ℕ, i ≤ j →
      (∫ r in Ico (0 : ℝ) 1, r ^ j ∂ω) ≤ ∫ r in Ico (0 : ℝ) 1, r ^ i ∂ω := fun i j hij ↦
    setIntegral_mono_on (hint_pow j) (hint_pow i) measurableSet_Ico fun r hr ↦
      pow_le_pow_of_le_one hr.1 hr.2.le hij
  let νk : ℕ → ℝ := fun k ↦ ∫ t : unitInterval, (t : ℝ) ^ k ∂ν
  have hνk_anti : Antitone νk := fun i j hij ↦
    integral_mono
      ((continuous_subtype_val.pow j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_subtype_val.pow i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun t ↦ pow_le_pow_of_le_one t.2.1 t.2.2 hij
  have hνk_nn : ∀ k : ℕ, 0 ≤ νk k := fun k ↦ integral_nonneg fun t ↦ pow_nonneg t.2.1 k
  refine isDhatWeight_of_moment_le_mul_two hpos (C := 3) fun n hn ↦ ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- Even `n = 2 * m` with `m ≥ 1`
    have hm1 : 1 ≤ m := by omega
    have hstep1 : (∫ r in Ico (0 : ℝ) 1, r ^ (2 * m) ∂ω) ≤
        ∫ r in Ico (0 : ℝ) 1, r ^ (2 * (m - 1) + 1) ∂ω :=
      hmom_anti (2 * (m - 1) + 1) (2 * m) (by omega)
    have hstep2 : (∫ r in Ico (0 : ℝ) 1, r ^ (2 * (2 * m) + 1) ∂ω) ≤
        ∫ r in Ico (0 : ℝ) 1, r ^ (2 * (2 * m)) ∂ω :=
      hmom_anti (2 * (2 * m)) (2 * (2 * m) + 1) (by omega)
    have hf3 : harmonicBernsteinTransform ν (((2 * m : ℕ) : ℝ) + 1) ≤
        3 * harmonicBernsteinTransform ν (((m - 1 : ℕ) : ℝ) + 1) := by
      rw [harmonicBernsteinTransform_natCast_add_one ν (2 * m),
        harmonicBernsteinTransform_natCast_add_one ν (m - 1)]
      have hm_sub : m - 1 + 1 = m := by omega
      rw [hm_sub]
      have hsplit1 : 2 * m + 1 = m + m + 1 := by omega
      rw [hsplit1, Finset.sum_range_succ, Finset.sum_range_add]
      have hmid : ∑ j ∈ Finset.range m, νk (m + j) ≤ ∑ j ∈ Finset.range m, νk j :=
        Finset.sum_le_sum fun j _ ↦ hνk_anti (by omega)
      have hlast : νk (m + m) ≤ ∑ j ∈ Finset.range m, νk j := by
        have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        calc
          νk (m + m) ≤ νk 0 := hνk_anti (by omega)
          _ ≤ ∑ j ∈ Finset.range m, νk j :=
              Finset.single_le_sum (fun j _ ↦ hνk_nn j) h0_mem
      linarith
    have hodd_bound : (∫ r in Ico (0 : ℝ) 1, r ^ (2 * (m - 1) + 1) ∂ω) ≤
        3 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * (2 * m) + 1) ∂ω := by
      rw [hodd (m - 1), hodd (2 * m)]
      have hf1_pos := harmonicBernsteinTransform_pos ν hν_ne
        (by positivity : 0 < ((m - 1 : ℕ) : ℝ) + 1)
      have hf2_pos := harmonicBernsteinTransform_pos ν hν_ne
        (by positivity : 0 < ((2 * m : ℕ) : ℝ) + 1)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc
        (1 : ℝ)
            = (harmonicBernsteinTransform ν (((2 * m : ℕ) : ℝ) + 1))⁻¹ *
                harmonicBernsteinTransform ν (((2 * m : ℕ) : ℝ) + 1) :=
              (inv_mul_cancel₀ hf2_pos.ne').symm
        _ ≤ (harmonicBernsteinTransform ν (((2 * m : ℕ) : ℝ) + 1))⁻¹ *
              (3 * harmonicBernsteinTransform ν (((m - 1 : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hf3 (inv_nonneg.mpr hf2_pos.le)
        _ = 3 * (2 * harmonicBernsteinTransform ν (((2 * m : ℕ) : ℝ) + 1))⁻¹ *
              (2 * harmonicBernsteinTransform ν (((m - 1 : ℕ) : ℝ) + 1)) := by
            field_simp
    exact hstep1.trans (hodd_bound.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity)))
  · -- Odd `n = 2 * m + 1`
    have hstep2 : (∫ r in Ico (0 : ℝ) 1, r ^ (2 * (2 * m + 1) + 1) ∂ω) ≤
        ∫ r in Ico (0 : ℝ) 1, r ^ (2 * (2 * m + 1)) ∂ω :=
      hmom_anti (2 * (2 * m + 1)) (2 * (2 * m + 1) + 1) (by omega)
    have hf2 : harmonicBernsteinTransform ν (((2 * m + 1 : ℕ) : ℝ) + 1) ≤
        3 * harmonicBernsteinTransform ν ((m : ℝ) + 1) := by
      rw [harmonicBernsteinTransform_natCast_add_one ν (2 * m + 1),
        harmonicBernsteinTransform_natCast_add_one ν m]
      have hsplit : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hmid : ∑ j ∈ Finset.range (m + 1), νk (m + 1 + j) ≤ ∑ j ∈ Finset.range (m + 1), νk j :=
        Finset.sum_le_sum fun j _ ↦ hνk_anti (by omega)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1), νk j :=
        Finset.sum_nonneg fun j _ ↦ hνk_nn j
      linarith
    have hodd_bound : (∫ r in Ico (0 : ℝ) 1, r ^ (2 * m + 1) ∂ω) ≤
        3 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * (2 * m + 1) + 1) ∂ω := by
      rw [hodd m, hodd (2 * m + 1)]
      have hf1_pos := harmonicBernsteinTransform_pos ν hν_ne
        (by positivity : 0 < (m : ℝ) + 1)
      have hf2_pos := harmonicBernsteinTransform_pos ν hν_ne
        (by positivity : 0 < ((2 * m + 1 : ℕ) : ℝ) + 1)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc
        (1 : ℝ)
            = (harmonicBernsteinTransform ν (((2 * m + 1 : ℕ) : ℝ) + 1))⁻¹ *
                harmonicBernsteinTransform ν (((2 * m + 1 : ℕ) : ℝ) + 1) :=
              (inv_mul_cancel₀ hf2_pos.ne').symm
        _ ≤ (harmonicBernsteinTransform ν (((2 * m + 1 : ℕ) : ℝ) + 1))⁻¹ *
              (3 * harmonicBernsteinTransform ν ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hf2 (inv_nonneg.mpr hf2_pos.le)
        _ = 3 * (2 * harmonicBernsteinTransform ν (((2 * m + 1 : ℕ) : ℝ) + 1))⁻¹ *
              (2 * harmonicBernsteinTransform ν ((m : ℝ) + 1)) := by
            field_simp
    exact hodd_bound.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))

/-- **Radial Bergman representation theorem**: for any finite Borel measure `ν` on `unitInterval`,
there exists a finite Borel measure `ω` concentrated on `Set.Ico (0 : ℝ) 1` with positive tails
`∀ r ∈ Set.Ioo 0 1, 0 < ω (Set.Ico r 1)` such that
`measureBergmanKernel (radialDiskMeasure ω) z w = shimorinKernel ν z w` for all
`z, w ∈ Metric.ball (0 : ℂ) 1` if and only if `IsPelaezRattyaWick ν` holds. -/
theorem exists_radialDiskMeasure_bergmanKernel_eq_shimorinKernel_iff
    (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    (∃ ω : Measure ℝ,
        ω (Ico (0 : ℝ) 1)ᶜ = 0 ∧
        IsFiniteMeasure ω ∧
        (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
          measureBergmanKernel (radialDiskMeasure ω) z w = shimorinKernel ν z w) ↔
      IsPelaezRattyaWick ν := by
  constructor
  · rintro ⟨ω, _, hω_fin, hpos, hker⟩
    have _hrkhs : IsBergmanRKHS (radialDiskMeasure ω) := isBergmanRKHS_of_radialDiskMeasure hpos
    have hsum : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        HasSum
          (fun n : ℕ ↦ (harmonicBernsteinTransform ν ((n : ℝ) + 1) : ℂ) * (z * star w) ^ n)
          (measureBergmanKernel (radialDiskMeasure ω) z w) := fun z hz w hw ↦ by
      rw [hker z hz w hw]
      exact hasSum_shimorinKernel ν hz hw
    exact (isPelaezRattyaWick_iff_tendsto_harmonicBernsteinTransform ν).mpr
      (tendsto_atTop_of_measureBergmanKernel_eq_tsum hsum)
  · intro hν
    exact ⟨shimorinRadialMeasure ν,
      shimorinRadialMeasure_compl_Ico ν hν,
      inferInstance,
      fun _ hr ↦ shimorinRadialMeasure_Ico_pos ν hν hr,
      fun _ hz _ hw ↦ measureBergmanKernel_shimorinRadialMeasure ν hν hz hw⟩

/-- **$\widehat{\mathcal{D}}$-weight radial Bergman representation theorem**: for any finite Borel
measure `ν` on `unitInterval`, there exists a finite `Complex.IsDhatWeight` measure `ω`
concentrated on `Set.Ico (0 : ℝ) 1` with positive tails whose radial Bergman kernel equals
`shimorinKernel ν` on `Metric.ball (0 : ℂ) 1` if and only if `IsPelaezRattyaWick ν` holds. -/
theorem exists_dhatWeight_bergmanKernel_eq_shimorinKernel_iff
    (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    (∃ ω : Measure ℝ,
        ω (Ico (0 : ℝ) 1)ᶜ = 0 ∧
        IsFiniteMeasure ω ∧
        (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) ∧
        IsDhatWeight ω ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
          measureBergmanKernel (radialDiskMeasure ω) z w = shimorinKernel ν z w) ↔
      IsPelaezRattyaWick ν := by
  constructor
  · rintro ⟨ω, hsupp, hfin, hpos, _, hker⟩
    exact (exists_radialDiskMeasure_bergmanKernel_eq_shimorinKernel_iff ν).mp
      ⟨ω, hsupp, hfin, hpos, hker⟩
  · intro hν
    exact ⟨shimorinRadialMeasure ν,
      shimorinRadialMeasure_compl_Ico ν hν,
      inferInstance,
      fun _ hr ↦ shimorinRadialMeasure_Ico_pos ν hν hr,
      isDhatWeight_shimorinRadialMeasure ν hν,
      fun _ hz _ hw ↦ measureBergmanKernel_shimorinRadialMeasure ν hν hz hw⟩

end RadialBergmanRepresentation

/-! ### 4. General Bergman kernel characterization -/

section BergmanKernelCharacterization

/-- **Characterization of Shimorin-type Bergman kernels**: for any finite Borel measure `ν` on
`unitInterval`, `shimorinKernel ν` is the reproducing kernel of a weighted Bergman space on the
unit disc (`Complex.IsBergmanKernel (shimorinKernel ν)`) if and only if `ν` satisfies the
Peláez–Rättyä–Wick condition `IsPelaezRattyaWick ν`. -/
theorem isBergmanKernel_shimorinKernel_iff (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    IsBergmanKernel (shimorinKernel ν) ↔ IsPelaezRattyaWick ν := by
  rw [isBergmanKernel_iff]
  constructor
  · rintro ⟨μ, hRKHS, hker⟩
    have hsum : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        HasSum
          (fun n : ℕ ↦ (harmonicBernsteinTransform ν ((n : ℝ) + 1) : ℂ) * (z * star w) ^ n)
          (measureBergmanKernel μ z w) := fun z hz w hw ↦ by
      rw [hker z hz w hw]
      exact hasSum_shimorinKernel ν hz hw
    exact (isPelaezRattyaWick_iff_tendsto_harmonicBernsteinTransform ν).mpr
      (tendsto_atTop_of_measureBergmanKernel_eq_tsum hsum)
  · intro hν
    obtain ⟨ω, _, hfin, hpos, hker⟩ :=
      (exists_radialDiskMeasure_bergmanKernel_eq_shimorinKernel_iff ν).mpr hν
    exact ⟨radialDiskMeasure ω, isBergmanRKHS_of_radialDiskMeasure hpos, hker⟩

/-- The Shimorin-type kernel of `Measure.dirac (0 : unitInterval)` (the Hardy/Szegő reproducing
kernel `(1 - z * star w)⁻¹`) is not a Bergman kernel on the unit disc. -/
theorem not_isBergmanKernel_shimorinKernel_dirac_zero :
    ¬ IsBergmanKernel (shimorinKernel (Measure.dirac (0 : unitInterval))) := by
  rw [isBergmanKernel_shimorinKernel_iff]
  exact not_isPelaezRattyaWick_dirac_zero

/-- The Shimorin-type kernel of `Measure.dirac (1 : unitInterval)` (the classical unweighted
Bergman kernel `(1 - z * star w) ^ (-2 : ℤ)`) is a Bergman kernel on the unit disc. -/
theorem isBergmanKernel_shimorinKernel_dirac_one :
    IsBergmanKernel (shimorinKernel (Measure.dirac (1 : unitInterval))) := by
  rw [isBergmanKernel_shimorinKernel_iff]
  exact isPelaezRattyaWick_dirac_one

end BergmanKernelCharacterization

end Papers.arxiv_2604_10464

end
