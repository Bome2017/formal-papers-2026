module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aanjaneya Kumar, James Holehouse,
   "Branching under First-Passage Resetting", arXiv:2605.16693 (v1),
   https://arxiv.org/abs/2605.16693v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_16693/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2605_16693.TimeDependentKL
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import PaperLib.Analysis.SpecialFunctions.LambertWBranches
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Yield–Delay Trade-Off, Modified Bessel Moment–Laplace Transform, and Lambert $W$ Optimization

Formalization of the drift-diffusion yield–delay optimization theory from Aanjaneya Kumar and
James Holehouse, "Branching under First-Passage Resetting" (`arXiv:2605.16693v1`, Main Text
Eqs. 15--16, Figure 3(c) parameter benchmarks, and Supplemental Material Section S3), proved
under standard Lean axioms:

1. **Modified Bessel moment–Laplace integral and power-law Euler–Lotka equation**: evaluates
   `∫ t in Ioi 0, t^(ν - 1) * exp (-A * t - B / t)` in terms of `Real.besselK` and derives the
   moment–Laplace transform and generalized Euler–Lotka equation for `inverseGaussianMeasure`.
2. **Linear yield (`β = 1`) exact Lambert $W$ solution**: evaluates the first moment–Laplace
   transform via `Real.besselK_one_half`, defines `driftDiffusionLinearGrowth`, and proves its
   unique characterization of the generalized Euler–Lotka growth rate.
3. **Global analytical threshold optimization, stochasticity monotonicity, and deterministic
   limits**: defines `driftDiffusionOptimalL` and `driftDiffusionOptimalGrowth`, computes the
   exact derivative and stationarity law of `driftDiffusionLinearGrowth`, establishes strict
   global optimality over `0 < L`, proves strict monotonicity of `L_*` and strict antitonicity of
   `λ_*` with respect to diffusivity `D`, and establishes `D → 0+` convergence.
4. **Numerical parameter brackets**: verifies tight rational interval enclosures for `m₀ = 5`,
   `v_d = 1`, and `D ∈ {0, 1, 5}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16693

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology

/-! ### 1. Modified Bessel Moment–Laplace Integral & Power-Law Drift–Diffusion Euler–Lotka -/

section BesselMomentLaplace

private lemma besselChangeOfVars_congr {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ν : ℝ)
    {u : ℝ} (hu : 0 < u) :
    |√(B / A)| • ((√(B / A) * u) ^ (ν - 1) *
        Real.exp (-A * (√(B / A) * u) - B / (√(B / A) * u))) =
      (B / A) ^ (ν / 2) * (u ^ (ν - 1) * Real.exp (-(2 * √(A * B) / 2) * (u + u⁻¹))) := by
  set c := √(B / A)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hB hA)
  have hAc : A * c = √(A * B) := by
    calc A * c = √(A ^ 2) * √(B / A) := by rw [Real.sqrt_sq hA.le]
      _ = √(A ^ 2 * (B / A)) := (Real.sqrt_mul (sq_nonneg A) (B / A)).symm
      _ = √(A * B) := by congr 1; field_simp [hA.ne']
  have hBc : B / c = √(A * B) := by
    calc B / c = √(B ^ 2) / √(B / A) := by rw [Real.sqrt_sq hB.le]
      _ = √(B ^ 2 / (B / A)) := (Real.sqrt_div (sq_nonneg B) (B / A)).symm
      _ = √(A * B) := by congr 1; field_simp [hA.ne', hB.ne']
  have hc_pow : c * c ^ (ν - 1) = (B / A) ^ (ν / 2) := by
    calc c * c ^ (ν - 1) = c ^ (1 : ℝ) * c ^ (ν - 1) := by rw [Real.rpow_one]
      _ = c ^ (1 + (ν - 1)) := (Real.rpow_add hc 1 (ν - 1)).symm
      _ = ((B / A) ^ (1 / 2 : ℝ)) ^ ν := by rw [add_sub_cancel]; dsimp [c]; rw [Real.sqrt_eq_rpow]
      _ = (B / A) ^ (ν / 2) := by rw [← Real.rpow_mul (div_pos hB hA).le]; congr 1; ring
  have hexp : -A * (c * u) - B / (c * u) = -(2 * √(A * B) / 2) * (u + u⁻¹) := by
    rw [show -A * (c * u) - B / (c * u) = -(A * c) * u - (B / c) * u⁻¹ by
      rw [div_mul_eq_div_div, div_eq_mul_inv]; ring, hAc, hBc]; ring
  rw [smul_eq_mul, abs_of_pos hc, Real.mul_rpow hc.le hu.le, hexp, ← mul_assoc, ← mul_assoc,
    hc_pow, mul_assoc]

/-- Closed-form modified Bessel integral identity on `(0, ∞)` for `0 < A`, `0 < B`, `ν : ℝ`. -/
theorem integral_Ioi_rpow_mul_exp_neg_sub_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ν : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-A * t - B / t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-A * t - B / t)) =
        2 * (B / A) ^ (ν / 2) * Real.besselK ν (2 * √(A * B)) := by
  set c := √(B / A)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hB hA)
  have hx : 0 < 2 * √(A * B) := by positivity
  have himg : (fun u : ℝ ↦ c * u) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ mul_pos hc hu,
      fun ht ↦ ⟨t / c, div_pos ht hc, mul_div_cancel₀ t hc.ne'⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ c * u) c (Ioi 0) u :=
    fun u _ ↦ (by simpa using (hasDerivAt_id u).const_mul c :
      HasDerivAt (fun u : ℝ ↦ c * u) c u).hasDerivWithinAt
  have hinj := (mul_right_injective₀ hc.ne').injOn (s := Ioi 0)
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact IntegrableOn.congr_fun
      ((Real.integrableOn_bassetMacdonald ν hx).const_mul ((B / A) ^ (ν / 2)))
      (fun u hu ↦ (besselChangeOfVars_congr hA hB ν hu).symm) measurableSet_Ioi
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ besselChangeOfVars_congr hA hB ν hu),
      integral_const_mul, Real.besselK_eq_basset_integral ν hx]; ring

/-- Integrability on `(0, ∞)` of `t ↦ t^(ν - 1) * exp (-A * t - B / t)` for `0 < A`, `0 < B`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_sub_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ν : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-A * t - B / t)) (Ioi 0) :=
  (integral_Ioi_rpow_mul_exp_neg_sub_div hA hB ν).1

private lemma igPowerLaw_integrand_eq {L v_d D : ℝ} (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D)
    (β lam : ℝ) {t : ℝ} (ht : 0 < t) :
    inverseGaussianPDFReal (L / v_d) (L ^ 2 / (2 * D)) t * (t ^ β * Real.exp (-lam * t)) =
      (L * Real.exp (v_d * L / (2 * D)) / (2 * √(Real.pi * D))) *
        (t ^ ((β - 1 / 2) - 1) *
          Real.exp (-((v_d ^ 2 + 4 * D * lam) / (4 * D)) * t - (L ^ 2 / (4 * D)) / t)) := by
  rw [inverseGaussianPDFReal_of_pos (div_pos hL hv) (by positivity) ht]
  have hsqrt : √((L ^ 2 / (2 * D)) / (2 * Real.pi * t ^ 3)) =
      (L / (2 * √(Real.pi * D))) * t ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (L / (2 * √(Real.pi * D))) * t ^ (-(3 / 2 : ℝ)))]
    congr 1
    have ht_pow : (t ^ (-(3 / 2 : ℝ))) ^ 2 = (t ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast (t ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul ht.le,
        show -(3 / 2 : ℝ) * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg ht.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [mul_pow, ht_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi * D)]
    field_simp [hD.ne', Real.pi_pos.ne', ht.ne']
  have hexp : -((L ^ 2 / (2 * D)) * (t - L / v_d) ^ 2) / (2 * (L / v_d) ^ 2 * t) + (-lam * t) =
      v_d * L / (2 * D) + (-((v_d ^ 2 + 4 * D * lam) / (4 * D)) * t - (L ^ 2 / (4 * D)) / t) := by
    field_simp [hv.ne', hD.ne', ht.ne']; ring
  have hrpow : t ^ (-(3 / 2 : ℝ)) * t ^ β = t ^ ((β - 1 / 2) - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [hsqrt]
  calc (L / (2 * √(Real.pi * D)) * t ^ (-(3 / 2 : ℝ))) *
        Real.exp (-((L ^ 2 / (2 * D)) * (t - L / v_d) ^ 2) / (2 * (L / v_d) ^ 2 * t)) *
        (t ^ β * Real.exp (-lam * t))
      = (L / (2 * √(Real.pi * D))) * (t ^ (-(3 / 2 : ℝ)) * t ^ β) *
          (Real.exp (-((L ^ 2 / (2 * D)) * (t - L / v_d) ^ 2) / (2 * (L / v_d) ^ 2 * t)) *
            Real.exp (-lam * t)) := by ring
    _ = (L * Real.exp (v_d * L / (2 * D)) / (2 * √(Real.pi * D))) * (t ^ ((β - 1 / 2) - 1) *
          Real.exp (-((v_d ^ 2 + 4 * D * lam) / (4 * D)) * t - (L ^ 2 / (4 * D)) / t)) := by
        rw [hrpow, ← Real.exp_add, hexp, Real.exp_add]; ring

/-- Closed-form modified Bessel moment–Laplace transform for a drift–diffusion first-passage time
`inverseGaussianMeasure (L / v_d) (L^2 / (2 * D))` with power-law weight `t^β`. -/
theorem driftDiffusion_powerLaw_momentLaplace {L v_d D : ℝ}
    (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) (β : ℝ) {lam : ℝ}
    (hlam : -(v_d ^ 2 / (4 * D)) < lam) :
    Integrable (fun t : ℝ ↦ t ^ β * Real.exp (-lam * t))
        (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) ∧
      (∫ t, t ^ β * Real.exp (-lam * t) ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) =
        (L * Real.exp (v_d * L / (2 * D)) / √(Real.pi * D)) *
          (L ^ 2 / (v_d ^ 2 + 4 * D * lam)) ^ ((β - 1 / 2) / 2) *
          Real.besselK (β - 1 / 2) (L / (2 * D) * √(v_d ^ 2 + 4 * D * lam)) := by
  have hR2 : 0 < v_d ^ 2 + 4 * D * lam := by
    nlinarith [mul_lt_mul_of_pos_left hlam (by positivity : 0 < 4 * D),
      div_mul_cancel₀ (v_d ^ 2) (by positivity : (4 * D) ≠ 0)]
  set A := (v_d ^ 2 + 4 * D * lam) / (4 * D)
  set B := L ^ 2 / (4 * D)
  set F : ℝ → ℝ := fun t ↦
    inverseGaussianPDFReal (L / v_d) (L ^ 2 / (2 * D)) t * (t ^ β * Real.exp (-lam * t))
  have hind : F = (Ioi 0).indicator F := by
    ext t; rcases le_or_gt t 0 with ht | ht
    · dsimp [F]; rw [indicator_of_notMem (by simp [ht]), inverseGaussianPDFReal_of_nonpos ht,
        zero_mul]
    · rw [indicator_of_mem ht]
  have hBessel := integral_Ioi_rpow_mul_exp_neg_sub_div (div_pos hR2 (by positivity) : 0 < A)
    (div_pos (sq_pos_of_pos hL) (by positivity) : 0 < B) (β - 1 / 2)
  refine ⟨?_, ?_⟩
  · rw [integrable_inverseGaussianMeasure_iff]; simp only [smul_eq_mul]; change Integrable F
    rw [hind, integrable_indicator_iff measurableSet_Ioi]
    exact IntegrableOn.congr_fun
      (hBessel.1.const_mul (L * Real.exp (v_d * L / (2 * D)) / (2 * √(Real.pi * D))))
      (fun t ht ↦ (igPowerLaw_integrand_eq hL hv hD β lam ht).symm) measurableSet_Ioi
  · rw [integral_inverseGaussianMeasure_eq]; simp only [smul_eq_mul]; change ∫ t, F t = _
    rw [hind, integral_indicator measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ igPowerLaw_integrand_eq hL hv hD β lam ht), integral_const_mul, hBessel.2]
    have hBA : B / A = L ^ 2 / (v_d ^ 2 + 4 * D * lam) := by
      dsimp [A, B]; field_simp [hD.ne', hR2.ne']
    have h2AB : 2 * √(A * B) = L / (2 * D) * √(v_d ^ 2 + 4 * D * lam) := by
      have hAB : A * B = ((L / (4 * D)) * √(v_d ^ 2 + 4 * D * lam)) ^ 2 := by
        dsimp [A, B]; rw [mul_pow, Real.sq_sqrt hR2.le]; field_simp [hD.ne']
      rw [hAB, Real.sqrt_sq (by positivity)]; ring
    rw [hBA, h2AB]; ring

/-- Equivalence between the power-law drift–diffusion Euler–Lotka equation and the modified
Bessel characteristic equation for `-(v_d^2 / (4 * D)) < lam`. -/
theorem driftDiffusion_powerLaw_eulerLotka_iff {m₀ L v_d D : ℝ}
    (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) (β : ℝ) {lam : ℝ}
    (hlam : -(v_d ^ 2 / (4 * D)) < lam) :
    m₀ * (∫ t, t ^ β * Real.exp (-lam * t)
        ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) = 1 ↔
      (m₀ * L * Real.exp (v_d * L / (2 * D)) / √(Real.pi * D)) *
        (L ^ 2 / (v_d ^ 2 + 4 * D * lam)) ^ ((β - 1 / 2) / 2) *
        Real.besselK (β - 1 / 2) (L / (2 * D) * √(v_d ^ 2 + 4 * D * lam)) = 1 := by
  rw [(driftDiffusion_powerLaw_momentLaplace hL hv hD β hlam).2,
    ← mul_assoc, ← mul_assoc, mul_div_assoc', ← mul_assoc]

/-- Bridge from `IsGenEulerLotka` on `inverseGaussianMeasure (L / v_d) (L^2 / (2 * D))` with
power-law yield `t ↦ m₀ * t^β` to the modified Bessel characteristic equation. -/
theorem isGenEulerLotka_driftDiffusion_powerLaw_iff {m₀ L v_d D : ℝ}
    (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) (β : ℝ) {lam : ℝ}
    (hlam : -(v_d ^ 2 / (4 * D)) < lam) :
    IsGenEulerLotka (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D)))
        (fun t ↦ m₀ * t ^ β) lam ↔
      (m₀ * L * Real.exp (v_d * L / (2 * D)) / √(Real.pi * D)) *
        (L ^ 2 / (v_d ^ 2 + 4 * D * lam)) ^ ((β - 1 / 2) / 2) *
        Real.besselK (β - 1 / 2) (L / (2 * D) * √(v_d ^ 2 + 4 * D * lam)) = 1 := by
  rw [isGenEulerLotka_iff,
    show (fun t : ℝ ↦ Real.exp (-lam * t) * (m₀ * t ^ β)) =
      fun t : ℝ ↦ m₀ * (t ^ β * Real.exp (-lam * t)) from funext fun _ ↦ by ring,
    integral_const_mul, driftDiffusion_powerLaw_eulerLotka_iff hL hv hD β hlam]

end BesselMomentLaplace

/-! ### 2. Linear Yield (`β = 1`) First Moment–Laplace Transform & Exact Lambert $W$ Solution -/

section LinearYieldLambertW

/-- First moment–Laplace transform `∫ t, t * exp (-lam * t) ∂IG` for the drift–diffusion
first-passage law, obtained from the modified Bessel formula at `β = 1` via `besselK_one_half`. -/
theorem driftDiffusion_linearYield_firstMomentLaplace {L v_d D : ℝ}
    (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) {lam : ℝ}
    (hlam : -(v_d ^ 2 / (4 * D)) < lam) :
    Integrable (fun t : ℝ ↦ t * Real.exp (-lam * t))
        (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) ∧
      (∫ t, t * Real.exp (-lam * t) ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) =
        (L / √(v_d ^ 2 + 4 * D * lam)) *
          Real.exp ((L / (2 * D)) * (v_d - √(v_d ^ 2 + 4 * D * lam))) := by
  set μ_IG := inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))
  have hβ1 := driftDiffusion_powerLaw_momentLaplace hL hv hD 1 hlam
  have hae : (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-lam * t)) =ᵐ[μ_IG]
      fun t : ℝ ↦ t * Real.exp (-lam * t) := by
    filter_upwards [ae_pos_inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))] with t _
    rw [Real.rpow_one]
  refine ⟨hβ1.1.congr hae, ?_⟩
  rw [← integral_congr_ae hae, hβ1.2]
  have hR2 : 0 < v_d ^ 2 + 4 * D * lam := by
    nlinarith [mul_lt_mul_of_pos_left hlam (by positivity : 0 < 4 * D),
      div_mul_cancel₀ (v_d ^ 2) (by positivity : (4 * D) ≠ 0)]
  set R := √(v_d ^ 2 + 4 * D * lam)
  have hR : 0 < R := Real.sqrt_pos.mpr hR2
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
    Real.besselK_one_half (by positivity : 0 < L / (2 * D) * R)]
  have hpow4 : (L ^ 2 / (v_d ^ 2 + 4 * D * lam)) ^ (1 / 4 : ℝ) = √(L / R) := by
    have hLR : L ^ 2 / (v_d ^ 2 + 4 * D * lam) = (L / R) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        Real.sq_sqrt hR2.le]
    rw [hLR, ← Real.rpow_mul (by positivity : 0 ≤ L / R),
      show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hrad : √(L / R) * √(Real.pi / (2 * (L / (2 * D) * R))) = √(Real.pi * D) / R := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ L / R),
      show (L / R) * (Real.pi / (2 * (L / (2 * D) * R))) = (√(Real.pi * D) / R) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi * D)]
        field_simp [hL.ne', hD.ne', hR.ne'],
      Real.sqrt_sq (by positivity)]
  have hpiD : √(Real.pi * D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hpow4]
  calc (L * Real.exp (v_d * L / (2 * D)) / √(Real.pi * D)) * √(L / R) *
        (√(Real.pi / (2 * (L / (2 * D) * R))) * Real.exp (-(L / (2 * D) * R)))
      = (L / √(Real.pi * D)) * (√(L / R) * √(Real.pi / (2 * (L / (2 * D) * R)))) *
          (Real.exp (v_d * L / (2 * D)) * Real.exp (-(L / (2 * D) * R))) := by ring
    _ = (L / R) * Real.exp ((L / (2 * D)) * (v_d - R)) := by
        rw [hrad, ← Real.exp_add,
          show v_d * L / (2 * D) + -(L / (2 * D) * R) = (L / (2 * D)) * (v_d - R) by ring]
        field_simp [hpiD, hR.ne']

/-- Closed-form population growth rate `λ(L)` for drift–diffusion resetting with linear offspring
yield `m(t) = m₀ * t` in terms of `Real.lambertW`. -/
noncomputable def driftDiffusionLinearGrowth (m₀ v_d D L : ℝ) : ℝ :=
  (D / L ^ 2) *
    (Real.lambertW (m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))) ^ 2 - v_d ^ 2 / (4 * D)

theorem driftDiffusionLinearGrowth_def :
    driftDiffusionLinearGrowth = fun m₀ v_d D L ↦
      (D / L ^ 2) * (Real.lambertW (m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))) ^ 2 -
        v_d ^ 2 / (4 * D) := by rfl

@[simp]
theorem driftDiffusionLinearGrowth_apply (m₀ v_d D L : ℝ) :
    driftDiffusionLinearGrowth m₀ v_d D L =
      (D / L ^ 2) * (Real.lambertW (m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))) ^ 2 -
        v_d ^ 2 / (4 * D) := by rfl

/-- `driftDiffusionLinearGrowth m₀ v_d D L` lies strictly above `-(v_d^2 / (4 * D))`. -/
theorem driftDiffusionLinearGrowth_gt_neg {m₀ v_d D L : ℝ}
    (hm₀ : 0 < m₀) (hD : 0 < D) (hL : 0 < L) :
    -(v_d ^ 2 / (4 * D)) < driftDiffusionLinearGrowth m₀ v_d D L := by
  rw [driftDiffusionLinearGrowth_apply]
  have hW := Real.lambertW_pos (by positivity :
    0 < m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))
  linarith [show 0 < (D / L ^ 2) *
    (Real.lambertW (m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))) ^ 2 by positivity]

/-- Exact characterization of the linear-yield drift–diffusion Euler–Lotka equation on
`-(v_d^2 / (4 * D)) < lam` via `driftDiffusionLinearGrowth`. -/
theorem driftDiffusion_linearYield_eulerLotka_iff {m₀ v_d D L lam : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) (hL : 0 < L)
    (hlam : -(v_d ^ 2 / (4 * D)) < lam) :
    m₀ * (∫ t, t * Real.exp (-lam * t)
        ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) = 1 ↔
      lam = driftDiffusionLinearGrowth m₀ v_d D L := by
  rw [(driftDiffusion_linearYield_firstMomentLaplace hL hv hD hlam).2,
    driftDiffusionLinearGrowth_apply]
  have hR2 : 0 < v_d ^ 2 + 4 * D * lam := by
    nlinarith [mul_lt_mul_of_pos_left hlam (by positivity : 0 < 4 * D),
      div_mul_cancel₀ (v_d ^ 2) (by positivity : (4 * D) ≠ 0)]
  set R := √(v_d ^ 2 + 4 * D * lam)
  have hR : 0 < R := Real.sqrt_pos.mpr hR2
  set y := R * L / (2 * D)
  have hy : 0 < y := by positivity
  set z := m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D))
  have hz : 0 < z := by positivity
  have hW : 0 < Real.lambertW z := Real.lambertW_pos hz
  have hlhs_eq : m₀ * ((L / R) * Real.exp ((L / (2 * D)) * (v_d - R))) =
      z / (y * Real.exp y) := by
    have hexp_split : Real.exp ((L / (2 * D)) * (v_d - R)) =
        Real.exp (v_d * L / (2 * D)) / Real.exp y := by
      rw [← Real.exp_sub]; congr 1; dsimp [y]; ring
    rw [hexp_split]; dsimp [y, z]; field_simp [hR.ne', hD.ne', hL.ne', (Real.exp_pos _).ne']
  have hy_sq : y ^ 2 = (L ^ 2 / D) * (lam + v_d ^ 2 / (4 * D)) := by
    dsimp [y, R]; rw [div_pow, mul_pow, Real.sq_sqrt hR2.le]; field_simp [hD.ne']; ring
  rw [hlhs_eq, div_eq_one_iff_eq (by positivity : y * Real.exp y ≠ 0), eq_comm,
    Real.mul_exp_eq_iff_of_nonneg hz.le y]
  refine ⟨fun hyW ↦ ?_, fun hlam_eq ↦ ?_⟩
  · have hsq : (L ^ 2 / D) * (lam + v_d ^ 2 / (4 * D)) = (Real.lambertW z) ^ 2 := by
      rw [← hy_sq, hyW]
    have hlam_add : lam + v_d ^ 2 / (4 * D) = (D / L ^ 2) * (Real.lambertW z) ^ 2 := by
      rw [← hsq]; field_simp [hD.ne', hL.ne']
    linarith
  · have hsq : y ^ 2 = (Real.lambertW z) ^ 2 := by
      rw [hy_sq, hlam_eq]; field_simp [hD.ne', hL.ne']; ring
    nlinarith [hy, hW]

/-- Existence and uniqueness of the linear-yield drift–diffusion Euler–Lotka growth rate on
`(-(v_d^2 / (4 * D)), ∞)`. -/
theorem existsUnique_driftDiffusion_linearYield_eulerLotka {m₀ v_d D L : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) (hL : 0 < L) :
    ∃! lam : ℝ, -(v_d ^ 2 / (4 * D)) < lam ∧
      m₀ * (∫ t, t * Real.exp (-lam * t)
        ∂inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) = 1 := by
  refine ⟨driftDiffusionLinearGrowth m₀ v_d D L,
    ⟨driftDiffusionLinearGrowth_gt_neg hm₀ hD hL,
      (driftDiffusion_linearYield_eulerLotka_iff hm₀ hv hD hL
        (driftDiffusionLinearGrowth_gt_neg hm₀ hD hL)).mpr rfl⟩, ?_⟩
  rintro lam ⟨hlam, hEL⟩
  exact (driftDiffusion_linearYield_eulerLotka_iff hm₀ hv hD hL hlam).mp hEL

private lemma not_integrable_linearYield_of_le {L v_d D lam : ℝ}
    (hL : 0 < L) (hv : 0 < v_d) (hD : 0 < D) (hlam : lam ≤ -(v_d ^ 2 / (4 * D))) :
    ¬ Integrable (fun t : ℝ ↦ Real.exp (-lam * t) * t)
        (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) := by
  rw [integrable_inverseGaussianMeasure_iff]; simp only [smul_eq_mul]; intro hint
  set K := L * Real.exp (v_d * L / (2 * D)) / (2 * √(Real.pi * D))
  set c := K * Real.exp (-(L ^ 2 / (4 * D)))
  have hc : 0 < c := by positivity
  have hnot : ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioi 1) := by
    rw [integrableOn_Ioi_rpow_iff zero_lt_one]; norm_num
  apply hnot
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ c * t ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Ioi 1)) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id' (Ioi 1))
      fun t (ht : 1 < t) ↦ Or.inl (by linarith))).aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun t : ℝ ↦ c * t ^ (-(1 / 2 : ℝ))) (Ioi 1) := by
    refine hint.integrableOn.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hrew := igPowerLaw_integrand_eq hL hv hD 1 lam ht0
    rw [Real.rpow_one, mul_comm t (Real.exp (-lam * t)),
      show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by norm_num] at hrew
    rw [Real.norm_of_nonneg (by positivity), hrew]
    have hR_nonpos : v_d ^ 2 + 4 * D * lam ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hlam (by positivity : 0 ≤ 4 * D),
        div_mul_cancel₀ (v_d ^ 2) (by positivity : (4 * D) ≠ 0)]
    have hexp_ge : Real.exp (-(L ^ 2 / (4 * D))) ≤
        Real.exp (-((v_d ^ 2 + 4 * D * lam) / (4 * D)) * t - (L ^ 2 / (4 * D)) / t) := by
      apply Real.exp_le_exp.mpr
      have : (v_d ^ 2 + 4 * D * lam) / (4 * D) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hR_nonpos (by positivity)
      have : (L ^ 2 / (4 * D)) / t ≤ L ^ 2 / (4 * D) := div_le_self (by positivity) (le_of_lt ht)
      nlinarith
    rw [show c * t ^ (-(1 / 2 : ℝ)) = K * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(L ^ 2 / (4 * D)))) by
      dsimp [c]; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (by positivity)
  exact IntegrableOn.congr_fun (hdom.const_mul c⁻¹)
    (fun t _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]) measurableSet_Ioi

/-- Unconditional characterization of `IsGenEulerLotka` on all of `ℝ` for drift–diffusion
resetting with linear yield `m(t) = m₀ * t`. -/
theorem isGenEulerLotka_driftDiffusion_linearYield_iff {m₀ v_d D L lam : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) (hL : 0 < L) :
    IsGenEulerLotka (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D)))
        (fun t ↦ m₀ * t) lam ↔
      lam = driftDiffusionLinearGrowth m₀ v_d D L := by
  rcases le_or_gt lam (-(v_d ^ 2 / (4 * D))) with hle | hgt
  · refine ⟨fun hEL ↦ ?_,
      fun hEq ↦ by linarith [hle, hEq ▸ driftDiffusionLinearGrowth_gt_neg hm₀ hD hL]⟩
    have hint : Integrable (fun t : ℝ ↦ Real.exp (-lam * t) * t)
        (inverseGaussianMeasure (L / v_d) (L ^ 2 / (2 * D))) :=
      ((integrable_of_isGenEulerLotka hEL).const_mul m₀⁻¹).congr
        (Eventually.of_forall fun t ↦ by field_simp [hm₀.ne'])
    exact absurd hint (not_integrable_linearYield_of_le hL hv hD hle)
  · rw [isGenEulerLotka_iff,
      show (fun t : ℝ ↦ Real.exp (-lam * t) * (m₀ * t)) =
        fun t : ℝ ↦ m₀ * (t * Real.exp (-lam * t)) from funext fun _ ↦ by ring,
      integral_const_mul, driftDiffusion_linearYield_eulerLotka_iff hm₀ hv hD hL hgt]

end LinearYieldLambertW

/-! ### 3. Global Analytical Optimization, Stochasticity Monotonicity, and Deterministic Limit -/

section GlobalOptimization

/-- Analytical optimal threshold `L_* = (e * v_d + √(e^2 * v_d^2 + 8 * e * D * m₀)) / (2 * m₀)`
maximizing the population growth rate under drift–diffusion resetting with linear yield. -/
noncomputable def driftDiffusionOptimalL (m₀ v_d D : ℝ) : ℝ :=
  (Real.exp 1 * v_d + √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀)) / (2 * m₀)

theorem driftDiffusionOptimalL_def :
    driftDiffusionOptimalL = fun m₀ v_d D ↦
      (Real.exp 1 * v_d + √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀)) /
        (2 * m₀) := by rfl

@[simp]
theorem driftDiffusionOptimalL_apply (m₀ v_d D : ℝ) :
    driftDiffusionOptimalL m₀ v_d D =
      (Real.exp 1 * v_d + √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀)) /
        (2 * m₀) := by rfl

/-- Optimized population growth rate `λ_* = v_d / L_* + D / L_*^2` at `driftDiffusionOptimalL`. -/
noncomputable def driftDiffusionOptimalGrowth (m₀ v_d D : ℝ) : ℝ :=
  v_d / driftDiffusionOptimalL m₀ v_d D + D / (driftDiffusionOptimalL m₀ v_d D) ^ 2

theorem driftDiffusionOptimalGrowth_def :
    driftDiffusionOptimalGrowth = fun m₀ v_d D ↦
      v_d / driftDiffusionOptimalL m₀ v_d D + D / (driftDiffusionOptimalL m₀ v_d D) ^ 2 := by rfl

@[simp]
theorem driftDiffusionOptimalGrowth_apply (m₀ v_d D : ℝ) :
    driftDiffusionOptimalGrowth m₀ v_d D =
      v_d / driftDiffusionOptimalL m₀ v_d D + D / (driftDiffusionOptimalL m₀ v_d D) ^ 2 := by rfl

/-- The optimal threshold `driftDiffusionOptimalL m₀ v_d D` is bounded below by the deterministic
optimum `e * v_d / m₀` for `0 < m₀`, `0 ≤ v_d`, `0 ≤ D`. -/
theorem driftDiffusionOptimalL_ge_det {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 ≤ v_d) (hD : 0 ≤ D) :
    Real.exp 1 * v_d / m₀ ≤ driftDiffusionOptimalL m₀ v_d D := by
  rw [driftDiffusionOptimalL_apply]
  have hrad : Real.exp 1 * v_d ≤ √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀) := by
    calc Real.exp 1 * v_d = √((Real.exp 1 * v_d) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀) :=
        Real.sqrt_le_sqrt (by nlinarith [show 0 ≤ 8 * Real.exp 1 * D * m₀ by positivity])
  have h1 : Real.exp 1 * v_d / m₀ = (2 * (Real.exp 1 * v_d)) / (2 * m₀) := by
    field_simp [hm₀.ne']
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Strict positivity of `driftDiffusionOptimalL m₀ v_d D` for `0 < m₀`, `0 < v_d`, `0 ≤ D`. -/
theorem driftDiffusionOptimalL_pos {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 ≤ D) :
    0 < driftDiffusionOptimalL m₀ v_d D :=
  lt_of_lt_of_le (by positivity) (driftDiffusionOptimalL_ge_det hm₀ hv.le hD)

private lemma quadratic_factor_optimalL {m₀ v_d D : ℝ} (hm₀ : 0 < m₀) (hD : 0 ≤ D) (L : ℝ) :
    m₀ * L ^ 2 - Real.exp 1 * v_d * L - 2 * Real.exp 1 * D =
      m₀ * (L - driftDiffusionOptimalL m₀ v_d D) *
        (L - (Real.exp 1 * v_d -
          √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀)) / (2 * m₀)) := by
  rw [driftDiffusionOptimalL_apply]
  set Δ := √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀)
  have hΔ_sq : Δ ^ 2 = (Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀ :=
    Real.sq_sqrt (by positivity)
  have hcalc : m₀ * (L - (Real.exp 1 * v_d + Δ) / (2 * m₀)) *
      (L - (Real.exp 1 * v_d - Δ) / (2 * m₀)) =
      m₀ * L ^ 2 - Real.exp 1 * v_d * L + ((Real.exp 1) ^ 2 * v_d ^ 2 - Δ ^ 2) / (4 * m₀) := by
    field_simp [hm₀.ne']; ring
  rw [hcalc, hΔ_sq]; field_simp [hm₀.ne']; ring

/-- Quadratic equation `m₀ * L_*^2 - e * v_d * L_* - 2 * e * D = 0` satisfied by
`L_* = driftDiffusionOptimalL m₀ v_d D` for `0 < m₀` and `0 ≤ D`. -/
theorem driftDiffusionOptimalL_quadratic {m₀ v_d D : ℝ} (hm₀ : 0 < m₀) (hD : 0 ≤ D) :
    m₀ * (driftDiffusionOptimalL m₀ v_d D) ^ 2 -
      Real.exp 1 * v_d * driftDiffusionOptimalL m₀ v_d D - 2 * Real.exp 1 * D = 0 := by
  rw [quadratic_factor_optimalL hm₀ hD, sub_self, mul_zero, zero_mul]

/-- Sign trichotomy of `m₀ * L^2 - e * v_d * L - 2 * e * D` on `(0, ∞)` relative to
`driftDiffusionOptimalL m₀ v_d D`. -/
theorem quadratic_sign_iff_optimalL {m₀ v_d D L : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 ≤ D) (hL : 0 < L) :
    (m₀ * L ^ 2 - Real.exp 1 * v_d * L - 2 * Real.exp 1 * D = 0 ↔
        L = driftDiffusionOptimalL m₀ v_d D) ∧
      (m₀ * L ^ 2 - Real.exp 1 * v_d * L - 2 * Real.exp 1 * D < 0 ↔
        L < driftDiffusionOptimalL m₀ v_d D) ∧
      (0 < m₀ * L ^ 2 - Real.exp 1 * v_d * L - 2 * Real.exp 1 * D ↔
        driftDiffusionOptimalL m₀ v_d D < L) := by
  rw [quadratic_factor_optimalL hm₀ hD L]
  set r_neg := (Real.exp 1 * v_d -
    √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D * m₀)) / (2 * m₀)
  have hr_neg : r_neg ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr <| by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp 1 * v_d)]
    exact Real.sqrt_le_sqrt (by
      have : 0 ≤ 8 * Real.exp 1 * D * m₀ := by positivity
      nlinarith)) (by positivity)
  have hpos_factor : 0 < L - r_neg := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_eq_zero, mul_eq_zero]
    exact ⟨fun h ↦ by rcases h with ((h1 | h1) | h1) <;> linarith,
      fun h ↦ Or.inl (Or.inr (by linarith))⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hm₀ (sub_neg.mpr h)) hpos_factor⟩
    by_contra! hge
    linarith [mul_nonneg (mul_nonneg hm₀.le (sub_nonneg.mpr hge)) hpos_factor.le]
  · refine ⟨fun h ↦ ?_, fun h ↦ mul_pos (mul_pos hm₀ (sub_pos.mpr h)) hpos_factor⟩
    by_contra! hle
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hm₀.le (sub_nonpos.mpr hle)) hpos_factor.le]

/-- Exact derivative of `driftDiffusionLinearGrowth m₀ v_d D` on `(0, ∞)`. -/
theorem hasDerivAt_driftDiffusionLinearGrowth {m₀ v_d D L : ℝ}
    (hm₀ : 0 < m₀) (hD : 0 < D) (hL : 0 < L) :
    let y := Real.lambertW (m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))
    HasDerivAt (driftDiffusionLinearGrowth m₀ v_d D)
      ((2 * D * y ^ 2 / (L ^ 3 * (1 + y))) * (1 + v_d * L / (2 * D) - y)) L := by
  intro y
  set z : ℝ → ℝ := fun x ↦ m₀ * x ^ 2 / (2 * D) * Real.exp (v_d * x / (2 * D))
  have hzL : 0 < z L := by dsimp [z]; positivity
  have hy_pos : 0 < y := Real.lambertW_pos hzL
  have h1y : 1 + y ≠ 0 := by linarith
  have hz_deriv : HasDerivAt z (z L * (2 + v_d * L / (2 * D)) / L) L := by
    have h1 : HasDerivAt (fun x : ℝ ↦ m₀ * x ^ 2 / (2 * D)) (m₀ * (2 * L) / (2 * D)) L := by
      simpa [mul_div_assoc] using (((hasDerivAt_pow 2 L).const_mul m₀).div_const (2 * D))
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (v_d * x / (2 * D)))
        (Real.exp (v_d * L / (2 * D)) * (v_d / (2 * D))) L :=
      (by simpa [mul_div_assoc] using ((hasDerivAt_id L).const_mul v_d).div_const (2 * D) :
        HasDerivAt (fun x : ℝ ↦ v_d * x / (2 * D)) (v_d / (2 * D)) L).exp
    exact (h1.mul h2).congr_deriv (by dsimp [z]; field_simp [hD.ne', hL.ne'])
  have hy_deriv : HasDerivAt (fun x ↦ Real.lambertW (z x))
      (y * (2 + v_d * L / (2 * D)) / (L * (1 + y))) L := by
    have hW := Real.hasDerivAt_lambertW_of_ne_zero
      (lt_trans (neg_neg_of_pos (Real.exp_pos (-1))) hzL) hzL.ne'
    refine (hW.comp L hz_deriv).congr_deriv ?_
    change y / (z L * (1 + y)) * (z L * (2 + v_d * L / (2 * D)) / L) =
      y * (2 + v_d * L / (2 * D)) / (L * (1 + y))
    field_simp [hzL.ne', hL.ne', h1y]
  have hu_deriv : HasDerivAt (fun x ↦ Real.lambertW (z x) / x)
      (y * (1 + v_d * L / (2 * D) - y) / (L ^ 2 * (1 + y))) L := by
    refine (hy_deriv.div (hasDerivAt_id' L) hL.ne').congr_deriv ?_
    change ((y * (2 + v_d * L / (2 * D)) / (L * (1 + y))) * L - y * 1) / L ^ 2 =
      y * (1 + v_d * L / (2 * D) - y) / (L ^ 2 * (1 + y))
    field_simp [hL.ne', h1y]; ring
  have hsq_deriv : HasDerivAt (fun x ↦ D * (Real.lambertW (z x) / x) ^ 2 - v_d ^ 2 / (4 * D))
      ((2 * D * y ^ 2 / (L ^ 3 * (1 + y))) * (1 + v_d * L / (2 * D) - y)) L := by
    refine (((hu_deriv.pow 2).const_mul D).sub_const (v_d ^ 2 / (4 * D))).congr_deriv ?_
    change D * ((2 : ℕ) * (y / L) ^ (2 - 1) *
        (y * (1 + v_d * L / (2 * D) - y) / (L ^ 2 * (1 + y)))) =
      (2 * D * y ^ 2 / (L ^ 3 * (1 + y))) * (1 + v_d * L / (2 * D) - y)
    norm_num; field_simp [hL.ne', h1y]
  have hfun_eq : (fun x ↦ D * (Real.lambertW (z x) / x) ^ 2 - v_d ^ 2 / (4 * D)) =
      driftDiffusionLinearGrowth m₀ v_d D := by
    ext x; rw [driftDiffusionLinearGrowth_apply]; dsimp [z]; ring
  rwa [hfun_eq] at hsq_deriv

/-- Lambert $W$ stationarity and comparison trichotomy on `(0, ∞)` relative to
`driftDiffusionOptimalL m₀ v_d D`. -/
theorem driftDiffusionLinearGrowth_stationarity_iff {m₀ v_d D L : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) (hL : 0 < L) :
    let y := Real.lambertW (m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))
    (y = 1 + v_d * L / (2 * D) ↔ L = driftDiffusionOptimalL m₀ v_d D) ∧
      (y < 1 + v_d * L / (2 * D) ↔ L < driftDiffusionOptimalL m₀ v_d D) ∧
      (1 + v_d * L / (2 * D) < y ↔ driftDiffusionOptimalL m₀ v_d D < L) := by
  intro y
  set z := m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D))
  set w := 1 + v_d * L / (2 * D)
  have hz : 0 < z := by positivity
  have hw_pos : 0 < w := by positivity
  have hw_W : Real.lambertW (w * Real.exp w) = w := Real.lambertW_mul_exp_self (by linarith)
  have hz_mem : z ∈ Ici (-Real.exp (-1)) :=
    mem_Ici.mpr (le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) hz.le)
  have hw_mem : w * Real.exp w ∈ Ici (-Real.exp (-1)) :=
    mem_Ici.mpr (le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) (by positivity))
  have hdiff : z - w * Real.exp w = (Real.exp (v_d * L / (2 * D)) / (2 * D)) *
      (m₀ * L ^ 2 - Real.exp 1 * v_d * L - 2 * Real.exp 1 * D) := by
    dsimp [z, w]; rw [Real.exp_add]; field_simp [hD.ne']; ring
  have hfac_pos : 0 < Real.exp (v_d * L / (2 * D)) / (2 * D) := by positivity
  have hneg_iff : ∀ u : ℝ, (Real.exp (v_d * L / (2 * D)) / (2 * D)) * u < 0 ↔ u < 0 :=
    fun u ↦ ⟨fun h ↦ by by_contra! hu; linarith [mul_nonneg hfac_pos.le hu],
      mul_neg_of_pos_of_neg hfac_pos⟩
  have hquad := quadratic_sign_iff_optimalL hm₀ hv hD.le hL
  refine ⟨?_, ?_, ?_⟩
  · rw [← hw_W, Real.lambertW_strictMonoOn.injOn.eq_iff hz_mem hw_mem, ← sub_eq_zero, hdiff,
      mul_eq_zero, or_iff_right hfac_pos.ne', hquad.1]
  · rw [← hw_W, Real.lambertW_strictMonoOn.lt_iff_lt hz_mem hw_mem, ← sub_neg, hdiff,
      hneg_iff, hquad.2.1]
  · rw [← hw_W, Real.lambertW_strictMonoOn.lt_iff_lt hw_mem hz_mem, ← sub_pos, hdiff,
      mul_pos_iff_of_pos_left hfac_pos, hquad.2.2]

/-- Evaluation of `driftDiffusionLinearGrowth` at `driftDiffusionOptimalL` yields
`driftDiffusionOptimalGrowth m₀ v_d D`. -/
theorem driftDiffusionLinearGrowth_optimalL {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) :
    driftDiffusionLinearGrowth m₀ v_d D (driftDiffusionOptimalL m₀ v_d D) =
      driftDiffusionOptimalGrowth m₀ v_d D := by
  rw [driftDiffusionOptimalGrowth_apply]
  set L_star := driftDiffusionOptimalL m₀ v_d D
  have hL_pos : 0 < L_star := driftDiffusionOptimalL_pos hm₀ hv hD.le
  have hstat := ((driftDiffusionLinearGrowth_stationarity_iff hm₀ hv hD hL_pos).1).mpr rfl
  rw [driftDiffusionLinearGrowth_apply, hstat]; field_simp [hD.ne', hL_pos.ne']; ring

/-- Stationarity `HasDerivAt (driftDiffusionLinearGrowth m₀ v_d D) 0 L_*` at `L_*`. -/
theorem hasDerivAt_driftDiffusionLinearGrowth_optimalL {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) :
    HasDerivAt (driftDiffusionLinearGrowth m₀ v_d D) 0 (driftDiffusionOptimalL m₀ v_d D) := by
  set L_star := driftDiffusionOptimalL m₀ v_d D
  have hL_pos : 0 < L_star := driftDiffusionOptimalL_pos hm₀ hv hD.le
  have hstat := ((driftDiffusionLinearGrowth_stationarity_iff hm₀ hv hD hL_pos).1).mpr rfl
  exact (hasDerivAt_driftDiffusionLinearGrowth hm₀ hD hL_pos).congr_deriv
    (by rw [hstat, sub_self, mul_zero])

/-- `driftDiffusionLinearGrowth m₀ v_d D` is strictly increasing on `(0, L_*]`. -/
theorem strictMonoOn_driftDiffusionLinearGrowth {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) :
    StrictMonoOn (driftDiffusionLinearGrowth m₀ v_d D)
      (Ioc 0 (driftDiffusionOptimalL m₀ v_d D)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 _) (fun L hL ↦
    (hasDerivAt_driftDiffusionLinearGrowth hm₀ hD hL.1).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioc]; intro L hL
  rw [(hasDerivAt_driftDiffusionLinearGrowth hm₀ hD hL.1).deriv]
  set y := Real.lambertW (m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))
  have hy_pos : 0 < y := Real.lambertW_pos (by have := hL.1; positivity)
  have hy_lt := ((driftDiffusionLinearGrowth_stationarity_iff hm₀ hv hD hL.1).2.1).mpr hL.2
  exact mul_pos (by have := hL.1; positivity) (sub_pos.mpr hy_lt)

/-- `driftDiffusionLinearGrowth m₀ v_d D` is strictly decreasing on `[L_*, ∞)`. -/
theorem strictAntiOn_driftDiffusionLinearGrowth {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) :
    StrictAntiOn (driftDiffusionLinearGrowth m₀ v_d D)
      (Ici (driftDiffusionOptimalL m₀ v_d D)) := by
  have hL_star : 0 < driftDiffusionOptimalL m₀ v_d D := driftDiffusionOptimalL_pos hm₀ hv hD.le
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun L hL ↦ (hasDerivAt_driftDiffusionLinearGrowth hm₀ hD
      (lt_of_lt_of_le hL_star hL)).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]; intro L hL
  have hL0 : 0 < L := lt_trans hL_star hL
  rw [(hasDerivAt_driftDiffusionLinearGrowth hm₀ hD hL0).deriv]
  set y := Real.lambertW (m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)))
  have hy_pos : 0 < y := Real.lambertW_pos (by positivity)
  have hy_gt := ((driftDiffusionLinearGrowth_stationarity_iff hm₀ hv hD hL0).2.2).mpr hL
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hy_gt)

/-- Strict global optimality of `driftDiffusionOptimalL m₀ v_d D` over all thresholds `0 < L`,
attaining the maximum growth rate `driftDiffusionOptimalGrowth m₀ v_d D` uniquely at `L = L_*`. -/
theorem isStrictMaxOn_driftDiffusionLinearGrowth {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 < D) :
    driftDiffusionLinearGrowth m₀ v_d D (driftDiffusionOptimalL m₀ v_d D) =
        driftDiffusionOptimalGrowth m₀ v_d D ∧
      ∀ L : ℝ, 0 < L →
        driftDiffusionLinearGrowth m₀ v_d D L ≤ driftDiffusionOptimalGrowth m₀ v_d D ∧
        (driftDiffusionLinearGrowth m₀ v_d D L = driftDiffusionOptimalGrowth m₀ v_d D ↔
          L = driftDiffusionOptimalL m₀ v_d D) := by
  set L_star := driftDiffusionOptimalL m₀ v_d D
  have hL_star : 0 < L_star := driftDiffusionOptimalL_pos hm₀ hv hD.le
  have hval := driftDiffusionLinearGrowth_optimalL hm₀ hv hD
  refine ⟨hval, fun L hL ↦ ?_⟩
  rcases lt_trichotomy L L_star with hlt | rfl | hgt
  · have hstrict : driftDiffusionLinearGrowth m₀ v_d D L <
        driftDiffusionOptimalGrowth m₀ v_d D :=
      hval ▸ strictMonoOn_driftDiffusionLinearGrowth hm₀ hv hD ⟨hL, hlt.le⟩ ⟨hL_star, le_rfl⟩ hlt
    exact ⟨hstrict.le, ⟨fun hEq ↦ absurd hEq hstrict.ne, fun hEq ↦ absurd hEq hlt.ne⟩⟩
  · exact ⟨hval.le, ⟨fun _ ↦ rfl, fun _ ↦ hval⟩⟩
  · have hstrict : driftDiffusionLinearGrowth m₀ v_d D L <
        driftDiffusionOptimalGrowth m₀ v_d D :=
      hval ▸ strictAntiOn_driftDiffusionLinearGrowth hm₀ hv hD le_rfl hgt.le hgt
    exact ⟨hstrict.le, ⟨fun hEq ↦ absurd hEq hstrict.ne, fun hEq ↦ absurd hEq hgt.ne'⟩⟩

/-- Exact reduction `D / L_*^2 = m₀ / (2 * e) - v_d / (2 * L_*)` from the optimal quadratic. -/
theorem div_driftDiffusionOptimalL_sq_eq {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 ≤ D) :
    D / (driftDiffusionOptimalL m₀ v_d D) ^ 2 =
      m₀ / (2 * Real.exp 1) - v_d / (2 * driftDiffusionOptimalL m₀ v_d D) := by
  set L_star := driftDiffusionOptimalL m₀ v_d D
  have hL_pos : 0 < L_star := driftDiffusionOptimalL_pos hm₀ hv hD
  have hquad := driftDiffusionOptimalL_quadratic (v_d := v_d) hm₀ hD
  have h1 : 2 * Real.exp 1 * D = m₀ * L_star ^ 2 - Real.exp 1 * v_d * L_star := by linarith
  have h2 : D / L_star ^ 2 = (2 * Real.exp 1 * D) / (2 * Real.exp 1 * L_star ^ 2) := by
    field_simp [(Real.exp_pos 1).ne', hL_pos.ne']
  rw [h2, h1]; field_simp [(Real.exp_pos 1).ne', hL_pos.ne']

/-- Fluctuation-penalty decomposition `λ_*(D) = m₀ / e - D / L_*(D)^2` for `0 ≤ D`. -/
theorem driftDiffusionOptimalGrowth_eq_sub {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 ≤ D) :
    driftDiffusionOptimalGrowth m₀ v_d D =
      m₀ / Real.exp 1 - D / (driftDiffusionOptimalL m₀ v_d D) ^ 2 := by
  have hdiv := div_driftDiffusionOptimalL_sq_eq hm₀ hv hD
  have hL_pos : 0 < driftDiffusionOptimalL m₀ v_d D := driftDiffusionOptimalL_pos hm₀ hv hD
  rw [driftDiffusionOptimalGrowth_apply]
  linarith [show v_d / driftDiffusionOptimalL m₀ v_d D +
    2 * (D / (driftDiffusionOptimalL m₀ v_d D) ^ 2) = m₀ / Real.exp 1 by
    rw [hdiv]; field_simp [(Real.exp_pos 1).ne', hL_pos.ne']; ring]

/-- Positive-sum representation `λ_*(D) = m₀ / (2 * e) + v_d / (2 * L_*(D))` for `0 ≤ D`. -/
theorem driftDiffusionOptimalGrowth_eq_half_add {m₀ v_d D : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hD : 0 ≤ D) :
    driftDiffusionOptimalGrowth m₀ v_d D =
      m₀ / (2 * Real.exp 1) + v_d / (2 * driftDiffusionOptimalL m₀ v_d D) := by
  rw [driftDiffusionOptimalGrowth_eq_sub hm₀ hv hD, div_driftDiffusionOptimalL_sq_eq hm₀ hv hD]
  field_simp [(Real.exp_pos 1).ne']; ring

/-- Finite stochasticity shifts the optimal threshold strictly upward on `[0, ∞)`. -/
theorem strictMono_driftDiffusionOptimalL {m₀ v_d : ℝ} (hm₀ : 0 < m₀) :
    StrictMonoOn (driftDiffusionOptimalL m₀ v_d) (Ici 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  rw [driftDiffusionOptimalL_apply, driftDiffusionOptimalL_apply]
  have hrad_lt : √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D₁ * m₀) <
      √((Real.exp 1) ^ 2 * v_d ^ 2 + 8 * Real.exp 1 * D₂ * m₀) :=
    Real.sqrt_lt_sqrt (by have : 0 ≤ D₁ := hD₁; positivity)
      (by nlinarith [show 0 < 8 * Real.exp 1 * m₀ by positivity])
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- The optimized diffusive penalty `D / L_*(D)^2` is strictly increasing on `[0, ∞)`. -/
theorem strictMono_div_driftDiffusionOptimalL_sq {m₀ v_d : ℝ} (hm₀ : 0 < m₀) (hv : 0 < v_d) :
    StrictMonoOn (fun D ↦ D / (driftDiffusionOptimalL m₀ v_d D) ^ 2) (Ici 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt; dsimp only
  rw [div_driftDiffusionOptimalL_sq_eq hm₀ hv hD₁, div_driftDiffusionOptimalL_sq_eq hm₀ hv hD₂]
  have hL_lt := strictMono_driftDiffusionOptimalL (v_d := v_d) hm₀ hD₁ hD₂ hlt
  have hL₁ : 0 < driftDiffusionOptimalL m₀ v_d D₁ := driftDiffusionOptimalL_pos hm₀ hv hD₁
  linarith [div_lt_div_of_pos_left hv (by positivity : 0 < 2 * driftDiffusionOptimalL m₀ v_d D₁)
    (by linarith : 2 * driftDiffusionOptimalL m₀ v_d D₁ < 2 * driftDiffusionOptimalL m₀ v_d D₂)]

/-- Increased fluctuations strictly reduce the optimized growth rate on `[0, ∞)`. -/
theorem strictAnti_driftDiffusionOptimalGrowth {m₀ v_d : ℝ} (hm₀ : 0 < m₀) (hv : 0 < v_d) :
    StrictAntiOn (driftDiffusionOptimalGrowth m₀ v_d) (Ici 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  rw [driftDiffusionOptimalGrowth_eq_sub hm₀ hv hD₁,
    driftDiffusionOptimalGrowth_eq_sub hm₀ hv hD₂]
  linarith [strictMono_div_driftDiffusionOptimalL_sq hm₀ hv hD₁ hD₂ hlt]

/-- Deterministic evaluation `L_*(0) = e * v_d / m₀` at zero diffusivity. -/
theorem driftDiffusionOptimalL_zero {m₀ v_d : ℝ} (hm₀ : 0 < m₀) (hv : 0 < v_d) :
    driftDiffusionOptimalL m₀ v_d 0 = Real.exp 1 * v_d / m₀ := by
  rw [driftDiffusionOptimalL_apply, mul_zero, zero_mul, add_zero,
    show (Real.exp 1) ^ 2 * v_d ^ 2 = (Real.exp 1 * v_d) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp [hm₀.ne']; ring

/-- Deterministic evaluation `λ_*(0) = m₀ / e` at zero diffusivity. -/
theorem driftDiffusionOptimalGrowth_zero {m₀ v_d : ℝ} (hm₀ : 0 < m₀) (hv : 0 < v_d) :
    driftDiffusionOptimalGrowth m₀ v_d 0 = m₀ / Real.exp 1 := by
  rw [driftDiffusionOptimalGrowth_eq_sub hm₀ hv le_rfl, zero_div, sub_zero]

/-- Deterministic limit `L_*(D) → e * v_d / m₀` as `D → 0+`. -/
theorem tendsto_driftDiffusionOptimalL_zero {m₀ v_d : ℝ} (hm₀ : 0 < m₀) (hv : 0 < v_d) :
    Tendsto (driftDiffusionOptimalL m₀ v_d) (𝓝[>] 0) (𝓝 (Real.exp 1 * v_d / m₀)) := by
  rw [← driftDiffusionOptimalL_zero hm₀ hv]
  have hcont : Continuous (driftDiffusionOptimalL m₀ v_d) := by
    rw [driftDiffusionOptimalL_def]; fun_prop
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Deterministic limit `λ_*(D) → m₀ / e` as `D → 0+`. -/
theorem tendsto_driftDiffusionOptimalGrowth_zero {m₀ v_d : ℝ} (hm₀ : 0 < m₀) (hv : 0 < v_d) :
    Tendsto (driftDiffusionOptimalGrowth m₀ v_d) (𝓝[>] 0) (𝓝 (m₀ / Real.exp 1)) := by
  rw [← driftDiffusionOptimalGrowth_zero hm₀ hv]
  have hL0 : driftDiffusionOptimalL m₀ v_d 0 ≠ 0 := (driftDiffusionOptimalL_pos hm₀ hv le_rfl).ne'
  have hcontL : Continuous (driftDiffusionOptimalL m₀ v_d) := by
    rw [driftDiffusionOptimalL_def]; fun_prop
  have hcont : ContinuousAt (driftDiffusionOptimalGrowth m₀ v_d) 0 := by
    rw [driftDiffusionOptimalGrowth_def]
    exact (continuousAt_const.div hcontL.continuousAt hL0).add
      (continuousAt_id.div (hcontL.continuousAt.pow 2) (pow_ne_zero 2 hL0))
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Pointwise deterministic limit of the unoptimized growth rate curve as `D → 0+`: for any fixed
threshold `0 < L`, `driftDiffusionLinearGrowth m₀ v_d D L → (v_d / L) * log (m₀ * L / v_d)`. -/
theorem tendsto_driftDiffusionLinearGrowth_zero {m₀ v_d L : ℝ}
    (hm₀ : 0 < m₀) (hv : 0 < v_d) (hL : 0 < L) :
    Tendsto (fun D ↦ driftDiffusionLinearGrowth m₀ v_d D L) (𝓝[>] 0)
      (𝓝 ((v_d / L) * Real.log (m₀ * L / v_d))) := by
  set c := m₀ * L / v_d
  have hc : 0 < c := by positivity
  set g : ℝ → ℝ := fun x ↦ Real.lambertW (c * x * Real.exp x)
  have hz_atTop : Tendsto (fun x : ℝ ↦ c * x * Real.exp x) atTop atTop :=
    (tendsto_id.const_mul_atTop hc).atTop_mul_atTop₀ Real.tendsto_exp_atTop
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log (c * x * Real.exp x) / x) atTop (𝓝 1) := by
    have hsum := ((tendsto_const_nhds (x := Real.log c).div_atTop tendsto_id).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show (0 : ℝ) + 0 + 1 = 1 by norm_num] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.log_mul (by positivity) (Real.exp_pos x).ne', Real.log_mul hc.ne' hx.ne',
      Real.log_exp]
    dsimp [id]; field_simp [hx.ne']
  have hg_div : Tendsto (fun x : ℝ ↦ g x / x) atTop (𝓝 1) := by
    have hmul := (Real.tendsto_lambertW_div_log_atTop.comp hz_atTop).mul hlog_div
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hz_atTop.eventually_gt_atTop 1] with x hx hz1
    have hlog_ne : Real.log (c * x * Real.exp x) ≠ 0 := (Real.log_pos hz1).ne'
    dsimp [Function.comp, g]; field_simp [hlog_ne, hx.ne']
  have hg_sub : Tendsto (fun x : ℝ ↦ g x - x) atTop (𝓝 (Real.log c)) := by
    have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (g x / x)) atTop (𝓝 0) := by
      rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp hg_div
    have hlim := (tendsto_const_nhds (x := Real.log c)).sub hlog_ratio; rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hz_pos : 0 < c * x * Real.exp x := by positivity
    have hg_pos : 0 < g x := Real.lambertW_pos hz_pos
    have hlog_eq := congrArg Real.log
      (Real.lambertW_mul_exp (le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) hz_pos.le))
    rw [Real.log_mul hg_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hc.ne' hx.ne',
      Real.log_exp] at hlog_eq
    rw [Real.log_div hg_pos.ne' hx.ne']; linarith
  have hx_atTop : Tendsto (fun D : ℝ ↦ v_d * L / (2 * D)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < v_d * L / 2)).congr fun _ ↦
      by ring
  have hcomb : Tendsto (fun x : ℝ ↦ (v_d / L) * ((g x / x + 1) / 2) * (g x - x)) atTop
      (𝓝 ((v_d / L) * Real.log c)) := by
    have h1 := (hg_div.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const (2 : ℝ)
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h1
    have h2 := ((tendsto_const_nhds (x := v_d / L)).mul h1).mul hg_sub; rwa [mul_one] at h2
  refine (hcomb.comp hx_atTop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with D (hD : 0 < D)
  dsimp only [Function.comp]
  rw [driftDiffusionLinearGrowth_apply, show m₀ * L ^ 2 / (2 * D) * Real.exp (v_d * L / (2 * D)) =
    c * (v_d * L / (2 * D)) * Real.exp (v_d * L / (2 * D)) by
    dsimp [c]; field_simp [hv.ne', hD.ne']]
  change (v_d / L) * ((g (v_d * L / (2 * D)) / (v_d * L / (2 * D)) + 1) / 2) *
      (g (v_d * L / (2 * D)) - v_d * L / (2 * D)) =
    (D / L ^ 2) * (g (v_d * L / (2 * D))) ^ 2 - v_d ^ 2 / (4 * D)
  field_simp [hv.ne', hL.ne', hD.ne']; ring

end GlobalOptimization

/-! ### 4. Parameter Benchmarks (`m₀ = 5`, `v_d = 1`, `D ∈ {0, 1, 5}`) -/

section ParameterBenchmarks

private lemma exp_one_bounds_five : (2.71828 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2.71829 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma benchmark_enclosure_of_rad {D r_lo r_hi L_lo L_hi G_lo G_hi : ℝ}
    (hD : 0 ≤ D) (hr_lo_pos : 0 ≤ r_lo) (hr_hi_pos : 0 ≤ r_hi)
    (hr_lo : r_lo ^ 2 ≤ 2.71828 ^ 2 + 40 * 2.71828 * D)
    (hr_hi : 2.71829 ^ 2 + 40 * 2.71829 * D ≤ r_hi ^ 2)
    (hL_lo : L_lo < (2.71828 + r_lo) / 10) (hL_hi : (2.71829 + r_hi) / 10 < L_hi)
    (hG_lo : G_lo < 5 / (2 * 2.71829) + 1 / (2 * ((2.71829 + r_hi) / 10)))
    (hG_hi : 5 / (2 * 2.71828) + 1 / (2 * ((2.71828 + r_lo) / 10)) < G_hi) :
    (L_lo < driftDiffusionOptimalL 5 1 D ∧ driftDiffusionOptimalL 5 1 D < L_hi) ∧
      (G_lo < driftDiffusionOptimalGrowth 5 1 D ∧ driftDiffusionOptimalGrowth 5 1 D < G_hi) := by
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds_five
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hrad_lo : r_lo ≤ √((Real.exp 1) ^ 2 * 1 ^ 2 + 8 * Real.exp 1 * D * 5) := by
    rw [← Real.sqrt_sq hr_lo_pos]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hrad_hi : √((Real.exp 1) ^ 2 * 1 ^ 2 + 8 * Real.exp 1 * D * 5) ≤ r_hi := by
    rw [← Real.sqrt_sq hr_hi_pos]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hL_inner_lo : (2.71828 + r_lo) / 10 < driftDiffusionOptimalL 5 1 D := by
    rw [driftDiffusionOptimalL_apply, mul_one, show (2 : ℝ) * 5 = 10 by norm_num]
    exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le he_lo hrad_lo) (by norm_num)
  have hL_inner_hi : driftDiffusionOptimalL 5 1 D < (2.71829 + r_hi) / 10 := by
    rw [driftDiffusionOptimalL_apply, mul_one, show (2 : ℝ) * 5 = 10 by norm_num]
    exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le he_hi hrad_hi) (by norm_num)
  have hL_pos : 0 < driftDiffusionOptimalL 5 1 D :=
    driftDiffusionOptimalL_pos (by norm_num) (by norm_num) hD
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [driftDiffusionOptimalGrowth_eq_half_add (by norm_num) (by norm_num) hD]
  have h1_lo : (5 : ℝ) / (2 * 2.71829) < 5 / (2 * Real.exp 1) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have h1_hi : 5 / (2 * Real.exp 1) < (5 : ℝ) / (2 * 2.71828) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have h2_lo : 1 / (2 * ((2.71829 + r_hi) / 10)) < 1 / (2 * driftDiffusionOptimalL 5 1 D) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have h2_hi : 1 / (2 * driftDiffusionOptimalL 5 1 D) < 1 / (2 * ((2.71828 + r_lo) / 10)) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Numerical enclosures `L_* ∈ (0.543, 0.545)` and `λ_* ∈ (1.838, 1.840)` at `m₀ = 5`, `v_d = 1`,
and `D = 0`. -/
theorem fig3c_bounds_D_zero :
    (0.543 < driftDiffusionOptimalL 5 1 0 ∧ driftDiffusionOptimalL 5 1 0 < 0.545) ∧
      (1.838 < driftDiffusionOptimalGrowth 5 1 0 ∧
        driftDiffusionOptimalGrowth 5 1 0 < 1.840) :=
  benchmark_enclosure_of_rad (r_lo := 2.71828) (r_hi := 2.71829)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Numerical enclosures `L_* ∈ (1.348, 1.351)` and `λ_* ∈ (1.289, 1.292)` at `m₀ = 5`, `v_d = 1`,
and `D = 1`. -/
theorem fig3c_bounds_D_one :
    (1.348 < driftDiffusionOptimalL 5 1 1 ∧ driftDiffusionOptimalL 5 1 1 < 1.351) ∧
      (1.289 < driftDiffusionOptimalGrowth 5 1 1 ∧
        driftDiffusionOptimalGrowth 5 1 1 < 1.292) :=
  benchmark_enclosure_of_rad (r_lo := 10.775) (r_hi := 10.776)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Numerical enclosures `L_* ∈ (2.618, 2.621)` and `λ_* ∈ (1.109, 1.112)` at `m₀ = 5`, `v_d = 1`,
and `D = 5`. -/
theorem fig3c_bounds_D_five :
    (2.618 < driftDiffusionOptimalL 5 1 5 ∧ driftDiffusionOptimalL 5 1 5 < 2.621) ∧
      (1.109 < driftDiffusionOptimalGrowth 5 1 5 ∧
        driftDiffusionOptimalGrowth 5 1 5 < 1.112) :=
  benchmark_enclosure_of_rad (r_lo := 23.474) (r_hi := 23.475)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ParameterBenchmarks

end Papers.arxiv_2605_16693
