module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicos Makris, "Spectral Analysis of
   Brownian Motion with its Rheological Analogues", arXiv:2602.02297 (v1),
   https://arxiv.org/abs/2602.02297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02297.ViscousAndKelvinModels
public import Papers.arxiv_2602_02297.MaxwellAndJeffreysModels
public import Papers.arxiv_2602_02297.SubdiffusiveModel
public import Papers.arxiv_2602_02297.HydrodynamicMemoryModel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Formalization Notes Verification & Non-Vacuity Witnesses (`arXiv:2602.02297v1`)

Provides compiling Lean 4 discrepancy counterexamples on genuine physical parameters for the five
minor typographical and algebraic discrepancies documented in `## Formalization Notes` of
`Papers/arxiv_2602_02297/README.md` for Nicos Makris, *Spectral Analysis of Brownian Motion with
its Rheological Analogues*, `arXiv:2602.02297v1` (Eqs. (13), (15), (17), (41), and Fig. 11 caption),
together with joint intended-domain non-vacuity witnesses across all six rheological PSD models,
both Widom–Hinch characteristic-root regimes, Ornstein's Laplace-domain MSD–VACF identity, and the
time-domain constitutive ODE and two-sided Fourier laws.

## Main declarations

* `Papers.arxiv_2602_02297.erratum_eq13_counterexample`
* `Papers.arxiv_2602_02297.erratum_eq15_normalization_counterexample`
* `Papers.arxiv_2602_02297.erratum_eq17_radius_counterexample`
* `Papers.arxiv_2602_02297.erratum_eq41_imag_counterexample`
* `Papers.arxiv_2602_02297.erratum_fig11_caption_counterexample`
* `Papers.arxiv_2602_02297.intended_domain_psd_nonvacuity`
* `Papers.arxiv_2602_02297.widomHinch_regimes_nonvacuity`
* `Papers.arxiv_2602_02297.ornstein_and_constitutive_ode_nonvacuity`

## Source correspondence

* `Papers/arxiv_2602_02297/README.md` (`## Formalization Notes`, items 1–5) and Eqs. (6)–(9),
  (13)–(17), (25)–(72) of `arXiv:2602.02297v1`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Real Topology

namespace Papers.arxiv_2602_02297

/-! ### 1. Discrepancy Verification Counterexamples (`## Formalization Notes`, items 1–5) -/

/-- **Source note verification for Eq. (13) (line 179)**: for genuine physical parameters `N = 3`,
`k_B = 1`, `T = 1`, `R = 1`, `η = 1`, `m = 12π` (so `τ = m / (6πRη) = 2 > 0`), and `ω = 1`,
the exact one-sided Fourier integral `oneSidedFourier (viscousVACF ...) 1` does not equal the
source's printed expression `(N k_B T / (6πRη)) * (τ / (1 + iωτ))`. -/
theorem erratum_eq13_counterexample :
    let N : ℕ := 3
    let kB : ℝ := 1
    let T : ℝ := 1
    let R : ℝ := 1
    let η : ℝ := 1
    let m : ℝ := 12 * Real.pi
    let ω : ℝ := 1
    let τ := dissipationTime m R η
    oneSidedFourier (viscousVACF N kB T m τ) ω ≠
      ((N * kB * T : ℂ) / (6 * Real.pi * R * η)) * ((τ : ℂ) / (1 + Complex.I * ω * τ)) := by
  intro N kB T R η m ω τ h_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR : R ≠ 0 := by norm_num [R]
  have hη : η ≠ 0 := by norm_num [η]
  have hτ_val : τ = 2 := by
    dsimp [τ, m, R, η]; rw [dissipationTime_def]; field_simp; ring
  have hτ_pos : 0 < τ := by linarith
  have hexact := oneSidedFourier_viscousVACF N kB T hR hη hτ_pos ω
  rw [hexact] at h_eq
  have him := congrArg Complex.im h_eq
  have hdiss : dissipationTime m 1 1 = 2 := hτ_val
  dsimp [N, kB, T, R, η, ω] at him
  rw [hdiss, hτ_val] at him
  have hpref1 : (1 / (2 * (Real.pi : ℂ))) * ((3 * 1 * 1 : ℂ) / (6 * Real.pi * 1 * 1)) =
      (((1 / (2 * Real.pi)) * (3 * 1 * 1 / (6 * Real.pi * 1 * 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  have hpref2 : ((3 * 1 * 1 : ℂ) / (6 * Real.pi * 1 * 1)) =
      (((3 * 1 * 1 / (6 * Real.pi * 1 * 1) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hpref1, hpref2, Complex.im_ofReal_mul, Complex.im_ofReal_mul] at him
  simp [Complex.div_im, Complex.normSq_apply] at him
  field_simp at him
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- **Source note verification for Eq. (15) normalization (line 206)**: for `N = 3`, `k_B = 1`,
`T = 1`, `R = 1`, `η = 1`, `m = 6π` (`τ = 1 > 0`), and `ω = 1`, the `1 / (2π)`-normalized integral
`twoSidedEvenPSD (viscousVACF ...) 1` differs from the unnormalized expression
`viscousFluidPSD ... 1` by the factor `1 / (2π)`. -/
theorem erratum_eq15_normalization_counterexample :
    let N : ℕ := 3
    let kB : ℝ := 1
    let T : ℝ := 1
    let R : ℝ := 1
    let η : ℝ := 1
    let m : ℝ := 6 * Real.pi
    let ω : ℝ := 1
    let τ := dissipationTime m R η
    twoSidedEvenPSD (viscousVACF N kB T m τ) ω ≠
      ((viscousFluidPSD N kB T R η τ ω : ℝ) : ℂ) := by
  intro N kB T R η m ω τ h_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR : R ≠ 0 := by norm_num [R]
  have hη : η ≠ 0 := by norm_num [η]
  have hτ_val : τ = 1 := by dsimp [τ, m, R, η]; rw [dissipationTime_def]; field_simp
  have hτ_pos : 0 < τ := by linarith
  have hexact := (twoSidedEvenPSD_viscousVACF N kB T hR hη hτ_pos ω).1
  rw [hexact] at h_eq
  have hre := congrArg Complex.re h_eq
  simp only [Complex.ofReal_re] at hre
  have hdiss : dissipationTime m R η = 1 := hτ_val
  rw [viscousFluidPSD_def, hdiss] at hre
  dsimp [N, kB, T, R, η, ω] at hre
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  field_simp at hre
  nlinarith

/-- **Source note verification for Eq. (17) denominator symbol (line 232)**: replacing sphere
radius `R = 2` by `k = 1` in `(N k_B T / (6πRη)) / (1 + (ωτ)²)` changes the value for `R ≠ k`. -/
theorem erratum_eq17_radius_counterexample :
    let N : ℕ := 3; let kB : ℝ := 1; let T : ℝ := 1; let R : ℝ := 2
    let k : ℝ := 1; let η : ℝ := 1; let τ : ℝ := 1; let ω : ℝ := 1
    (N * kB * T) / (6 * Real.pi * R * η) * (1 / (1 + (ω * τ) ^ 2)) ≠
      (N * kB * T) / (6 * Real.pi * k * η) * (1 / (1 + (ω * τ) ^ 2)) := by
  intro N kB T R k η τ ω h_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [N, kB, T, R, k, η, τ, ω] at h_eq
  field_simp at h_eq
  linarith

/-- **Source note verification for Eq. (41) imaginary part (line 715)**: for `m_R = 1`, `τ = 1`,
`ω_R² = 1`, and `ω = 1`, the exact fluidity `φ(1) = 1 - i` has imaginary part `-1`, whereas the
printed expression `(1 / m_R) (τ ω_R⁴ + iω(ω_R² - ω²)) / ((ω_R² - ω²)² + (ωτ)² ω_R⁴)` has
imaginary part `0`. -/
theorem erratum_eq41_imag_counterexample :
    let mR : ℝ := 1; let τ : ℝ := 1; let ωRSq : ℝ := 1; let ω : ℝ := 1
    (complexDynamicFluidity (maxwellInerterModulus mR τ ωRSq) ω).im ≠
      ((1 / (mR : ℂ)) *
        ((((τ * ωRSq ^ 2 : ℝ) : ℂ) + Complex.I * (ω * (ωRSq - ω ^ 2))) /
          ((((ωRSq - ω ^ 2) ^ 2 + (ω * τ) ^ 2 * ωRSq ^ 2 : ℝ) : ℂ)))).im := by
  intro mR τ ωRSq ω h_eq
  dsimp [mR, τ, ωRSq, ω] at h_eq
  rw [complexDynamicFluidity_def, maxwellInerterModulus_def] at h_eq
  simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] at h_eq

/-- **Source note verification for Figure 11 caption formula (line 1412)**: for `m_R = 1`,
`μ_{3/2} = 2`, and `ω = 1`, `ω (m_R / μ_{3/2})² = 1/4 ≠ 1/16 = ω (m_R / μ_{3/2}²)²`. -/
theorem erratum_fig11_caption_counterexample :
    let mR : ℝ := 1; let μ32 : ℝ := 2; let ω : ℝ := 1
    ω * (mR / μ32) ^ 2 ≠ ω * (mR / μ32 ^ 2) ^ 2 := by
  norm_num

/-! ### 2. Intended-Domain Non-Vacuity Witnesses Across All Models -/

/-- **Joint intended-domain non-vacuity witness for all six PSD models**: for genuine 3D Brownian
microsphere parameters (`N = 3`, `k_B = 1`, `T = 1`, `R = 1`, `η = 1`, `G = 1`, `η_∞ = 1`,
`μ = 1`, `α = 1/2`, `μ_{3/2} = 1`, `m = 6π`, `ω = 1`), all standing physical positivity
hypotheses hold simultaneously and the closed-form power spectral densities of the viscous, Kelvin,
Maxwell, Jeffreys, subdiffusive springpot, and hydrodynamic memory networks are strictly
positive. -/
theorem intended_domain_psd_nonvacuity :
    let N : ℕ := 3; let kB : ℝ := 1; let T : ℝ := 1; let R : ℝ := 1; let η : ℝ := 1
    let G : ℝ := 1; let ηInf : ℝ := 1; let μ : ℝ := 1; let α : ℝ := 1 / 2
    let μ32 : ℝ := 1; let m : ℝ := 6 * Real.pi; let ω : ℝ := 1
    0 < (twoSidedEvenPSD (viscousVACF N kB T m (dissipationTime m R η)) ω).re ∧
    0 < brownianPSDFromFluidity N kB T R
      (complexDynamicFluidity (kelvinSolidModulus G η (distributedInertance m R))) ω ∧
    0 < brownianPSDFromFluidity N kB T R
      (complexDynamicFluidity
        (maxwellInerterModulus (distributedInertance m R) (dissipationTime m R η)
          (G / distributedInertance m R))) ω ∧
    0 < brownianPSDFromFluidity N kB T R
      (complexDynamicFluidity
        (jeffreysInerterModulus (distributedInertance m R) (dissipationTime m R η)
          (G / distributedInertance m R) (ηInf / η))) ω ∧
    0 < brownianPSDFromFluidity N kB T R
      (complexDynamicFluidity (springpotInerterModulus μ (distributedInertance m R) α)) ω ∧
    0 < brownianPSDFromFluidity N kB T R
      (complexDynamicFluidity
        (hydrodynamicMemoryModulus η μ32 (distributedInertance m R))) ω := by
  intro N kB T R η G ηInf μ α μ32 m ω
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hR : 0 < R := by norm_num [R]
  have hη : 0 < η := by norm_num [η]
  have hG : 0 < G := by norm_num [G]
  have hηInf : 0 ≤ ηInf := by norm_num [ηInf]
  have hμ : 0 < μ := by norm_num [μ]
  have hα0 : 0 < α := by norm_num [α]
  have hα2 : α < 2 := by norm_num [α]
  have hμ32 : 0 < μ32 := by norm_num [μ32]
  have hm : 0 < m := by positivity [m]
  have hω : ω ≠ 0 := by norm_num [ω]
  have hω_pos : 0 < ω := by norm_num [ω]
  have hmR : 0 < distributedInertance m R := by rw [distributedInertance_def]; positivity
  have hτ : 0 < dissipationTime m R η := by rw [dissipationTime_def]; positivity
  have hsin : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hcos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(twoSidedEvenPSD_viscousVACF N kB T hR.ne' hη.ne' hτ ω).1, Complex.ofReal_re,
      viscousFluidPSD_def]; dsimp [N, kB, T, R, η, m, ω]; rw [dissipationTime_def]; positivity
  · rw [kelvinSolidPSD_eq N kB T hη hm hR (Or.inr hω)]; dsimp [N, kB, T, R, η, G, m, ω]
    rw [distributedInertance_def, dissipationTime_def]; positivity
  · rw [maxwellInerterPSD_eq N kB T hG hη hm hR hω]; dsimp [N, kB, T, R, η, G, m, ω]
    rw [distributedInertance_def, dissipationTime_def]; positivity
  · rw [jeffreysInerterPSD_eq N kB T hG hη hηInf hm hR hω]; dsimp [N, kB, T, R, η, G, ηInf, m, ω]
    rw [distributedInertance_def, dissipationTime_def]; positivity
  · rw [springpotInerterPSD_eq N kB T hR hμ hα0 hα2 hm hω_pos]; dsimp [N, kB, T, R, μ, α, m, ω]
    rw [show (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring, distributedInertance_def,
      springpotCharacteristicTime_def]; positivity
  · rw [hydrodynamicMemoryPSD_eq N kB T hη hμ32 hmR hω_pos]; dsimp [N, kB, T, R, η, μ32, m, ω]
    rw [distributedInertance_def]; positivity

/-- **Non-vacuity witness for both Widom–Hinch characteristic-root regimes**: simultaneously
witnesses the real-root regime (`z = 4`, `ζ = 1`, `M = 1`, `4ζM ≤ z²`) and the
complex-conjugate-root regime for melamine in water (`ρ_p = 1570`, `ρ_f = 1000`, `R = 1`, `η = 1`,
`z² < 4ζM`), establishing distinct roots (`a ≠ b`), real-valued `widomHinchVACF` for all `t`,
non-zero initial value at `t = 0`, and the partial-fraction fluidity bridge
`widomHinchPartialFraction_eq_fluidity`. -/
theorem widomHinch_regimes_nonvacuity :
    let N : ℕ := 3; let kB : ℝ := 1; let T : ℝ := 1
    let z₁ : ℝ := 4; let ζ₁ : ℝ := 1; let M₁ : ℝ := 1
    let ρp : ℝ := 1570; let ρf : ℝ := 1000; let R : ℝ := 1; let η : ℝ := 1; let ω : ℝ := 1
    let μ32 := hydrodynamicInerpotCoeff R ρf η
    let mR := hydrodynamicDistributedInertance R ρp ρf
    let M₂ := 6 * Real.pi * R * mR
    let z₂ := 6 * Real.pi * R * μ32
    let ζ₂ := stokesDrag R η
    let a₁ := widomHinchRootA z₁ ζ₁ M₁; let b₁ := widomHinchRootB z₁ ζ₁ M₁
    let a₂ := widomHinchRootA z₂ ζ₂ M₂; let b₂ := widomHinchRootB z₂ ζ₂ M₂
    let w := (Complex.I * (ω : ℂ)) ^ (1 / 2 : ℂ)
    (4 * ζ₁ * M₁ ≤ z₁ ^ 2 ∧ a₁ ≠ b₁ ∧ a₁.im = 0 ∧ b₁.im = 0 ∧
      (∀ t : ℝ, (widomHinchVACF N kB T M₁ a₁ b₁ t).im = 0) ∧
      widomHinchVACF N kB T M₁ a₁ b₁ 0 ≠ 0) ∧
    (z₂ ^ 2 < 4 * ζ₂ * M₂ ∧ a₂ ≠ b₂ ∧ b₂ = starRingEnd ℂ a₂ ∧ a₂.im ≠ 0 ∧
      (∀ t : ℝ, (widomHinchVACF N kB T M₂ a₂ b₂ t).im = 0) ∧
      widomHinchVACF N kB T M₂ a₂ b₂ 0 ≠ 0 ∧
      ((N * kB * T / M₂ : ℝ) : ℂ) / (b₂ - a₂) *
        (b₂ / (w * (w + b₂)) - a₂ / (w * (w + a₂))) =
          (((N * kB * T) / (6 * Real.pi * R) : ℝ) : ℂ) *
            complexDynamicFluidity (hydrodynamicMemoryModulus η μ32 mR) ω ∧
      0 < (complexDynamicFluidity (hydrodynamicMemoryModulus η μ32 mR) ω).re) := by
  intro N kB T z₁ ζ₁ M₁ ρp ρf R η ω μ32 mR M₂ z₂ ζ₂ a₁ b₁ a₂ b₂ w
  have hM1 : M₁ ≠ 0 := by norm_num [M₁]
  have hdisc1 : 4 * ζ₁ * M₁ ≤ z₁ ^ 2 := by norm_num [z₁, ζ₁, M₁]
  have hroots1 := widomHinchRoots_real_regime hdisc1
  have hab1 : a₁ ≠ b₁ := by
    dsimp [a₁, b₁]; rw [hroots1.1, hroots1.2]; intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hre
    dsimp [z₁, ζ₁, M₁] at hre
    have hsqrt : 0 < Real.sqrt (4 ^ 2 - 4 * 1 * 1) := Real.sqrt_pos.mpr (by norm_num)
    have hsub : (4 + Real.sqrt (4 ^ 2 - 4 * 1 * 1)) / (2 * 1) -
        (4 - Real.sqrt (4 ^ 2 - 4 * 1 * 1)) / (2 * 1) = Real.sqrt (4 ^ 2 - 4 * 1 * 1) := by ring
    rw [hre, sub_self] at hsub; exact hsqrt.ne hsub
  have haim1 : a₁.im = 0 := by dsimp [a₁]; rw [hroots1.1, Complex.ofReal_im]
  have hbim1 : b₁.im = 0 := by dsimp [b₁]; rw [hroots1.2, Complex.ofReal_im]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hR : 0 < R := by norm_num [R]
  have hη : 0 < η := by norm_num [η]
  have hω : 0 < ω := by norm_num [ω]
  have hμ32 : 0 < μ32 := by dsimp [μ32, R, ρf, η]; rw [hydrodynamicInerpotCoeff_def]; positivity
  have hmR : 0 < mR := by
    dsimp [mR, R, ρp, ρf]; rw [hydrodynamicDistributedInertance_def]; positivity
  have hM2 : M₂ ≠ 0 := by dsimp [M₂]; positivity
  have hdisc2 : z₂ ^ 2 < 4 * ζ₂ * M₂ := by
    dsimp [z₂, ζ₂, M₂, μ32, mR, R, η, ρp, ρf]
    rw [hydrodynamicInerpotCoeff_def, hydrodynamicDistributedInertance_def, stokesDrag_def]
    have hsq : Real.sqrt (1000 * 1) ^ 2 = 1000 := by rw [mul_one]; exact Real.sq_sqrt (by norm_num)
    have hcalc1 : (6 * Real.pi * 1 * (1 * Real.sqrt (1000 * 1))) ^ 2 = 36000 * Real.pi ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, one_mul, hsq]; ring
    have hcalc2 : 4 * (6 * Real.pi * 1 * 1) *
        (6 * Real.pi * 1 * ((2 / 9) * 1 ^ 2 * 1000 * (1570 / 1000 + 1 / 2))) =
        66240 * Real.pi ^ 2 := by ring
    rw [hcalc1, hcalc2]
    have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith
  obtain ⟨hconj2, him2, hab2⟩ := widomHinchRoots_conj_regime hdisc2 hM2
  have him2_ne : a₂.im ≠ 0 := by
    dsimp [a₂]; rw [him2]
    exact div_ne_zero (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hdisc2)) (mul_ne_zero (by norm_num) hM2)
  have hsin : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hcos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨⟨hdisc1, hab1, haim1, hbim1, ?_, ?_⟩, ⟨hdisc2, hab2, hconj2, him2_ne, ?_, ?_, ?_, ?_⟩⟩
  · exact fun t ↦ widomHinchVACF_roots_im_eq_zero N kB T hM1 t
  · rw [widomHinchVACF_zero N kB T hM1 hab1]; norm_num [N, kB, T, M₁]
  · exact fun t ↦ widomHinchVACF_roots_im_eq_zero N kB T hM2 t
  · rw [widomHinchVACF_zero N kB T hM2 hab2]
    dsimp [M₂]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  · exact widomHinchPartialFraction_eq_fluidity N kB T hR hη.le hμ32.le hmR hω
      (ne_of_lt hdisc2)
  · rw [hydrodynamicMemoryFluidity_re hη.le hμ32.le hmR hω]; dsimp [ω]; positivity

private lemma hasDerivAt_inv_one_add_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ((-2 * t) / (1 + t ^ 2) ^ 2) t := by
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).fun_pow 2)).congr_deriv (by simp)
  exact (hden.inv (by positivity)).congr_deriv (by ring)

private lemma hasDerivAt_deriv_inv_one_add_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (-2 * x) / (1 + x ^ 2) ^ 2) ((6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) t :=
    ((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv (by simp)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t :=
    (((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).fun_pow 2)).fun_pow 2).congr_deriv
      (by simp)
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma norm_deriv_inv_one_add_sq_le (t : ℝ) :
    ‖(-2 * t) / (1 + t ^ 2) ^ 2‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2)]
  have htri : |-2 * t| ≤ 1 + t ^ 2 := by
    rw [abs_mul, abs_neg, abs_two]; nlinarith [sq_nonneg (1 - |t|), sq_abs t]
  calc |-2 * t| / (1 + t ^ 2) ^ 2
      ≤ (1 + t ^ 2) / (1 + t ^ 2) ^ 2 := div_le_div_of_nonneg_right htri (by positivity)
    _ = (1 + t ^ 2)⁻¹ := by
      rw [← one_div, div_eq_div_iff (by positivity) (by positivity)]; ring

private lemma norm_second_deriv_inv_one_add_sq_le (t : ℝ) :
    ‖(6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3‖ ≤ 6 * (1 + t ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3)]
  have htri : |6 * t ^ 2 - 2| ≤ 6 * (1 + t ^ 2) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  calc |6 * t ^ 2 - 2| / (1 + t ^ 2) ^ 3
      ≤ (6 * (1 + t ^ 2) ^ 2) / (1 + t ^ 2) ^ 3 := div_le_div_of_nonneg_right htri (by positivity)
    _ = 6 * (1 + t ^ 2)⁻¹ := by
      rw [← one_div, mul_one_div, div_eq_div_iff (by positivity) (by positivity)]; ring

/-- **Non-vacuity witness for Ornstein's Laplace identity, constitutive ODEs, and two-sided
Fourier constitutive laws**: witnesses (a) `realLaplaceTransform_ornsteinMSD_eq` at `N = 3`,
`k_B = 1`, `T = 1`, `R = 1`, `η = 1`, `m = 6π`, `s = 1` with strictly positive Laplace values,
(b) `maxwellInerter_constitutive_ode` and `jeffreysInerter_constitutive_ode` on `γ(t) = exp(-t)`
with explicit non-zero branch stresses at `t = 0`, and (c) `twoSidedFourier_inertoviscousStress`
and `twoSidedFourier_kelvinSolidStress` on `γ_s(t) = (1 + t²)⁻¹` with non-zero stress, strain
transform, and complex moduli. -/
theorem ornstein_and_constitutive_ode_nonvacuity :
    let N : ℕ := 3; let kB : ℝ := 1; let T : ℝ := 1
    let R : ℝ := 1; let η : ℝ := 1; let m : ℝ := 6 * Real.pi; let s : ℝ := 1
    let G : ℝ := 2; let ηInf : ℝ := 1; let mR : ℝ := 1
    let γ_ode : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let γ_ode' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    let γ_ode'' : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let γ_ode''' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    let τ₁ : ℝ → ℝ := fun t ↦ -2 * Real.exp (-t)
    let τ₂M : ℝ → ℝ := fun t ↦ mR * γ_ode'' t
    let τ₂J : ℝ → ℝ := fun t ↦ ηInf * γ_ode' t
    let τ₃J : ℝ → ℝ := fun t ↦ mR * γ_ode'' t
    let γ_s : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹; let G_k : ℝ := 1; let ω : ℝ := 1
    (LaplaceTransform.realLaplaceTransform
        (viscousVACF N kB T m (dissipationTime m R η)) s =
      (s ^ 2 / 2) * LaplaceTransform.realLaplaceTransform
        (ornsteinMSD N kB T R η (dissipationTime m R η)) s ∧
      0 < LaplaceTransform.realLaplaceTransform
        (ornsteinMSD N kB T R η (dissipationTime m R η)) s) ∧
    (γ_ode 0 ≠ 0 ∧ τ₁ 0 + (η / G) * deriv τ₁ 0 = η * γ_ode' 0 ∧
      ((τ₁ 0 + τ₂M 0) + (η / G) * deriv (fun x ↦ τ₁ x + τ₂M x) 0 =
        η * γ_ode' 0 + mR * γ_ode'' 0 + (η * mR / G) * γ_ode''' 0) ∧
      τ₁ 0 + τ₂M 0 ≠ 0 ∧
      ((τ₁ 0 + τ₂J 0 + τ₃J 0) + (η / G) * deriv (fun x ↦ τ₁ x + τ₂J x + τ₃J x) 0 =
        mR * ((η / mR) * (1 + ηInf / η) * γ_ode' 0 +
          (1 + (η * ηInf) / (mR * G)) * γ_ode'' 0 + (η / G) * γ_ode''' 0)) ∧
      τ₁ 0 + τ₂J 0 + τ₃J 0 ≠ 0) ∧
    (γ_s 0 ≠ 0 ∧ twoSidedFourier γ_s 0 ≠ 0 ∧
      inertoviscousStress η mR γ_s 0 ≠ 0 ∧ kelvinSolidStress G_k η mR γ_s 0 ≠ 0 ∧
      twoSidedFourier (inertoviscousStress η mR γ_s) ω =
        inertoviscousModulus η mR ω * twoSidedFourier γ_s ω ∧
      twoSidedFourier (kelvinSolidStress G_k η mR γ_s) ω =
        kelvinSolidModulus G_k η mR ω * twoSidedFourier γ_s ω ∧
      inertoviscousModulus η mR ω ≠ 0 ∧ kelvinSolidModulus G_k η mR ω ≠ 0) := by
  intro N kB T R η m s G ηInf mR γ_ode γ_ode' γ_ode'' γ_ode''' τ₁ τ₂M τ₂J τ₃J γ_s G_k ω
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hR : R ≠ 0 := by norm_num [R]
  have hη : η ≠ 0 := by norm_num [η]
  have hm : 0 < m := by positivity [m]
  have hs : 0 < s := by norm_num [s]
  have hτ : 0 < dissipationTime m R η := by rw [dissipationTime_def]; positivity
  have hlap_eq := realLaplaceTransform_ornsteinMSD_eq N kB T hR hη hτ hs
  have hvacf_lap := realLaplaceTransform_viscousVACF N kB T (m := m) hτ hs
  have hmsd_pos : 0 < LaplaceTransform.realLaplaceTransform
      (ornsteinMSD N kB T R η (dissipationTime m R η)) s := by
    have hvacf_pos : 0 < LaplaceTransform.realLaplaceTransform
        (viscousVACF N kB T m (dissipationTime m R η)) s := by
      rw [hvacf_lap]; dsimp [N, kB, T, m, s]; positivity
    rw [hlap_eq] at hvacf_pos; dsimp [s] at hvacf_pos ⊢; linarith
  have hexp_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
    fun x ↦ ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
  have hτ₁_deriv : HasDerivAt τ₁ 2 0 :=
    ((hexp_deriv 0).const_mul (-2 : ℝ)).congr_deriv (by simp)
  have hγ_ode' : HasDerivAt γ_ode' (γ_ode'' 0) 0 :=
    (hexp_deriv 0).fun_neg.congr_deriv (by simp [γ_ode''])
  have hγ_ode'' : HasDerivAt γ_ode'' (γ_ode''' 0) 0 :=
    (hexp_deriv 0).congr_deriv (by simp [γ_ode'''])
  have hmaxwell : τ₁ 0 + (η / G) * deriv τ₁ 0 = η * γ_ode' 0 := by
    rw [hτ₁_deriv.deriv]; dsimp [τ₁, γ_ode', η, G]; norm_num
  have hG : G ≠ 0 := by norm_num [G]
  have hmR : mR ≠ 0 := by norm_num [mR]
  have hmax_ode := (maxwellInerter_constitutive_ode (τ₂ := τ₂M) hG hη hmR 0
    hτ₁_deriv.differentiableAt hγ_ode'' hmaxwell (fun _ ↦ rfl)).2.1
  have hjef_ode := (jeffreysInerter_constitutive_ode (ηInf := ηInf) (τ₂ := τ₂J) (τ₃ := τ₃J)
    hG hη hmR 0 hτ₁_deriv.differentiableAt hγ_ode' hγ_ode'' hmaxwell
    (fun _ ↦ rfl) (fun _ ↦ rfl)).2.1
  let γ_s' : ℝ → ℝ := fun t ↦ (-2 * t) / (1 + t ^ 2) ^ 2
  let γ_s'' : ℝ → ℝ := fun t ↦ (6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3
  have h1 := hasDerivAt_inv_one_add_sq
  have h2 := hasDerivAt_deriv_inv_one_add_sq
  have htop : Tendsto γ_s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
  have hbot : Tendsto γ_s atBot (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
        (tendsto_neg_atBot_atTop (G := ℝ))).congr (fun t ↦ by simp)
    have hden : Tendsto (fun t : ℝ ↦ 1 + t ^ 2) atBot atTop :=
      tendsto_const_nhds.add_atTop hsq
    exact tendsto_inv_atTop_zero.comp hden
  have htop' : Tendsto γ_s' atTop (𝓝 0) := squeeze_zero_norm norm_deriv_inv_one_add_sq_le htop
  have hbot' : Tendsto γ_s' atBot (𝓝 0) := squeeze_zero_norm norm_deriv_inv_one_add_sq_le hbot
  have hγ_int : Integrable γ_s := integrable_inv_one_add_sq
  have hγ'_int : Integrable γ_s' := integrable_inv_one_add_sq.mono'
    (Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)).aestronglyMeasurable
    (Filter.Eventually.of_forall norm_deriv_inv_one_add_sq_le)
  have hγ''_int : Integrable γ_s'' := (integrable_inv_one_add_sq.const_mul 6).mono'
    (Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)).aestronglyMeasurable
    (Filter.Eventually.of_forall norm_second_deriv_inv_one_add_sq_le)
  have hfour_0 : twoSidedFourier γ_s 0 = (1 / 2 : ℂ) := by
    rw [twoSidedFourier_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      integral_complex_ofReal]
    rw [show ∫ t : ℝ, γ_s t = Real.pi from integral_univ_inv_one_add_sq]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hderiv0 : deriv γ_s 0 = 0 := by rw [(h1 0).deriv]; norm_num
  have hderiv2_0 : deriv (deriv γ_s) 0 = -2 := by
    rw [show deriv γ_s = γ_s' from funext fun t ↦ (h1 t).deriv, (h2 0).deriv]; norm_num
  refine ⟨⟨hlap_eq, hmsd_pos⟩, ⟨?_, hmaxwell, hmax_ode, ?_, hjef_ode, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp [γ_ode]; norm_num
  · dsimp [τ₁, τ₂M, γ_ode'', mR]; norm_num
  · dsimp [τ₁, τ₂J, τ₃J, γ_ode', γ_ode'', ηInf, mR]; norm_num
  · dsimp [γ_s]; norm_num
  · rw [hfour_0]; norm_num
  · rw [inertoviscousStress_def, hderiv0, hderiv2_0]; dsimp [η, mR]; norm_num
  · rw [kelvinSolidStress_def, hderiv0, hderiv2_0]; dsimp [G_k, η, mR, γ_s]; norm_num
  · exact twoSidedFourier_inertoviscousStress ω h1 h2 htop hbot htop' hbot' hγ_int hγ'_int hγ''_int
  · exact twoSidedFourier_kelvinSolidStress ω h1 h2 htop hbot htop' hbot' hγ_int hγ'_int hγ''_int
  · intro h0; have him := congrArg Complex.im h0
    rw [inertoviscousModulus_def] at him; dsimp [η, mR, ω] at him; simp at him
  · intro h0; have him := congrArg Complex.im h0
    rw [kelvinSolidModulus_def] at him; dsimp [G_k, η, mR, ω] at him; simp at him

end Papers.arxiv_2602_02297
