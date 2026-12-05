module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Berenstein, Upamanyu Moitra, "Analytic Bootstrap Solution for Quantum Mechanics on a Circle",
arXiv:2610.36031 (v1), https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/


public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2610_36031.CircleCurrentAndDispersion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Fourier Measure Reconstruction, Parseval Current Form, and Sine-Series Phase

Formalization of bootstrap Toeplitz moment positivity, density invariance and kinetic-momentum
separation for the degenerate time-reversed pair `|E, a⟩, |E, -a⟩`, polar kinetic-momentum
identities, exact Fourier reconstruction of the probability measure `μ(θ) = |ψ(θ)|^2`, Parseval
quadratic-form identities for `(2π J)^2`, Brillouin-zone holonomy folding, dual Toeplitz
convolution for the inverse measure `1 / μ(θ)`, and the sine-series phase formula.

## Main declarations

* `CircleSchrodinger.fourierMoment_neg_eq_conj`,
  `CircleSchrodinger.toeplitz_moment_quadForm_eq_integral`,
  `CircleSchrodinger.re_toeplitz_moment_quadForm_nonneg`,
  `CircleSchrodinger.toeplitz_fourierMoment_neg_eq`: bootstrap Toeplitz quadratic-form integral
  representation and positivity.
* `CircleSchrodinger.probDensity_conj`, `CircleSchrodinger.mixed_probDensity_conj_eq`,
  `CircleSchrodinger.fourierMoment_conj_eq`, `CircleSchrodinger.mixed_fourierMoment_conj_eq`,
  `CircleSchrodinger.mixed_expectation_kinMomentum_conj`,
  `CircleSchrodinger.eq_of_mixed_kinMomentum_eq`: density/moment invariance and kinetic-momentum
  resolution of the degenerate pair `|E, a⟩, |E, -a⟩`.
* `CircleSchrodinger.kinMomentum_polar_eq`, `CircleSchrodinger.kinMomentum_polar_mul_conj`,
  `CircleSchrodinger.expectation_kinMomentum_polar`,
  `CircleSchrodinger.fourierCoeffOn_probCurrent_eq_zero`: polar momentum formulas and vanishing
  nonzero Fourier modes of the stationary current.
* `CircleSchrodinger.fourierCoeffOn_probDensity_eq`,
  `CircleSchrodinger.fourierCoeff_lift_probDensity_eq`,
  `CircleSchrodinger.summable_norm_fourierMoment`,
  `CircleSchrodinger.summable_sq_mul_norm_sq_fourierMoment`,
  `CircleSchrodinger.hasSum_fourierMoment_exp_neg_probDensity`,
  `CircleSchrodinger.hasSum_fourierMoment_probDensity`,
  `CircleSchrodinger.probDensity_eq_cosine_tsum`: exact Fourier series reconstruction of `μ(θ)`.
* `CircleSchrodinger.current_sq_eq_density_integral`,
  `CircleSchrodinger.trigCosPotential_current_sq_eq_bilateral_tsum`,
  `CircleSchrodinger.trigCosPotential_current_sq_eq_even_tsum`: Parseval quadratic-form
  identities for `(2π J)^2`.
* `CircleSchrodinger.holonomy_mod_one_eq_integral_inv_probDensity`,
  `CircleSchrodinger.invDensityMoment`, `CircleSchrodinger.summable_norm_invDensityMoment`,
  `CircleSchrodinger.hasSum_invDensityMoment`,
  `CircleSchrodinger.hasSum_toeplitz_invDensityMoment`,
  `CircleSchrodinger.hasSum_even_toeplitz_invDensityMoment`,
  `CircleSchrodinger.phase_sub_eq_sine_tsum`: Brillouin-zone holonomy folding, inverse-measure
  Fourier moments, Toeplitz convolution, and the repaired sine-series phase formula.

## Source correspondence

- `arXiv:2610.36031v1`, Section 1 (`qmc_draft_v1.tex`, lines 74–92) and Appendix (lines 287,
  324): `toeplitz_moment_quadForm_eq_integral`, `re_toeplitz_moment_quadForm_nonneg`,
  `toeplitz_fourierMoment_neg_eq`.
- `arXiv:2610.36031v1`, Section 2 (`qmc_draft_v1.tex`, lines 120–160, 192–198):
  - Lines 121–124: `mixed_probDensity_conj_eq`, `mixed_fourierMoment_conj_eq`,
    `mixed_expectation_kinMomentum_conj`, `eq_of_mixed_kinMomentum_eq`.
  - Eq. `(127)`: `fourierCoeffOn_probDensity_eq`,
    `fourierCoeff_lift_probDensity_eq`, `summable_norm_fourierMoment`,
    `hasSum_fourierMoment_exp_neg_probDensity`, `hasSum_fourierMoment_probDensity`,
    `probDensity_eq_cosine_tsum`.
  - Line 142 and Eqs. `(150)`, `(156)`:
    `fourierCoeffOn_probCurrent_eq_zero`, `kinMomentum_polar_mul_conj`,
    `expectation_kinMomentum_polar`.
  - Line 196 (integrating Eq. `(194)` `\label{eq:jsqmeas}`):
    `current_sq_eq_density_integral`, `trigCosPotential_current_sq_eq_bilateral_tsum`,
    `trigCosPotential_current_sq_eq_even_tsum`.
- `arXiv:2610.36031v1`, Appendix (`qmc_draft_v1.tex`, lines 291–328):
  - Eq. `(293)`: `holonomy_mod_one_eq_integral_inv_probDensity`.
  - Eq. `(322)` and line 324: `invDensityMoment`,
    `summable_norm_invDensityMoment`, `hasSum_invDensityMoment`,
    `hasSum_toeplitz_invDensityMoment`, `hasSum_even_toeplitz_invDensityMoment`,
    `phase_sub_eq_sine_tsum`.

## Formalization Notes

- **Eq. `(322)`**: integrating `W'(θ) + a = J / μ(θ)` from `-π` to `θ`
  includes the basepoint subtraction `W(θ) - W(-π)` and multiplies the sine series by the
  probability current `J`, giving `2 J ∑_{n=1}^∞ (b_n / n) sin(n θ)` (`phase_sub_eq_sine_tsum`).

## Implementation notes

- **Eq. `(127)`**: for general non-even potentials without `t_{-n} = t_n`,
  Fourier inversion of `t_n = ∫_{-π}^{π} e^{i n θ} μ(θ) dθ` carries `e^{-i n θ}`
  (`hasSum_fourierMoment_exp_neg_probDensity`), agreeing with `e^{i n θ}` under moment parity
  `t_{-n} = t_n` (`hasSum_fourierMoment_probDensity`).
-/

public section

open Complex MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2610_36031

namespace CircleSchrodinger

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma hasDerivAt_ofReal {g : ℝ → ℝ} {g' : ℝ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) (g' : ℂ) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_exp_I_ofReal {W : ℝ → ℝ} {W' : ℝ} {θ : ℝ} (hW : HasDerivAt W W' θ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((W t : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((W θ : ℝ) : ℂ)) * (Complex.I * ((W' : ℝ) : ℂ))) θ :=
  ((hasDerivAt_ofReal hW).const_mul Complex.I).cexp

private lemma star_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) :=
  Complex.ext (by simp [Complex.normSq]) (by simp; ring)

private lemma conj_exp_I_mul_real (a θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))) =
      Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma continuous_exp_I_mul (c : ℂ) :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * c * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma periodic_pi_eq {E : Type*} {f : ℝ → E} (hper : Function.Periodic f (2 * Real.pi)) :
    f Real.pi = f (-Real.pi) := by
  have h : Real.pi = -Real.pi + 2 * Real.pi := by ring
  nth_rw 1 [h]; exact hper (-Real.pi)

private lemma intervalIntegral_periodic_deriv_eq_zero {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hcont : Continuous (deriv f)) :
    ∫ θ in -Real.pi..Real.pi, deriv f θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hf θ).hasDerivAt)
    (hcont.intervalIntegrable (-Real.pi) Real.pi), periodic_pi_eq hper, sub_self]

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun θ ↦ by
  have hfun : (fun t : ℝ ↦ f (t + T)) = f := funext hper
  calc deriv f (θ + T) = deriv (fun t : ℝ ↦ f (t + T)) θ := (deriv_comp_add_const f T θ).symm
    _ = deriv f θ := by rw [hfun]

private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have hj : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun θ : ℝ ↦ ∑ i ∈ s, f i θ) volume a b := by
      have hfn : (∑ i ∈ s, f i) = fun θ : ℝ ↦ ∑ i ∈ s, f i θ :=
        funext fun θ ↦ Finset.sum_apply θ s f
      exact hfn ▸ IntervalIntegrable.sum s hs
    simp only [Finset.sum_insert hjs]
    rw [intervalIntegral.integral_add hj hsum, ih hs]

private lemma continuous_periodic_lift {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Continuous f) :
    Continuous (hper.lift : AddCircle (2 * Real.pi) → E) :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
    (by simpa [Function.comp_def, hper.lift_coe] using hf)

private lemma fourier_coe_two_pi (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

private lemma fourierCoeff_periodic_lift {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (n : ℤ) :
    fourierCoeff (hper.lift : AddCircle (2 * Real.pi) → ℂ) n =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in -Real.pi..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * f θ := by
  rw [fourierCoeff_eq_intervalIntegral _ n (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul, one_div]
  push_cast; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [smul_eq_mul, hper.lift_coe, fourier_coe_two_pi (-n) θ]
  push_cast; ring_nf

private lemma summable_norm_of_sq_mul_le {c : ℤ → ℂ} {M : ℝ}
    (hM : ∀ n : ℤ, |(n : ℝ)| ^ 2 * ‖c n‖ ≤ M) :
    Summable (fun n : ℤ ↦ ‖c n‖) := by
  let B : ℝ := max M 0
  have hnat : Summable (fun n : ℕ ↦ B * (1 / ((n : ℝ) ^ 2))) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left B
  have hpos : Summable (fun n : ℕ ↦ ‖c (n : ℤ)‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnat)
    have h1 := hM ((n + 1 : ℕ) : ℤ)
    rw [sq_abs] at h1; push_cast at h1 ⊢
    have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    calc ‖c ((n : ℤ) + 1)‖
        ≤ B / ((n : ℝ) + 1) ^ 2 := (le_div_iff₀ hn).mpr (by linarith [le_max_left M 0])
      _ = B * (1 / ((n : ℝ) + 1) ^ 2) := by ring
  have hneg : Summable (fun n : ℕ ↦ ‖c (-(n : ℤ))‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnat)
    have h1 := hM (-((n + 1 : ℕ) : ℤ))
    rw [sq_abs] at h1; push_cast at h1 ⊢
    have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have hsq : (-((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) ^ 2 := by ring
    rw [hsq] at h1
    calc ‖c (-((n : ℤ) + 1))‖
        ≤ B / ((n : ℝ) + 1) ^ 2 := (le_div_iff₀ hn).mpr (by linarith [le_max_left M 0])
      _ = B * (1 / ((n : ℝ) + 1) ^ 2) := by ring
  exact Summable.of_nat_of_neg hpos hneg

private lemma contDiff_two_probDensity {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hV : Continuous V) :
    ContDiff ℝ 2 (probDensity ψ) := by
  have hc2 : ContDiff ℝ 2 ψ := hψ.contDiff_two hV
  have hfun : probDensity ψ = fun θ : ℝ ↦ (starRingEnd ℂ (ψ θ) * ψ θ).re := by
    ext θ; simp [probDensity_apply, Complex.normSq]
  rw [hfun]
  exact Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hc2).mul hc2)

private lemma even_real_of_conj_of_even {b : ℤ → ℂ}
    (hconj : ∀ n : ℤ, b (-n) = starRingEnd ℂ (b n))
    (heven : ∀ n : ℤ, b (-n) = b n) (n : ℤ) :
    b n = ((b n).re : ℂ) := by
  have hs : starRingEnd ℂ (b n) = b n := by rw [← hconj, heven]
  exact Complex.ext rfl (by
    have him := congrArg Complex.im hs
    simp only [Complex.conj_im] at him
    simp only [Complex.ofReal_im]; linarith)

private lemma even_real_tsum_cos_of_hasSum_exp {b : ℤ → ℂ} {y θ : ℝ}
    (hval : HasSum (fun n : ℤ ↦ b n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) (y : ℂ))
    (hconj : ∀ n : ℤ, b (-n) = starRingEnd ℂ (b n))
    (heven : ∀ n : ℤ, b (-n) = b n) :
    Summable (fun n : ℕ ↦ (b (n + 1)).re * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) ∧
      y = (b 0).re + 2 * ∑' n : ℕ, (b (n + 1)).re * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
  have hb_real := even_real_of_conj_of_even hconj heven
  have hre : HasSum (fun n : ℤ ↦ (b n).re * Real.cos ((n : ℝ) * θ)) y := by
    have hy_re : Complex.reCLM (y : ℂ) = y := by
      simp only [Complex.reCLM_apply, Complex.ofReal_re]
    rw [← hy_re]
    refine (Complex.reCLM.hasSum hval).congr_fun fun n ↦ ?_
    simp only [Complex.reCLM_apply]
    have hexp : Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    calc (b n).re * Real.cos ((n : ℝ) * θ)
        = (b n).re * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).re := by
            rw [hexp, Complex.exp_ofReal_mul_I_re]
      _ = (((b n).re : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).re :=
            (Complex.re_ofReal_mul _ _).symm
      _ = (b n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).re := by
            rw [← hb_real n]
  let u : ℤ → ℝ := fun n ↦ (b n).re * Real.cos ((n : ℝ) * θ)
  have hu_nat : Summable (fun n : ℕ ↦ u n) := hre.summable.comp_injective Nat.cast_injective
  have hu_neg : Summable (fun n : ℕ ↦ u (-(n : ℤ))) :=
    hre.summable.comp_injective (neg_injective.comp Nat.cast_injective)
  have hu_even : ∀ n : ℕ, u (-(n : ℤ)) = u n := fun n ↦ by
    simp only [u, heven (n : ℤ), Int.cast_neg, neg_mul, Real.cos_neg]
  have hu_shift : Summable (fun n : ℕ ↦ (b (n + 1)).re * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) :=
    ((summable_nat_add_iff 1).mpr hu_nat).congr fun n ↦ by simp only [u]; push_cast; rfl
  refine ⟨hu_shift, ?_⟩
  have hy : y = ∑' n : ℤ, u n := hre.tsum_eq.symm
  rw [hy, Summable.tsum_of_nat_of_neg hu_nat hu_neg, tsum_congr hu_even,
    hu_nat.tsum_eq_zero_add]
  have hu0 : u ((0 : ℕ) : ℤ) = (b 0).re := by simp [u]
  have hshift_eq : (∑' n : ℕ, u ((n + 1 : ℕ) : ℤ)) =
      ∑' n : ℕ, (b (n + 1)).re * Real.cos (((n + 1 : ℕ) : ℝ) * θ) :=
    tsum_congr fun n ↦ by simp only [u]; push_cast; rfl
  have hu0' : u 0 = (b 0).re := by simp [u]
  linarith [hu0, hu0', hshift_eq]

private lemma hasSum_sq_fourierCoeff_periodic_lift {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Continuous f) :
    HasSum (fun n : ℤ ↦ ‖fourierCoeff (hper.lift : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖f θ‖ ^ 2) := by
  let Fc : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_periodic_lift hper hf⟩
  let fLp := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ Fc
  have hparseval := hasSum_sq_fourierCoeff fLp
  have hcoeff : (fun n : ℤ ↦ ‖fourierCoeff (⇑fLp) n‖ ^ 2) =
      fun n : ℤ ↦ ‖fourierCoeff (hper.lift : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 := by
    ext n; rw [fourierCoeff_toLp Fc n]; rfl
  have hae : (fun t : AddCircle (2 * Real.pi) ↦ ‖fLp t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle]
      fun t : AddCircle (2 * Real.pi) ↦ ‖Fc t‖ ^ 2 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) AddCircle.haarAddCircle (𝕜 := ℂ) Fc]
      with t ht
    rw [ht]
  have hint : (∫ t : AddCircle (2 * Real.pi), ‖fLp t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖f θ‖ ^ 2 := by
    rw [MeasureTheory.integral_congr_ae hae, AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
        (fun t : AddCircle (2 * Real.pi) ↦ ‖Fc t‖ ^ 2),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    congr 1
  rwa [hcoeff, hint] at hparseval

/-! ### 1. Bootstrap Toeplitz Moment Positivity -/

section ToeplitzPositivity

/-- Reality of `probDensity` gives `fourierMoment ψ (-n) = conj (fourierMoment ψ n)` for every
wavefunction `ψ`. -/
theorem fourierMoment_neg_eq_conj (ψ : ℝ → ℂ) (n : ℤ) :
    fourierMoment ψ (-n) = starRingEnd ℂ (fourierMoment ψ n) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [fourierMoment_apply, fourierMoment_apply, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal]
  have hc := conj_exp_I_mul_real (n : ℝ) θ
  push_cast at hc ⊢
  rw [hc]; ring_nf

/-- Bootstrap Toeplitz quadratic-form identity: for any continuous wavefunction `ψ`,
`v^* T_N(μ) v = ∫_{-π}^{π} |∑_{j=0}^{N-1} v_j e^{i j θ}|^2 μ(θ) dθ`. -/
theorem toeplitz_moment_quadForm_eq_integral {ψ : ℝ → ℂ} (hψ : Continuous ψ) (N : ℕ)
    (v : Fin N → ℂ) :
    ∑ i : Fin N, ∑ j : Fin N,
        starRingEnd ℂ (v i) * Matrix.toeplitz N (fun d : ℤ ↦ fourierMoment ψ (-d)) i j * v j =
      ((∫ θ in -Real.pi..Real.pi,
        Complex.normSq (∑ j : Fin N,
          v j * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))) *
          probDensity ψ θ : ℝ) : ℂ) := by
  simp only [Matrix.toeplitz_apply]
  have hμ_cont : Continuous (fun θ : ℝ ↦ (probDensity ψ θ : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hψ)
  rw [← intervalIntegral.integral_ofReal]
  have hpt : (fun θ : ℝ ↦
      ((Complex.normSq (∑ j : Fin N,
          v j * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))) *
          probDensity ψ θ : ℝ) : ℂ)) =
      fun θ : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
        (starRingEnd ℂ (v i) * v j) *
          (Complex.exp (Complex.I * ((-((i : ℤ) - (j : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ)) := by
    ext θ
    rw [Complex.ofReal_mul, ← star_mul_self_eq_normSq, map_sum,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum Finset.univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((i : ℕ) : ℂ) * (θ : ℂ))) =
        Complex.exp (-Complex.I * ((i : ℕ) : ℂ) * (θ : ℂ)) := by
      simpa using conj_exp_I_mul_real (i : ℝ) θ
    rw [hconj]
    have hexp : Complex.exp (-Complex.I * ((i : ℕ) : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((-((i : ℤ) - (j : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc starRingEnd ℂ (v i) * Complex.exp (-Complex.I * ((i : ℕ) : ℂ) * (θ : ℂ)) *
          (v j * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))) * (probDensity ψ θ : ℂ)
        = (starRingEnd ℂ (v i) * v j) *
            ((Complex.exp (-Complex.I * ((i : ℕ) : ℂ) * (θ : ℂ)) *
              Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))) *
              (probDensity ψ θ : ℂ)) := by ring
      _ = (starRingEnd ℂ (v i) * v j) *
            (Complex.exp (Complex.I * ((-((i : ℤ) - (j : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) *
              (probDensity ψ θ : ℂ)) := by rw [hexp]
  have hint (i j : Fin N) : IntervalIntegrable
      (fun θ : ℝ ↦ (starRingEnd ℂ (v i) * v j) *
        (Complex.exp (Complex.I * ((-((i : ℤ) - (j : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ))) volume (-Real.pi) Real.pi :=
    (continuous_const.mul
      ((continuous_exp_I_mul _).mul hμ_cont)).intervalIntegrable (-Real.pi) Real.pi
  have hint_row (i : Fin N) : IntervalIntegrable
      (fun θ : ℝ ↦ ∑ j : Fin N, (starRingEnd ℂ (v i) * v j) *
        (Complex.exp (Complex.I * ((-((i : ℤ) - (j : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ))) volume (-Real.pi) Real.pi := by
    have hfn : (∑ j : Fin N, fun θ : ℝ ↦ (starRingEnd ℂ (v i) * v j) *
        (Complex.exp (Complex.I * ((-((i : ℤ) - (j : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ))) =
      fun θ : ℝ ↦ ∑ j : Fin N, (starRingEnd ℂ (v i) * v j) *
        (Complex.exp (Complex.I * ((-((i : ℤ) - (j : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ)) := funext fun θ ↦ Finset.sum_apply θ Finset.univ _
    exact hfn ▸ IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
  rw [hpt, intervalIntegral_finset_sum Finset.univ fun i _ ↦ hint_row i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← fourierMoment_apply]
  ring

/-- Bootstrap Toeplitz positivity: the real part of the `N × N` moment Toeplitz quadratic form
is nonnegative for every `v : Fin N → ℂ`. -/
theorem re_toeplitz_moment_quadForm_nonneg {ψ : ℝ → ℂ} (hψ : Continuous ψ) (N : ℕ)
    (v : Fin N → ℂ) :
    0 ≤ (∑ i : Fin N, ∑ j : Fin N,
      starRingEnd ℂ (v i) * Matrix.toeplitz N (fun d : ℤ ↦ fourierMoment ψ (-d)) i j * v j).re := by
  rw [toeplitz_moment_quadForm_eq_integral hψ N v, Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- Under moment parity `fourierMoment ψ (-d) = fourierMoment ψ d`, the bootstrap Toeplitz
matrix coincides with `Matrix.toeplitz N (fourierMoment ψ)`. -/
theorem toeplitz_fourierMoment_neg_eq {ψ : ℝ → ℂ}
    (heven : ∀ d : ℤ, fourierMoment ψ (-d) = fourierMoment ψ d) (N : ℕ) :
    Matrix.toeplitz N (fun d : ℤ ↦ fourierMoment ψ (-d)) =
      Matrix.toeplitz N (fourierMoment ψ) := by
  ext i j; simp only [Matrix.toeplitz_apply, heven]

end ToeplitzPositivity

/-! ### 2. Degenerate Pair Density Invariance and Kinetic-Momentum Separation -/

section DegeneratePairSeparation

/-- Time-reversal invariance of the probability density `|ψ*(θ)|^2 = |ψ(θ)|^2`. -/
@[grind =]
theorem probDensity_conj (ψ : ℝ → ℂ) (θ : ℝ) :
    probDensity (starRingEnd ℂ ∘ ψ) θ = probDensity ψ θ := by
  simp [probDensity_apply]

/-- Convex or affine mixtures `p₁ |E, a⟩⟨E, a| + p₂ |E, -a⟩⟨E, -a|` with `p₁ + p₂ = 1`
have identical position-space probability density `probDensity ψ`. -/
theorem mixed_probDensity_conj_eq (ψ : ℝ → ℂ) {p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) (θ : ℝ) :
    p₁ * probDensity ψ θ + p₂ * probDensity (starRingEnd ℂ ∘ ψ) θ = probDensity ψ θ := by
  rw [probDensity_conj]
  linear_combination probDensity ψ θ * hp

/-- Time-reversal invariance of all Fourier moments `t_n[ψ*] = t_n[ψ]`. -/
@[grind =]
theorem fourierMoment_conj_eq (ψ : ℝ → ℂ) (n : ℤ) :
    fourierMoment (starRingEnd ℂ ∘ ψ) n = fourierMoment ψ n := by
  simp [fourierMoment_apply]

/-- Affine mixtures of `|E, a⟩` and `|E, -a⟩ = |E, a⟩*` with `p₁ + p₂ = 1` leave every
Fourier moment `fourierMoment ψ n` unchanged. -/
theorem mixed_fourierMoment_conj_eq (ψ : ℝ → ℂ) {p₁ p₂ : ℂ} (hp : p₁ + p₂ = 1) (n : ℤ) :
    p₁ * fourierMoment ψ n + p₂ * fourierMoment (starRingEnd ℂ ∘ ψ) n = fourierMoment ψ n := by
  rw [fourierMoment_conj_eq]
  linear_combination fourierMoment ψ n * hp

/-- Mixed kinetic-momentum expectation across the degenerate pair `(ψ, a)` and `(ψ*, -a)`
evaluates to `(p₁ - p₂) * (2π J)`. -/
theorem mixed_expectation_kinMomentum_conj {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (p₁ p₂ : ℝ) :
    (p₁ : ℂ) * (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) * kinMomentum a ψ θ) +
      (p₂ : ℂ) * (∫ θ in -Real.pi..Real.pi,
        starRingEnd ℂ ((starRingEnd ℂ ∘ ψ) θ) * kinMomentum (-a) (starRingEnd ℂ ∘ ψ) θ) =
      (((p₁ - p₂) * (2 * Real.pi * probCurrent a ψ 0) : ℝ) : ℂ) := by
  rw [expectation_kinMomentum_eq_two_pi_mul_current hψ,
    expectation_kinMomentum_eq_two_pi_mul_current (conj_isCircleEigenstate hψ),
    probCurrent_conj a (hψ.2.1 0)]
  push_cast; ring

/-- When `probCurrent a ψ 0 ≠ 0`, the affine weights `(p₁, p₂)` with `p₁ + p₂ = 1` of a
degenerate-pair mixture are uniquely determined by the mixed kinetic-momentum expectation. -/
theorem eq_of_mixed_kinMomentum_eq {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hJ : probCurrent a ψ 0 ≠ 0)
    {p₁ p₂ q₁ q₂ : ℝ} (hp : p₁ + p₂ = 1) (hq : q₁ + q₂ = 1)
    (hmix :
      (p₁ : ℂ) * (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) * kinMomentum a ψ θ) +
        (p₂ : ℂ) * (∫ θ in -Real.pi..Real.pi,
          starRingEnd ℂ ((starRingEnd ℂ ∘ ψ) θ) * kinMomentum (-a) (starRingEnd ℂ ∘ ψ) θ) =
      (q₁ : ℂ) * (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) * kinMomentum a ψ θ) +
        (q₂ : ℂ) * (∫ θ in -Real.pi..Real.pi,
          starRingEnd ℂ ((starRingEnd ℂ ∘ ψ) θ) * kinMomentum (-a) (starRingEnd ℂ ∘ ψ) θ)) :
    p₁ = q₁ ∧ p₂ = q₂ := by
  rw [mixed_expectation_kinMomentum_conj hψ p₁ p₂,
    mixed_expectation_kinMomentum_conj hψ q₁ q₂] at hmix
  have hreal : (p₁ - p₂) * (2 * Real.pi * probCurrent a ψ 0) =
      (q₁ - q₂) * (2 * Real.pi * probCurrent a ψ 0) := Complex.ofReal_injective hmix
  have h2piJ : 2 * Real.pi * probCurrent a ψ 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hJ
  have hdiff : p₁ - p₂ = q₁ - q₂ := mul_right_cancel₀ h2piJ hreal
  exact ⟨by linarith, by linarith⟩

end DegeneratePairSeparation

/-! ### 3. Polar Momentum Identities and Stationary Current Zero Modes -/

section PolarMomentumAndCurrentModes

/-- Pointwise polar kinetic-momentum formula
`p̃ ψ(θ) = (-i R'(θ) / R(θ) + a + W'(θ)) ψ(θ)` at any nonvanishing modulus point `R(θ) ≠ 0`. -/
theorem kinMomentum_polar_eq (a : ℝ) {ψ : ℝ → ℂ} {R W : ℝ → ℝ} {θ : ℝ}
    (hpolar : ∀ t : ℝ, ψ t = (R t : ℂ) * Complex.exp (Complex.I * (W t : ℂ)))
    (hR : DifferentiableAt ℝ R θ) (hW : DifferentiableAt ℝ W θ) (hR_ne : R θ ≠ 0) :
    kinMomentum a ψ θ =
      (-Complex.I * ((deriv R θ / R θ : ℝ) : ℂ) + (a : ℂ) + ((deriv W θ : ℝ) : ℂ)) * ψ θ := by
  have hdψ : deriv ψ θ =
      (((deriv R θ : ℝ) : ℂ) + Complex.I * ((R θ : ℂ) * ((deriv W θ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (W θ : ℂ)) := by
    rw [show ψ = fun t : ℝ ↦ (R t : ℂ) * Complex.exp (Complex.I * (W t : ℂ)) from funext hpolar]
    have hmul := (hasDerivAt_ofReal hR.hasDerivAt).fun_mul (hasDerivAt_exp_I_ofReal hW.hasDerivAt)
    rw [hmul.deriv]; ring
  rw [kinMomentum_eq, hdψ, hpolar θ]
  have hRc : (R θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_ne
  push_cast; field_simp [hRc]; ring_nf; simp only [Complex.I_sq]; ring

/-- Bilinear polar kinetic-momentum density
`ψ*(θ) (-i D_θ ψ(θ)) = ψ*(θ) (-i R'(θ) / R(θ) + a + W'(θ)) ψ(θ)`. -/
theorem kinMomentum_polar_mul_conj (a : ℝ) {ψ : ℝ → ℂ} {R W : ℝ → ℝ} {θ : ℝ}
    (hpolar : ∀ t : ℝ, ψ t = (R t : ℂ) * Complex.exp (Complex.I * (W t : ℂ)))
    (hR : DifferentiableAt ℝ R θ) (hW : DifferentiableAt ℝ W θ) (hR_ne : R θ ≠ 0) :
    starRingEnd ℂ (ψ θ) * kinMomentum a ψ θ =
      starRingEnd ℂ (ψ θ) *
        ((-Complex.I * ((deriv R θ / R θ : ℝ) : ℂ) + (a : ℂ) +
          ((deriv W θ : ℝ) : ℂ)) * ψ θ) := by
  rw [kinMomentum_polar_eq a hpolar hR hW hR_ne]

/-- Polar integral representation of the kinetic-momentum expectation
`⟨p̃⟩ = ∫_{-π}^{π} R(θ)^2 (a + W'(θ)) dθ` for a circle eigenstate. -/
theorem expectation_kinMomentum_polar {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (hψ : IsCircleEigenstate V a E ψ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR : Differentiable ℝ R) (hW : Differentiable ℝ W) :
    ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) * kinMomentum a ψ θ =
      ((∫ θ in -Real.pi..Real.pi, R θ ^ 2 * (a + deriv W θ) : ℝ) : ℂ) := by
  rw [expectation_kinMomentum_eq_two_pi_mul_current hψ]
  have hpt : (fun θ : ℝ ↦ R θ ^ 2 * (a + deriv W θ)) = fun _ : ℝ ↦ probCurrent a ψ 0 := by
    ext θ
    rw [add_comm a (deriv W θ), ← probCurrent_polar a hpolar hR hW θ, probCurrent_eq_const hψ θ]
  rw [hpt, intervalIntegral.integral_const, smul_eq_mul]; congr 1; ring

/-- All nonzero Fourier coefficients of the stationary probability current `probCurrent a ψ`
on `[-π, π]` vanish. -/
theorem fourierCoeffOn_probCurrent_eq_zero {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hab : -Real.pi < Real.pi) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hab (fun θ : ℝ ↦ (probCurrent a ψ θ : ℂ)) n = 0 := by
  have hconst : (fun θ : ℝ ↦ (probCurrent a ψ θ : ℂ)) =
      fun θ : ℝ ↦ (probCurrent a ψ 0 : ℂ) +
        0 * fourier 0 (θ : AddCircle (Real.pi - (-Real.pi))) := by
    ext θ; rw [probCurrent_eq_const hψ θ]; simp
  rw [hconst, TauCeti.fourierCoeffOn_const_add_mul_fourier hab (probCurrent a ψ 0 : ℂ) 0 0 n]
  simp [Pi.single_eq_of_ne hn]

end PolarMomentumAndCurrentModes

/-! ### 4. Exact Fourier Series Reconstruction of the Probability Measure -/

section FourierMeasureReconstruction

/-- Interval Fourier coefficients of `probDensity ψ` on `[-π, π]` equal
`fourierMoment ψ (-n) / (2π)`. -/
theorem fourierCoeffOn_probDensity_eq (ψ : ℝ → ℂ) (hab : -Real.pi < Real.pi) (n : ℤ) :
    fourierCoeffOn hab (fun θ : ℝ ↦ (probDensity ψ θ : ℂ)) n =
      fourierMoment ψ (-n) / (2 * Real.pi) := by
  rw [fourierCoeffOn_eq_integral, fourierMoment_apply, Complex.real_smul, one_div, div_eq_inv_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlen : (((Real.pi - -Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by
    push_cast; field_simp [hpi]; ring
  rw [hlen]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]; congr 1; congr 1
  push_cast; field_simp [hpi]; ring

/-- On `AddCircle (2π)`, the `n`-th Fourier coefficient of the periodic lift of `probDensity ψ`
equals `fourierMoment ψ (-n) / (2π)`. -/
theorem fourierCoeff_lift_probDensity_eq {ψ : ℝ → ℂ}
    (hper : Function.Periodic (fun θ : ℝ ↦ (probDensity ψ θ : ℂ)) (2 * Real.pi)) (n : ℤ) :
    fourierCoeff (hper.lift : AddCircle (2 * Real.pi) → ℂ) n =
      fourierMoment ψ (-n) / (2 * Real.pi) := by
  rw [fourierCoeff_periodic_lift hper n, fourierMoment_apply, div_eq_inv_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  push_cast; ring_nf

/-- Absolute summability `∑_n ‖t_n‖ < ∞` of the Fourier moments of any circle eigenstate with
continuous potential `V`. -/
theorem summable_norm_fourierMoment {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) :
    Summable (fun n : ℤ ↦ ‖fourierMoment ψ n‖) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ (probDensity ψ θ : ℂ)) (2 * Real.pi) := fun θ ↦ by
    simp only [probDensity_apply, hψ.1 θ]
  have hc2 : ContDiff ℝ 2 (fun x : ℝ ↦ (hper.lift : AddCircle (2 * Real.pi) → ℂ) x) := by
    have hfn : (fun x : ℝ ↦ (hper.lift : AddCircle (2 * Real.pi) → ℂ) x) =
        Complex.ofRealCLM ∘ probDensity ψ := funext fun x ↦ hper.lift_coe x
    rw [hfn]; exact Complex.ofRealCLM.contDiff.comp (contDiff_two_probDensity hψ hV)
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := 2 * Real.pi) hc2
  have hsum_coeff : Summable
      (fun n : ℤ ↦ ‖fourierCoeff (hper.lift : AddCircle (2 * Real.pi) → ℂ) n‖) :=
    summable_norm_of_sq_mul_le hC
  have hneg := (Equiv.neg ℤ).summable_iff.mpr hsum_coeff
  refine (hneg.mul_left (2 * Real.pi)).congr fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [fourierCoeff_lift_probDensity_eq hper (-n), neg_neg, norm_div,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp [h2pi]

private lemma hasSum_norm_sq_fourierMoment {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ (2 * Real.pi)) (hψ_cont : Continuous ψ) :
    HasSum (fun n : ℤ ↦ ‖fourierMoment ψ n‖ ^ 2)
      (2 * Real.pi * ∫ θ in -Real.pi..Real.pi, probDensity ψ θ ^ 2) := by
  have hμ_per : Function.Periodic (fun θ : ℝ ↦ (probDensity ψ θ : ℂ)) (2 * Real.pi) := fun θ ↦ by
    simp only [probDensity_apply, hper θ]
  have hμ_cont : Continuous (fun θ : ℝ ↦ (probDensity ψ θ : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hψ_cont)
  have hp := hasSum_sq_fourierCoeff_periodic_lift hμ_per hμ_cont
  have hp_neg := ((Equiv.neg ℤ).hasSum_iff.mpr hp).mul_left ((2 * Real.pi) ^ 2)
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hrhs : (2 * Real.pi) ^ 2 *
      ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖(probDensity ψ θ : ℂ)‖ ^ 2) =
      2 * Real.pi * ∫ θ in -Real.pi..Real.pi, probDensity ψ θ ^ 2 := by
    have hint : (∫ θ in -Real.pi..Real.pi, ‖(probDensity ψ θ : ℂ)‖ ^ 2) =
        ∫ θ in -Real.pi..Real.pi, probDensity ψ θ ^ 2 := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hint]; field_simp [h2pi]
  rw [hrhs] at hp_neg
  refine hp_neg.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [fourierCoeff_lift_probDensity_eq hμ_per (-n), neg_neg, norm_div,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  field_simp [h2pi]

private lemma hasSum_sq_mul_norm_sq_fourierMoment_aux {V : ℝ → ℝ} {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) :
    HasSum (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖fourierMoment ψ n‖ ^ 2)
      (2 * Real.pi * ∫ θ in -Real.pi..Real.pi, deriv (probDensity ψ) θ ^ 2) := by
  let μ := probDensity ψ
  have hμ_per_r : Function.Periodic μ (2 * Real.pi) := fun θ ↦ by
    simp only [μ, probDensity_apply, hψ.1 θ]
  have hμ_per : Function.Periodic (fun θ : ℝ ↦ (μ θ : ℂ)) (2 * Real.pi) := fun θ ↦ by
    simp only [hμ_per_r θ]
  have hdμ_per_r : Function.Periodic (deriv μ) (2 * Real.pi) :=
    periodic_deriv hμ_per_r
  have hdμ_per : Function.Periodic (fun θ : ℝ ↦ ((deriv μ θ : ℝ) : ℂ)) (2 * Real.pi) := fun θ ↦ by
    simp only [hdμ_per_r θ]
  have hdμ_cont_r : Continuous (deriv μ) :=
    Differentiable.continuous fun θ ↦ (current_sq_eq_density_diff hψ θ).2.1.differentiableAt
  have hdμ_cont : Continuous (fun θ : ℝ ↦ ((deriv μ θ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hdμ_cont_r
  have hderiv_lift : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ (hμ_per.lift : AddCircle (2 * Real.pi) → ℂ) y)
        ((hdμ_per.lift : AddCircle (2 * Real.pi) → ℂ) x) x := fun x ↦ by
    have hfn : (fun y : ℝ ↦ (hμ_per.lift : AddCircle (2 * Real.pi) → ℂ) y) =
        fun y : ℝ ↦ (μ y : ℂ) := funext hμ_per.lift_coe
    rw [hfn, hdμ_per.lift_coe x]
    exact hasDerivAt_ofReal (current_sq_eq_density_diff hψ x).1
  have hcoeff_deriv : ∀ n : ℤ,
      fourierCoeff (hdμ_per.lift : AddCircle (2 * Real.pi) → ℂ) n =
        Complex.I * (n : ℂ) * (fourierMoment ψ (-n) / (2 * Real.pi)) := fun n ↦ by
    rw [TauCeti.fourierCoeff_of_hasDerivAt hderiv_lift
      (continuous_periodic_lift hdμ_per hdμ_cont) n, smul_eq_mul,
      fourierCoeff_lift_probDensity_eq hμ_per n]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have hp := hasSum_sq_fourierCoeff_periodic_lift hdμ_per hdμ_cont
  have hp_neg := ((Equiv.neg ℤ).hasSum_iff.mpr hp).mul_left ((2 * Real.pi) ^ 2)
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hrhs : (2 * Real.pi) ^ 2 *
      ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖((deriv μ θ : ℝ) : ℂ)‖ ^ 2) =
      2 * Real.pi * ∫ θ in -Real.pi..Real.pi, deriv μ θ ^ 2 := by
    have hint : (∫ θ in -Real.pi..Real.pi, ‖((deriv μ θ : ℝ) : ℂ)‖ ^ 2) =
        ∫ θ in -Real.pi..Real.pi, deriv μ θ ^ 2 := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hint]; field_simp [h2pi]
  rw [hrhs] at hp_neg
  refine hp_neg.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [hcoeff_deriv (-n), neg_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Int.cast_neg, norm_neg, Complex.norm_intCast, norm_div, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  simp only [mul_pow, sq_abs]
  field_simp [h2pi]

/-- Quadratic-weighted summability `∑_n n^2 ‖t_n‖^2 < ∞` for any circle eigenstate. -/
theorem summable_sq_mul_norm_sq_fourierMoment {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) :
    Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖fourierMoment ψ n‖ ^ 2) :=
  (hasSum_sq_mul_norm_sq_fourierMoment_aux hψ).summable

/-- General pointwise Fourier series reconstruction
`∑_n (t_n / (2π)) e^{-i n θ} = μ(θ)` valid for any circle eigenstate with continuous `V`. -/
theorem hasSum_fourierMoment_exp_neg_probDensity {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ (fourierMoment ψ n / (2 * Real.pi)) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      (probDensity ψ θ : ℂ) := by
  have hper : Function.Periodic (fun t : ℝ ↦ (probDensity ψ t : ℂ)) (2 * Real.pi) := fun t ↦ by
    simp only [probDensity_apply, hψ.1 t]
  have hcont : Continuous (fun t : ℝ ↦ (probDensity ψ t : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hψ.2.1.continuous)
  let Fc : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_periodic_lift hper hcont⟩
  have hsum_fc : Summable (fourierCoeff ⇑Fc) := by
    refine Summable.of_norm ?_
    have hmom := summable_norm_fourierMoment hV hψ
    refine (((Equiv.neg ℤ).summable_iff.mpr hmom).mul_right (2 * Real.pi)⁻¹).congr fun n ↦ ?_
    change ‖fourierMoment ψ (-n)‖ * (2 * Real.pi)⁻¹ =
      ‖fourierCoeff (hper.lift : AddCircle (2 * Real.pi) → ℂ) n‖
    rw [fourierCoeff_lift_probDensity_eq hper n, norm_div, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_eq_mul_inv]
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_fc (θ : AddCircle (2 * Real.pi))
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hpt
  have hgoal : Fc (θ : AddCircle (2 * Real.pi)) = (probDensity ψ θ : ℂ) := hper.lift_coe θ
  rw [hgoal] at hneg
  refine hneg.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, smul_eq_mul, Fc, ContinuousMap.coe_mk]
  rw [fourierCoeff_lift_probDensity_eq hper (-n), neg_neg, fourier_coe_two_pi (-n) θ]
  push_cast; ring_nf

/-- Under moment parity `fourierMoment ψ (-n) = fourierMoment ψ n`, the probability density
is reconstructed pointwise by `∑_n (t_n / (2π)) e^{i n θ} = μ(θ)`. -/
theorem hasSum_fourierMoment_probDensity {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ)
    (heven : ∀ n : ℤ, fourierMoment ψ (-n) = fourierMoment ψ n) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ (fourierMoment ψ n / (2 * Real.pi)) *
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
      (probDensity ψ θ : ℂ) := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_fourierMoment_exp_neg_probDensity hV hψ θ)
  refine h.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [heven n]
  push_cast; ring_nf

/-- Real cosine-series reconstruction of `probDensity ψ` under moment parity `t_{-n} = t_n`. -/
theorem probDensity_eq_cosine_tsum {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ)
    (heven : ∀ n : ℤ, fourierMoment ψ (-n) = fourierMoment ψ n) (θ : ℝ) :
    probDensity ψ θ =
      ((fourierMoment ψ 0).re +
        2 * ∑' n : ℕ, (fourierMoment ψ (n + 1)).re *
          Real.cos (((n + 1 : ℕ) : ℝ) * θ)) / (2 * Real.pi) := by
  let b : ℤ → ℂ := fun n ↦ fourierMoment ψ n / (2 * Real.pi)
  have hconj : ∀ n : ℤ, b (-n) = starRingEnd ℂ (b n) := fun n ↦ by
    simp only [b, fourierMoment_neg_eq_conj, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
  have heven_b : ∀ n : ℤ, b (-n) = b n := fun n ↦ by simp only [b, heven n]
  have hre_b : ∀ n : ℤ, (b n).re = (fourierMoment ψ n).re / (2 * Real.pi) := fun n ↦ by
    dsimp only [b]
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
  obtain ⟨_, hcos⟩ := even_real_tsum_cos_of_hasSum_exp
    (hasSum_fourierMoment_probDensity hV hψ heven θ) hconj heven_b
  rw [hcos, hre_b 0]
  have htsum : (∑' n : ℕ, (b (n + 1)).re * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) =
      (2 * Real.pi)⁻¹ * ∑' n : ℕ, (fourierMoment ψ (n + 1)).re *
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hre_b (n + 1)]; ring
  rw [htsum]
  simp only [div_eq_mul_inv]
  ring

end FourierMeasureReconstruction

/-! ### 5. Parseval Quadratic-Form Identities for the Probability Current -/

section ParsevalCurrentQuadraticForm

/-- Integrated current-density identity: for any circle eigenstate with continuous potential `V`,
`(2π J)^2 = 2π (2 E ∫ μ^2 - (3 / 4) ∫ (μ')^2 - 2 ∫ V μ^2)`. -/
theorem current_sq_eq_density_integral {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) :
    (2 * Real.pi * probCurrent a ψ 0) ^ 2 =
      2 * Real.pi *
        (2 * E * (∫ θ in -Real.pi..Real.pi, probDensity ψ θ ^ 2) -
          (3 / 4 : ℝ) * (∫ θ in -Real.pi..Real.pi, deriv (probDensity ψ) θ ^ 2) -
          2 * (∫ θ in -Real.pi..Real.pi, V θ * probDensity ψ θ ^ 2)) := by
  let μ := probDensity ψ
  have hμ_c2 : ContDiff ℝ 2 μ := contDiff_two_probDensity hψ hV
  have hμ_per : Function.Periodic μ (2 * Real.pi) := fun θ ↦ by
    simp only [μ, probDensity_apply, hψ.1 θ]
  have hμ_d1 : ∀ θ : ℝ, HasDerivAt μ (deriv μ θ) θ :=
    fun θ ↦ (current_sq_eq_density_diff hψ θ).1
  have hμ_d2 : ∀ θ : ℝ, HasDerivAt (deriv μ) (deriv (deriv μ) θ) θ :=
    fun θ ↦ (current_sq_eq_density_diff hψ θ).2.1
  have hμ_cont : Continuous μ := hμ_c2.continuous
  have hdμ_cont : Continuous (deriv μ) :=
    Differentiable.continuous fun θ ↦ (hμ_d2 θ).differentiableAt
  have hddμ_cont : Continuous (deriv (deriv μ)) := by
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply] using (hμ_c2.iterate_deriv' 0 2).continuous
  let F : ℝ → ℝ := fun θ ↦ deriv μ θ * μ θ
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F (deriv (deriv μ) θ * μ θ + deriv μ θ ^ 2) θ := fun θ ↦
    ((hμ_d2 θ).mul (hμ_d1 θ)).congr_deriv (by ring)
  have hF_per : Function.Periodic F (2 * Real.pi) :=
    (periodic_deriv hμ_per).mul hμ_per
  have hF_cont : Continuous (deriv F) := by
    rw [show deriv F = fun θ : ℝ ↦ deriv (deriv μ) θ * μ θ + deriv μ θ ^ 2 from
      funext fun θ ↦ (hF_deriv θ).deriv]
    exact (hddμ_cont.mul hμ_cont).add (hdμ_cont.pow 2)
  have hibp := intervalIntegral_periodic_deriv_eq_zero hF_per
    (fun θ ↦ (hF_deriv θ).differentiableAt) hF_cont
  rw [show deriv F = fun θ : ℝ ↦ deriv (deriv μ) θ * μ θ + deriv μ θ ^ 2 from
    funext fun θ ↦ (hF_deriv θ).deriv] at hibp
  have hint_dd : IntervalIntegrable (fun θ : ℝ ↦ deriv (deriv μ) θ * μ θ) volume
      (-Real.pi) Real.pi := (hddμ_cont.mul hμ_cont).intervalIntegrable (-Real.pi) Real.pi
  have hint_d2 : IntervalIntegrable (fun θ : ℝ ↦ deriv μ θ ^ 2) volume (-Real.pi) Real.pi :=
    (hdμ_cont.pow 2).intervalIntegrable (-Real.pi) Real.pi
  have hint_μ2 : IntervalIntegrable (fun θ : ℝ ↦ μ θ ^ 2) volume (-Real.pi) Real.pi :=
    (hμ_cont.pow 2).intervalIntegrable (-Real.pi) Real.pi
  have hint_Vμ2 : IntervalIntegrable (fun θ : ℝ ↦ V θ * μ θ ^ 2) volume (-Real.pi) Real.pi :=
    (hV.mul (hμ_cont.pow 2)).intervalIntegrable (-Real.pi) Real.pi
  rw [intervalIntegral.integral_add hint_dd hint_d2] at hibp
  have hJ_int : ∫ θ in -Real.pi..Real.pi, (probCurrent a ψ 0 ^ 2) =
      ∫ θ in -Real.pi..Real.pi,
        ((1 / 2 : ℝ) * (deriv (deriv μ) θ * μ θ) - (1 / 4 : ℝ) * deriv μ θ ^ 2 +
          2 * E * μ θ ^ 2 - 2 * (V θ * μ θ ^ 2)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hpt := (current_sq_eq_density_diff hψ θ).2.2
    dsimp only [μ] at hpt ⊢
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_sub
      (((hint_dd.const_mul _).sub (hint_d2.const_mul _)).add (hint_μ2.const_mul _))
      (hint_Vμ2.const_mul _),
    intervalIntegral.integral_add ((hint_dd.const_mul _).sub (hint_d2.const_mul _))
      (hint_μ2.const_mul _),
    intervalIntegral.integral_sub (hint_dd.const_mul _) (hint_d2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hJ_int
  have h2pi_mul := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) hJ_int
  dsimp only [μ] at hibp h2pi_mul
  linear_combination h2pi_mul + Real.pi * hibp

private lemma ofReal_two_mul_cos (x : ℝ) :
    ((2 * Real.cos x : ℝ) : ℂ) =
      Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) := by
  have h1 := Complex.exp_mul_I (x : ℂ)
  have h2 := Complex.exp_mul_I (-(x : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  have ha : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have hb : -Complex.I * (x : ℂ) = (-(x : ℂ)) * Complex.I := by ring
  rw [ha, hb, h1, h2]; push_cast; ring

private lemma hasSum_cos_mul_probDensity_sq {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ (2 * Real.pi)) (hψ_cont : Continuous ψ) (d : ℤ) :
    HasSum
      (fun n : ℤ ↦
        (starRingEnd ℂ (fourierMoment ψ n) *
          (fourierMoment ψ (n + d) + fourierMoment ψ (n - d))).re)
      (4 * Real.pi * ∫ θ in -Real.pi..Real.pi, Real.cos ((d : ℝ) * θ) * probDensity ψ θ ^ 2) := by
  let f : ℝ → ℂ := fun θ ↦ (probDensity ψ θ : ℂ)
  let g : ℝ → ℂ := fun θ ↦ ((2 * Real.cos ((d : ℝ) * θ) * probDensity ψ θ : ℝ) : ℂ)
  let fg : ℝ → ℂ := fun θ ↦ ((2 * Real.cos ((d : ℝ) * θ) * probDensity ψ θ ^ 2 : ℝ) : ℂ)
  have hcos_per : Function.Periodic (fun θ : ℝ ↦ Real.cos ((d : ℝ) * θ)) (2 * Real.pi) :=
    fun θ ↦ by
      have harg : (d : ℝ) * (θ + 2 * Real.pi) = (d : ℝ) * θ + (d : ℝ) * (2 * Real.pi) := by ring
      dsimp only; rw [harg, Real.cos_add_int_mul_two_pi]
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp only [f, probDensity_apply, hper θ]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, hcos_per θ, probDensity_apply, hper θ]
  have hfg_per : Function.Periodic fg (2 * Real.pi) := fun θ ↦ by
    simp only [fg, hcos_per θ, probDensity_apply, hper θ]
  have hμ_cont : Continuous (probDensity ψ) := Complex.continuous_normSq.comp hψ_cont
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp hμ_cont
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp
    ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).mul hμ_cont)
  let Fc : C(AddCircle (2 * Real.pi), ℂ) := ⟨hf_per.lift, continuous_periodic_lift hf_per hf_cont⟩
  let Gc : C(AddCircle (2 * Real.pi), ℂ) := ⟨hg_per.lift, continuous_periodic_lift hg_per hg_cont⟩
  have hmul_lift : (⇑Fc * ⇑Gc : AddCircle (2 * Real.pi) → ℂ) = hfg_per.lift := by
    ext x
    refine Quotient.inductionOn' x fun θ ↦ ?_
    change hf_per.lift (θ : AddCircle (2 * Real.pi)) *
      hg_per.lift (θ : AddCircle (2 * Real.pi)) = hfg_per.lift (θ : AddCircle (2 * Real.pi))
    rw [hf_per.lift_coe, hg_per.lift_coe, hfg_per.lift_coe]
    simp only [f, g, fg]; push_cast; ring
  have hg_coeff : ∀ m : ℤ,
      fourierCoeff (⇑Gc) (-m) =
        (fourierMoment ψ (m + d) + fourierMoment ψ (m - d)) / (2 * Real.pi) := fun m ↦ by
    change fourierCoeff (hg_per.lift : AddCircle (2 * Real.pi) → ℂ) (-m) = _
    rw [fourierCoeff_periodic_lift hg_per (-m), div_eq_inv_mul]
    congr 1
    have hsplit : (fun θ : ℝ ↦ Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) * g θ) =
        fun θ : ℝ ↦
          Complex.exp (Complex.I * ((m + d : ℤ) : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ) +
            Complex.exp (Complex.I * ((m - d : ℤ) : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ) := by
      ext θ
      simp only [g]
      rw [Complex.ofReal_mul, ofReal_two_mul_cos]
      have he1 : Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((m + d : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (((d : ℝ) * θ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((m - d : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) *
            ((Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))) * (probDensity ψ θ : ℂ))
          = (Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))) * (probDensity ψ θ : ℂ) +
            (Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (((d : ℝ) * θ : ℝ) : ℂ))) * (probDensity ψ θ : ℂ) := by
              ring
        _ = _ := by rw [he1, he2]
    have hi (k : ℤ) : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ))
        volume (-Real.pi) Real.pi :=
      ((continuous_exp_I_mul _).mul hf_cont).intervalIntegrable (-Real.pi) Real.pi
    rw [hsplit, intervalIntegral.integral_add (hi (m + d)) (hi (m - d)),
      ← fourierMoment_apply, ← fourierMoment_apply]
  have hconv := MeasureTheory.MemLp.hasSum_fourierCoeff_mul
    (Fc.memLp AddCircle.haarAddCircle ℂ) (Gc.memLp AddCircle.haarAddCircle ℂ) 0
  have hscaled := hconv.mul_left (((2 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ)
  have hre := Complex.reCLM.hasSum hscaled
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrhs : Complex.reCLM ((((2 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ) * fourierCoeff (⇑Fc * ⇑Gc) 0) =
      4 * Real.pi * ∫ θ in -Real.pi..Real.pi, Real.cos ((d : ℝ) * θ) * probDensity ψ θ ^ 2 := by
    simp only [Complex.reCLM_apply]
    rw [hmul_lift, fourierCoeff_periodic_lift hfg_per 0]
    have hfg_int : (∫ θ in -Real.pi..Real.pi,
        Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) * fg θ) =
        ((2 * ∫ θ in -Real.pi..Real.pi,
          Real.cos ((d : ℝ) * θ) * probDensity ψ θ ^ 2 : ℝ) : ℂ) := by
      have h0 : (fun θ : ℝ ↦ Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) * fg θ) =
          fun θ : ℝ ↦ ((2 * (Real.cos ((d : ℝ) * θ) * probDensity ψ θ ^ 2) : ℝ) : ℂ) := by
        ext θ; simp [fg]; ring
      rw [h0, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    rw [hfg_int]
    have hval : (((2 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ *
          ((2 * ∫ θ in -Real.pi..Real.pi,
            Real.cos ((d : ℝ) * θ) * probDensity ψ θ ^ 2 : ℝ) : ℂ)) =
        ((4 * Real.pi * ∫ θ in -Real.pi..Real.pi,
          Real.cos ((d : ℝ) * θ) * probDensity ψ θ ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hpi]; ring
    rw [hval, Complex.ofReal_re]
  rw [hrhs] at hre
  refine hre.congr_fun fun n ↦ ?_
  simp only [Complex.reCLM_apply]
  symm
  rw [zero_sub, hg_coeff n]
  change ((((2 * Real.pi : ℝ) ^ 2 : ℝ) : ℂ) *
    (fourierCoeff (hf_per.lift : AddCircle (2 * Real.pi) → ℂ) n *
      ((fourierMoment ψ (n + d) + fourierMoment ψ (n - d)) / (2 * Real.pi)))).re = _
  rw [fourierCoeff_lift_probDensity_eq hf_per n, fourierMoment_neg_eq_conj ψ n]
  congr 1
  push_cast; field_simp [hpi]

/-- General bilateral Parseval quadratic-form identity for `(2π J)^2` in a trigonometric cosine
potential `trigCosPotential c`, valid for every real holonomy `a`. -/
theorem trigCosPotential_current_sq_eq_bilateral_tsum {k : ℕ} (c : Fin k → ℝ) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate (trigCosPotential c) a E ψ) :
    Summable (fun n : ℤ ↦ (2 * E - (3 / 4 : ℝ) * (n : ℝ) ^ 2) * ‖fourierMoment ψ n‖ ^ 2) ∧
    (∀ s : Fin k, Summable fun n : ℤ ↦
      (starRingEnd ℂ (fourierMoment ψ n) *
        (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
          fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)))).re) ∧
    (2 * Real.pi * probCurrent a ψ 0) ^ 2 =
      (∑' n : ℤ, (2 * E - (3 / 4 : ℝ) * (n : ℝ) ^ 2) * ‖fourierMoment ψ n‖ ^ 2) -
        ∑ s : Fin k, 2 * c s * ∑' n : ℤ,
          (starRingEnd ℂ (fourierMoment ψ n) *
            (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
              fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)))).re := by
  have hV : Continuous (trigCosPotential c) := continuous_trigCosPotential c
  have hs1 := (hasSum_norm_sq_fourierMoment hψ.1 hψ.2.1.continuous).mul_left (2 * E)
  have hs2 := (hasSum_sq_mul_norm_sq_fourierMoment_aux hψ).mul_left (3 / 4 : ℝ)
  have hkin_hs : HasSum
      (fun n : ℤ ↦ (2 * E - (3 / 4 : ℝ) * (n : ℝ) ^ 2) * ‖fourierMoment ψ n‖ ^ 2)
      (2 * Real.pi * (2 * E * (∫ θ in -Real.pi..Real.pi, probDensity ψ θ ^ 2) -
        (3 / 4 : ℝ) * (∫ θ in -Real.pi..Real.pi, deriv (probDensity ψ) θ ^ 2))) := by
    have hsub := (hs1.sub hs2).congr_fun
      (g := fun n : ℤ ↦ (2 * E - (3 / 4 : ℝ) * (n : ℝ) ^ 2) * ‖fourierMoment ψ n‖ ^ 2)
      fun n ↦ by ring
    convert hsub using 1
    ring
  have hpot_hs : ∀ s : Fin k, HasSum
      (fun n : ℤ ↦ (starRingEnd ℂ (fourierMoment ψ n) *
        (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
          fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)))).re)
      (4 * Real.pi * ∫ θ in -Real.pi..Real.pi,
        Real.cos ((((s : ℕ) + 1 : ℤ) : ℝ) * θ) * probDensity ψ θ ^ 2) :=
    fun s ↦ hasSum_cos_mul_probDensity_sq hψ.1 hψ.2.1.continuous ((s : ℕ) + 1 : ℤ)
  refine ⟨hkin_hs.summable, fun s ↦ (hpot_hs s).summable, ?_⟩
  rw [current_sq_eq_density_integral hV hψ, mul_sub, ← hkin_hs.tsum_eq]
  have hV_int : 4 * Real.pi * (∫ θ in -Real.pi..Real.pi,
      trigCosPotential c θ * probDensity ψ θ ^ 2) =
      ∑ s : Fin k, 2 * c s * ∑' n : ℤ,
        (starRingEnd ℂ (fourierMoment ψ n) *
          (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
            fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)))).re := by
    have hμ_cont : Continuous (probDensity ψ) := Complex.continuous_normSq.comp hψ.2.1.continuous
    have hexp_fn : (fun θ : ℝ ↦ trigCosPotential c θ * probDensity ψ θ ^ 2) =
        fun θ : ℝ ↦ ∑ s : Fin k,
          (2 * c s) * (Real.cos ((((s : ℕ) + 1 : ℤ) : ℝ) * θ) * probDensity ψ θ ^ 2) := by
      ext θ; simp only [trigCosPotential_apply, Finset.sum_mul]; refine Finset.sum_congr rfl ?_
      intro s _; push_cast; ring
    have hint_s (s : Fin k) : IntervalIntegrable
        (fun θ : ℝ ↦ (2 * c s) * (Real.cos ((((s : ℕ) + 1 : ℤ) : ℝ) * θ) * probDensity ψ θ ^ 2))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).mul (hμ_cont.pow 2))).intervalIntegrable
        (-Real.pi) Real.pi
    rw [hexp_fn, intervalIntegral_finset_sum Finset.univ fun s _ ↦ hint_s s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    linear_combination 2 * c s * (hpot_hs s).tsum_eq.symm
  linear_combination -hV_int

/-- Real even-moment Parseval quadratic-form identity for `(2π J)^2` when
`∀ n : ℤ, fourierMoment ψ (-n) = fourierMoment ψ n`. -/
theorem trigCosPotential_current_sq_eq_even_tsum {k : ℕ} (c : Fin k → ℝ) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate (trigCosPotential c) a E ψ)
    (heven : ∀ n : ℤ, fourierMoment ψ (-n) = fourierMoment ψ n) :
    Summable (fun n : ℕ ↦
      (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) * (fourierMoment ψ (n + 1)).re ^ 2) ∧
    (∀ s : Fin k, Summable fun n : ℤ ↦
      (fourierMoment ψ n).re * (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ))).re) ∧
    (2 * Real.pi * probCurrent a ψ 0) ^ 2 =
      2 * E * (fourierMoment ψ 0).re ^ 2 +
        (∑' n : ℕ, (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
          (fourierMoment ψ (n + 1)).re ^ 2) -
        ∑ s : Fin k, 4 * c s * ∑' n : ℤ,
          (fourierMoment ψ n).re * (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ))).re := by
  obtain ⟨hkin_sum, _, hbilat⟩ := trigCosPotential_current_sq_eq_bilateral_tsum c hψ
  have ht_real : ∀ n : ℤ, fourierMoment ψ n = ((fourierMoment ψ n).re : ℂ) :=
    even_real_of_conj_of_even (fourierMoment_neg_eq_conj ψ) heven
  have hnorm_sq : ∀ n : ℤ, ‖fourierMoment ψ n‖ ^ 2 = (fourierMoment ψ n).re ^ 2 := fun n ↦ by
    nth_rw 1 [ht_real n]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let w : ℤ → ℝ := fun n ↦ (2 * E - (3 / 4 : ℝ) * (n : ℝ) ^ 2) * (fourierMoment ψ n).re ^ 2
  have hw_eq : (fun n : ℤ ↦ (2 * E - (3 / 4 : ℝ) * (n : ℝ) ^ 2) * ‖fourierMoment ψ n‖ ^ 2) = w :=
    funext fun n ↦ by simp only [w, hnorm_sq n]
  have hw_sum : Summable w := hw_eq ▸ hkin_sum
  have hw_nat : Summable (fun n : ℕ ↦ w n) := hw_sum.comp_injective Nat.cast_injective
  have hw_neg : Summable (fun n : ℕ ↦ w (-(n : ℤ))) :=
    hw_sum.comp_injective (neg_injective.comp Nat.cast_injective)
  have hw_even : ∀ n : ℕ, w (-(n : ℤ)) = w n := fun n ↦ by
    simp only [w, heven (n : ℤ), Int.cast_neg]; ring
  have hw_shift : Summable (fun n : ℕ ↦
      (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) * (fourierMoment ψ (n + 1)).re ^ 2) := by
    refine (((summable_nat_add_iff 1).mpr hw_nat).mul_left 2).congr fun n ↦ ?_
    simp only [w]; push_cast; ring
  have hkin_eq : (∑' n : ℤ, (2 * E - (3 / 4 : ℝ) * (n : ℝ) ^ 2) * ‖fourierMoment ψ n‖ ^ 2) =
      2 * E * (fourierMoment ψ 0).re ^ 2 +
        ∑' n : ℕ, (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
          (fourierMoment ψ (n + 1)).re ^ 2 := by
    rw [hw_eq, Summable.tsum_of_nat_of_neg hw_nat hw_neg, tsum_congr hw_even,
      hw_nat.tsum_eq_zero_add]
    have hw0 : w ((0 : ℕ) : ℤ) = 2 * E * (fourierMoment ψ 0).re ^ 2 := by simp [w]
    have hw0' : w 0 = 2 * E * (fourierMoment ψ 0).re ^ 2 := by simp [w]
    have htwo : 2 * (∑' n : ℕ, w ((n + 1 : ℕ) : ℤ)) =
        ∑' n : ℕ, (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
          (fourierMoment ψ (n + 1)).re ^ 2 := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_; simp only [w]; push_cast; ring
    linarith [hw0, hw0', htwo]
  have hpot_pair : ∀ d : ℤ,
      Summable (fun n : ℤ ↦ (fourierMoment ψ n).re * (fourierMoment ψ (n + d)).re) ∧
        (∑' n : ℤ, (starRingEnd ℂ (fourierMoment ψ n) *
          (fourierMoment ψ (n + d) + fourierMoment ψ (n - d))).re) =
          2 * ∑' n : ℤ, (fourierMoment ψ n).re * (fourierMoment ψ (n + d)).re := fun d ↦ by
    have hcs : Summable (fun n : ℤ ↦ (fourierMoment ψ n).re * (fourierMoment ψ (n + d)).re) := by
      have h1 : Summable (fun n : ℤ ↦ ‖fourierMoment ψ n‖ ^ 2) :=
        (hasSum_norm_sq_fourierMoment hψ.1 hψ.2.1.continuous).summable
      have h2 : Summable (fun n : ℤ ↦ ‖fourierMoment ψ (n + d)‖ ^ 2) :=
        (Equiv.addRight d).summable_iff.mpr h1
      refine Summable.of_norm_bounded ((h1.add h2).mul_left (1 / 2 : ℝ)) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have ha1 : |(fourierMoment ψ n).re| ≤ ‖fourierMoment ψ n‖ := Complex.abs_re_le_norm _
      have ha2 : |(fourierMoment ψ (n + d)).re| ≤ ‖fourierMoment ψ (n + d)‖ :=
        Complex.abs_re_le_norm _
      have hmul : |(fourierMoment ψ n).re| * |(fourierMoment ψ (n + d)).re| ≤
          ‖fourierMoment ψ n‖ * ‖fourierMoment ψ (n + d)‖ :=
        mul_le_mul ha1 ha2 (abs_nonneg _) (norm_nonneg _)
      nlinarith [sq_nonneg (‖fourierMoment ψ n‖ - ‖fourierMoment ψ (n + d)‖)]
    have hcs_minus : Summable
        (fun n : ℤ ↦ (fourierMoment ψ n).re * (fourierMoment ψ (n - d)).re) := by
      refine ((Equiv.subRight d).summable_iff.mpr hcs).congr fun n ↦ ?_
      simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel]
      ring
    refine ⟨hcs, ?_⟩
    have hterm : (fun n : ℤ ↦ (starRingEnd ℂ (fourierMoment ψ n) *
        (fourierMoment ψ (n + d) + fourierMoment ψ (n - d))).re) =
        fun n : ℤ ↦ (fourierMoment ψ n).re * (fourierMoment ψ (n + d)).re +
          (fourierMoment ψ n).re * (fourierMoment ψ (n - d)).re := by
      ext n
      conv_lhs => rw [ht_real n, ht_real (n + d), ht_real (n - d)]
      rw [Complex.conj_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hshift : (∑' n : ℤ, (fourierMoment ψ n).re * (fourierMoment ψ (n - d)).re) =
        ∑' n : ℤ, (fourierMoment ψ n).re * (fourierMoment ψ (n + d)).re := by
      rw [← (Equiv.addRight d).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      ring
    rw [hterm, hcs.tsum_add hcs_minus, hshift]; ring
  refine ⟨hw_shift, fun s ↦ (hpot_pair ((s : ℕ) + 1 : ℤ)).1, ?_⟩
  rw [hbilat, hkin_eq]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(hpot_pair ((s : ℕ) + 1 : ℤ)).2]; ring

end ParsevalCurrentQuadraticForm

/-! ### 6. Brillouin-Zone Holonomy, Inverse Density Moments, and Sine-Series Phase -/

section HolonomyInverseMeasureAndPhase

private lemma probDensity_polar_eq {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ))) (θ : ℝ) :
    probDensity ψ θ = R θ ^ 2 := by
  rw [probDensity_apply, hpolar θ, Complex.normSq_mul, Complex.normSq_ofReal]
  have hexp : Complex.normSq (Complex.exp (Complex.I * (W θ : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hexp]; ring

/-- Brillouin-zone holonomy folding: `a + w = (J / (2π)) ∫_{-π}^{π} μ(θ)⁻¹ dθ` for an integer
winding `w : ℤ`, giving equality in `AddCircle 1` and matching fractional parts `Int.fract`. -/
theorem holonomy_mod_one_eq_integral_inv_probDensity {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    {R W : ℝ → ℝ} (hψ : IsCircleEigenstate V a E ψ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR : Differentiable ℝ R) (hW : Differentiable ℝ W) (hR_ne : ∀ θ : ℝ, R θ ≠ 0) :
    (∃ w : ℤ, a + (w : ℝ) =
      (probCurrent a ψ 0 / (2 * Real.pi)) * ∫ θ in -Real.pi..Real.pi, (probDensity ψ θ)⁻¹) ∧
    (a : AddCircle (1 : ℝ)) =
      (((probCurrent a ψ 0 / (2 * Real.pi)) *
        ∫ θ in -Real.pi..Real.pi, (probDensity ψ θ)⁻¹ : ℝ) : AddCircle (1 : ℝ)) ∧
    Int.fract a =
      Int.fract ((probCurrent a ψ 0 / (2 * Real.pi)) *
        ∫ θ in -Real.pi..Real.pi, (probDensity ψ θ)⁻¹) := by
  have hR_eq : R (-Real.pi) = R Real.pi := by
    have hsq : R (-Real.pi) ^ 2 = R Real.pi ^ 2 := by
      rw [← probDensity_polar_eq hpolar (-Real.pi), ← probDensity_polar_eq hpolar Real.pi,
        probDensity_apply, probDensity_apply, periodic_pi_eq hψ.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact heq
    · exfalso
      have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      rcases lt_or_gt_of_ne (hR_ne Real.pi) with hlt | hgt
      · have h0 : (0 : ℝ) ∈ Icc (R Real.pi) (R (-Real.pi)) := ⟨hlt.le, by linarith⟩
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hle hR.continuous.continuousOn h0
        exact hR_ne c hc
      · have h0 : (0 : ℝ) ∈ Icc (R (-Real.pi)) (R Real.pi) := ⟨by linarith, hgt.le⟩
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hR.continuous.continuousOn h0
        exact hR_ne c hc
  obtain ⟨w, hw⟩ := exists_winding_phase_sub hψ.1 hpolar hR_eq (hR_ne Real.pi)
  have hphase := phase_add_holonomy_eq_integral hψ hpolar hR hW hR_ne Real.pi
  have hint_eq : (∫ θ in -Real.pi..Real.pi, probCurrent a ψ 0 / R θ ^ 2) =
      probCurrent a ψ 0 * ∫ θ in -Real.pi..Real.pi, (probDensity ψ θ)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [probDensity_polar_eq hpolar θ, div_eq_mul_inv]
  rw [hw, hint_eq] at hphase
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have haw : a + (w : ℝ) =
      (probCurrent a ψ 0 / (2 * Real.pi)) * ∫ θ in -Real.pi..Real.pi, (probDensity ψ θ)⁻¹ := by
    apply mul_left_cancel₀ h2pi
    calc (2 * Real.pi) * (a + (w : ℝ))
        = 2 * Real.pi * (w : ℝ) + a * (Real.pi + Real.pi) := by ring
      _ = probCurrent a ψ 0 * ∫ θ in -Real.pi..Real.pi, (probDensity ψ θ)⁻¹ := hphase
      _ = (2 * Real.pi) * ((probCurrent a ψ 0 / (2 * Real.pi)) *
            ∫ θ in -Real.pi..Real.pi, (probDensity ψ θ)⁻¹) := by field_simp [h2pi]
  refine ⟨⟨w, haw⟩, ?_, ?_⟩
  · rw [← haw, QuotientAddGroup.eq]
    refine ⟨w, ?_⟩
    simp [zsmul_eq_mul]
  · rw [← haw, Int.fract_add_intCast]

/-- `n`-th Fourier coefficient `b_n = (1 / (2π)) ∫_{-π}^{π} e^{-i n θ} μ(θ)⁻¹ dθ` of the
inverse probability density `1 / μ(θ)`. -/
noncomputable def invDensityMoment (ψ : ℝ → ℂ) (n : ℤ) : ℂ :=
  (1 / (2 * Real.pi)) *
    ∫ θ in -Real.pi..Real.pi,
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * ((probDensity ψ θ)⁻¹ : ℂ)

/-- Definitional unfolding of `CircleSchrodinger.invDensityMoment`. -/
theorem invDensityMoment_def (ψ : ℝ → ℂ) (n : ℤ) :
    invDensityMoment ψ n =
      (1 / (2 * Real.pi)) *
        ∫ θ in -Real.pi..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * ((probDensity ψ θ)⁻¹ : ℂ) := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.invDensityMoment`. -/
@[simp, grind =]
theorem invDensityMoment_apply (ψ : ℝ → ℂ) (n : ℤ) :
    invDensityMoment ψ n =
      (1 / (2 * Real.pi)) *
        ∫ θ in -Real.pi..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * ((probDensity ψ θ)⁻¹ : ℂ) := by rfl

private lemma fourierCoeff_lift_invProbDensity_eq {ψ : ℝ → ℂ}
    (hper : Function.Periodic (fun θ : ℝ ↦ ((probDensity ψ θ)⁻¹ : ℂ)) (2 * Real.pi)) (n : ℤ) :
    fourierCoeff (hper.lift : AddCircle (2 * Real.pi) → ℂ) n = invDensityMoment ψ n := by
  rw [fourierCoeff_periodic_lift hper n, invDensityMoment_apply, one_div]

private lemma invDensityMoment_neg_eq_conj (ψ : ℝ → ℂ) (n : ℤ) :
    invDensityMoment ψ (-n) = starRingEnd ℂ (invDensityMoment ψ n) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [invDensityMoment_apply, invDensityMoment_apply, map_mul,
    show starRingEnd ℂ (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) by simp [map_ofNat],
    intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle, ← integral_conj]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1; congr 1
  simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal]
  push_cast; ring

/-- Absolute summability `∑_n ‖b_n‖ < ∞` of the inverse-density Fourier moments for any
nodeless circle eigenstate with continuous potential `V`. -/
theorem summable_norm_invDensityMoment {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hne : ∀ θ : ℝ, ψ θ ≠ 0) :
    Summable (fun n : ℤ ↦ ‖invDensityMoment ψ n‖) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ ((probDensity ψ θ)⁻¹ : ℂ)) (2 * Real.pi) :=
    fun θ ↦ by simp only [probDensity_apply, hψ.1 θ]
  have hμ_ne : ∀ θ : ℝ, probDensity ψ θ ≠ 0 := fun θ ↦
    (Complex.normSq_pos.mpr (hne θ)).ne'
  have hc2 : ContDiff ℝ 2 (fun x : ℝ ↦ (hper.lift : AddCircle (2 * Real.pi) → ℂ) x) := by
    have hfn : (fun x : ℝ ↦ (hper.lift : AddCircle (2 * Real.pi) → ℂ) x) =
        Complex.ofRealCLM ∘ (fun x : ℝ ↦ (probDensity ψ x)⁻¹) := funext fun x ↦ by
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, hper.lift_coe, Complex.ofReal_inv]
    rw [hfn]
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_two_probDensity hψ hV).inv hμ_ne)
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := 2 * Real.pi) hc2
  refine (summable_norm_of_sq_mul_le hC).congr fun n ↦ ?_
  rw [fourierCoeff_lift_invProbDensity_eq hper n]

/-- Pointwise Fourier series reconstruction `∑_n b_n e^{i n θ} = μ(θ)⁻¹` of the inverse
probability measure for any nodeless circle eigenstate with continuous potential `V`. -/
theorem hasSum_invDensityMoment {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hne : ∀ θ : ℝ, ψ θ ≠ 0) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ invDensityMoment ψ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
      ((probDensity ψ θ)⁻¹ : ℂ) := by
  have hper : Function.Periodic (fun t : ℝ ↦ ((probDensity ψ t)⁻¹ : ℂ)) (2 * Real.pi) :=
    fun t ↦ by simp only [probDensity_apply, hψ.1 t]
  have hμ_ne : ∀ t : ℝ, probDensity ψ t ≠ 0 := fun t ↦ (Complex.normSq_pos.mpr (hne t)).ne'
  have hcont : Continuous (fun t : ℝ ↦ ((probDensity ψ t)⁻¹ : ℂ)) :=
    (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hψ.2.1.continuous)).inv₀
      fun t ↦ Complex.ofReal_ne_zero.mpr (hμ_ne t)
  let Gc : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_periodic_lift hper hcont⟩
  have hsum_gc : Summable (fourierCoeff ⇑Gc) := by
    refine Summable.of_norm ((summable_norm_invDensityMoment hV hψ hne).congr fun n ↦ ?_)
    exact congrArg norm (fourierCoeff_lift_invProbDensity_eq hper n).symm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_gc (θ : AddCircle (2 * Real.pi))
  have hgoal : Gc (θ : AddCircle (2 * Real.pi)) = ((probDensity ψ θ)⁻¹ : ℂ) := hper.lift_coe θ
  rw [hgoal] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  simp only [smul_eq_mul, Gc, ContinuousMap.coe_mk]
  rw [fourierCoeff_lift_invProbDensity_eq hper n, fourier_coe_two_pi n θ]

/-- Dual Toeplitz convolution system `∑_m (t_{m - n} / (2π)) b_m = δ_{n, 0}` expressing
`μ(θ) * μ(θ)⁻¹ = 1` in Fourier space via the bootstrap Toeplitz kernel `(n, m) ↦ t_{m - n}`. -/
theorem hasSum_toeplitz_invDensityMoment {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hne : ∀ θ : ℝ, ψ θ ≠ 0) (n : ℤ) :
    HasSum (fun m : ℤ ↦ (fourierMoment ψ (m - n) / (2 * Real.pi)) * invDensityMoment ψ m)
      (if n = 0 then 1 else 0) := by
  have hper_μ : Function.Periodic (fun t : ℝ ↦ (probDensity ψ t : ℂ)) (2 * Real.pi) :=
    fun t ↦ by simp only [probDensity_apply, hψ.1 t]
  have hper_inv : Function.Periodic (fun t : ℝ ↦ ((probDensity ψ t)⁻¹ : ℂ)) (2 * Real.pi) :=
    fun t ↦ by simp only [probDensity_apply, hψ.1 t]
  have hμ_ne : ∀ t : ℝ, probDensity ψ t ≠ 0 := fun t ↦ (Complex.normSq_pos.mpr (hne t)).ne'
  have hcont_μ : Continuous (fun t : ℝ ↦ (probDensity ψ t : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hψ.2.1.continuous)
  have hcont_inv : Continuous (fun t : ℝ ↦ ((probDensity ψ t)⁻¹ : ℂ)) :=
    (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hψ.2.1.continuous)).inv₀
      fun t ↦ Complex.ofReal_ne_zero.mpr (hμ_ne t)
  let Fc : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hper_μ.lift, continuous_periodic_lift hper_μ hcont_μ⟩
  let Gc : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hper_inv.lift, continuous_periodic_lift hper_inv hcont_inv⟩
  have hprod : (⇑Gc * ⇑Fc : AddCircle (2 * Real.pi) → ℂ) = fun _ ↦ 1 := by
    ext x
    refine Quotient.inductionOn' x fun t ↦ ?_
    change hper_inv.lift (t : AddCircle (2 * Real.pi)) *
      hper_μ.lift (t : AddCircle (2 * Real.pi)) = 1
    rw [hper_inv.lift_coe, hper_μ.lift_coe,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ_ne t))]
  have hconv := MeasureTheory.MemLp.hasSum_fourierCoeff_mul
    (Gc.memLp AddCircle.haarAddCircle ℂ) (Fc.memLp AddCircle.haarAddCircle ℂ) n
  rw [hprod, fourierCoeff_const, Pi.single_apply] at hconv
  refine hconv.congr_fun fun m ↦ ?_
  simp only [Fc, Gc, ContinuousMap.coe_mk]
  rw [fourierCoeff_lift_invProbDensity_eq hper_inv m,
    fourierCoeff_lift_probDensity_eq hper_μ (n - m), neg_sub, mul_comm]

/-- Even-moment Toeplitz convolution system `∑_m (t_{n - m} / (2π)) b_m = δ_{n, 0}` when
`∀ k : ℤ, fourierMoment ψ (-k) = fourierMoment ψ k`. -/
theorem hasSum_even_toeplitz_invDensityMoment {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hne : ∀ θ : ℝ, ψ θ ≠ 0)
    (heven : ∀ k : ℤ, fourierMoment ψ (-k) = fourierMoment ψ k) (n : ℤ) :
    HasSum (fun m : ℤ ↦ (fourierMoment ψ (n - m) / (2 * Real.pi)) * invDensityMoment ψ m)
      (if n = 0 then 1 else 0) := by
  refine (hasSum_toeplitz_invDensityMoment hψ hne n).congr_fun fun m ↦ ?_
  rw [← heven (n - m), neg_sub]

/-- Repaired sine-series phase formula (`Eq. \eqref{sinedormula}`): for a nodeless polar
eigenstate with even modulus `R(-θ) = R(θ)`,
`W(θ) - W(-π) = (J b_0 - a)(θ + π) + 2 J ∑_{n=1}^∞ (b_n / n) sin(n θ)`. -/
theorem phase_sub_eq_sine_tsum {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ} {ψ : ℝ → ℂ}
    {R W : ℝ → ℝ} (hψ : IsCircleEigenstate V a E ψ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR : Differentiable ℝ R) (hW : Differentiable ℝ W)
    (hR_ne : ∀ θ : ℝ, R θ ≠ 0) (hR_even : ∀ θ : ℝ, R (-θ) = R θ) (θ : ℝ) :
    Summable (fun n : ℕ ↦
      ((invDensityMoment ψ (n + 1)).re / ((n + 1 : ℕ) : ℝ)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * θ)) ∧
    W θ - W (-Real.pi) =
      (probCurrent a ψ 0 * (invDensityMoment ψ 0).re - a) * (θ + Real.pi) +
        2 * probCurrent a ψ 0 * ∑' n : ℕ,
          ((invDensityMoment ψ (n + 1)).re / ((n + 1 : ℕ) : ℝ)) *
            Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  have hne : ∀ t : ℝ, ψ t ≠ 0 := fun t ↦ by
    rw [hpolar t]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hR_ne t)) (Complex.exp_ne_zero _)
  have hμ_even : ∀ t : ℝ, probDensity ψ (-t) = probDensity ψ t := fun t ↦ by
    rw [probDensity_polar_eq hpolar (-t), probDensity_polar_eq hpolar t, hR_even t]
  have hb_even : ∀ n : ℤ, invDensityMoment ψ (-n) = invDensityMoment ψ n := fun n ↦ by
    simp only [invDensityMoment_apply]
    congr 1
    have hneg : (∫ t in -Real.pi..Real.pi,
        Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * ((-t : ℝ) : ℂ)) *
          ((probDensity ψ (-t))⁻¹ : ℂ)) =
        ∫ t in -Real.pi..Real.pi,
          Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ)) *
            ((probDensity ψ t)⁻¹ : ℂ) := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (fun t : ℝ ↦ Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ)) *
          ((probDensity ψ t)⁻¹ : ℂ))
    rw [← hneg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hμ_even t]; congr 2; push_cast; ring
  let u : ℕ → ℝ := fun n ↦ ‖invDensityMoment ψ (n + 1)‖
  have hu : Summable u := by
    have hnat := (summable_norm_invDensityMoment hV hψ hne).comp_injective Nat.cast_injective
    exact ((summable_nat_add_iff 1).mpr hnat).congr fun _ ↦ rfl
  let g : ℕ → ℝ → ℝ := fun n y ↦
    ((invDensityMoment ψ (n + 1)).re / ((n + 1 : ℕ) : ℝ)) * Real.sin (((n + 1 : ℕ) : ℝ) * y)
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    (invDensityMoment ψ (n + 1)).re * Real.cos (((n + 1 : ℕ) : ℝ) * y)
  have hg_sum : ∀ y : ℝ, Summable (fun n : ℕ ↦ g n y) := fun y ↦ by
    refine Summable.of_norm_bounded hu fun n ↦ ?_
    simp only [g, u, Real.norm_eq_abs, abs_mul, abs_div]
    have h1 : |(invDensityMoment ψ (n + 1)).re| ≤ ‖invDensityMoment ψ (n + 1)‖ :=
      Complex.abs_re_le_norm _
    have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have h3 : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
    have hdiv : |(invDensityMoment ψ (n + 1)).re| / |((n + 1 : ℕ) : ℝ)| ≤
        ‖invDensityMoment ψ (n + 1)‖ := by
      rw [h3, div_le_iff₀ (by positivity)]
      calc |(invDensityMoment ψ (n + 1)).re| ≤ ‖invDensityMoment ψ (n + 1)‖ := h1
        _ = ‖invDensityMoment ψ (n + 1)‖ * 1 := (mul_one _).symm
        _ ≤ ‖invDensityMoment ψ (n + 1)‖ * ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    calc (|(invDensityMoment ψ (n + 1)).re| / |((n + 1 : ℕ) : ℝ)|) *
          |Real.sin (((n + 1 : ℕ) : ℝ) * y)|
        ≤ ‖invDensityMoment ψ (n + 1)‖ * 1 :=
          mul_le_mul hdiv (Real.abs_sin_le_one _) (abs_nonneg _) (norm_nonneg _)
      _ = ‖invDensityMoment ψ (n + 1)‖ := mul_one _
  have hg_deriv : ∀ (n : ℕ) (y : ℝ), HasDerivAt (g n) (g' n y) y := fun n y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ ((n + 1 : ℕ) : ℝ) * z) ((n + 1 : ℕ) : ℝ) y :=
      ((hasDerivAt_id y).const_mul ((n + 1 : ℕ) : ℝ)).congr_deriv (mul_one _)
    refine (hlin.sin.const_mul
      ((invDensityMoment ψ (n + 1)).re / ((n + 1 : ℕ) : ℝ))).congr_deriv ?_
    simp only [g']
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  have hg'_le : ∀ (n : ℕ) (y : ℝ), ‖g' n y‖ ≤ u n := fun n y ↦ by
    simp only [g', u, Real.norm_eq_abs, abs_mul]
    calc |(invDensityMoment ψ (n + 1)).re| * |Real.cos (((n + 1 : ℕ) : ℝ) * y)|
        ≤ ‖invDensityMoment ψ (n + 1)‖ * 1 :=
          mul_le_mul (Complex.abs_re_le_norm _) (Real.abs_cos_le_one _)
            (abs_nonneg _) (norm_nonneg _)
      _ = ‖invDensityMoment ψ (n + 1)‖ := mul_one _
  have hg0 : Summable (fun n : ℕ ↦ g n 0) := by
    have h0 : (fun n : ℕ ↦ g n 0) = fun _ ↦ 0 := by ext n; simp [g]
    rw [h0]; exact summable_zero
  have htsum_deriv : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, g n z) (∑' n : ℕ, g' n y) y :=
    fun y ↦ hasDerivAt_tsum hu hg_deriv hg'_le hg0 y
  let Φ : ℝ → ℝ := fun y ↦
    (W y - W (-Real.pi)) -
      ((probCurrent a ψ 0 * (invDensityMoment ψ 0).re - a) * (y + Real.pi) +
        2 * probCurrent a ψ 0 * ∑' n : ℕ, g n y)
  have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ 0 y := fun y ↦ by
    have hinv_hs : HasSum
        (fun n : ℤ ↦ invDensityMoment ψ n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)))
        (((probDensity ψ y)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]
      exact hasSum_invDensityMoment hV hψ hne y
    have hcos := (even_real_tsum_cos_of_hasSum_exp hinv_hs
      (invDensityMoment_neg_eq_conj ψ) hb_even).2
    have hcur : R y ^ 2 * (deriv W y + a) = probCurrent a ψ 0 := by
      rw [← probCurrent_polar a hpolar hR hW y, probCurrent_eq_const hψ y]
    have hdW : deriv W y = probCurrent a ψ 0 * (probDensity ψ y)⁻¹ - a := by
      have hdiv : deriv W y + a = probCurrent a ψ 0 / R y ^ 2 :=
        eq_div_of_mul_eq (pow_ne_zero 2 (hR_ne y)) (by linarith)
      rw [probDensity_polar_eq hpolar y, ← div_eq_mul_inv]; linarith
    have hlin : HasDerivAt
        (fun z : ℝ ↦ (probCurrent a ψ 0 * (invDensityMoment ψ 0).re - a) * (z + Real.pi))
        (probCurrent a ψ 0 * (invDensityMoment ψ 0).re - a) y :=
      (((hasDerivAt_id y).add_const Real.pi).const_mul _).congr_deriv (mul_one _)
    refine (((hW y).hasDerivAt.sub_const (W (-Real.pi))).sub
      (hlin.add ((htsum_deriv y).const_mul (2 * probCurrent a ψ 0)))).congr_deriv ?_
    dsimp only [g'] at *
    rw [hdW, hcos]; ring
  have hΦ_pi : Φ (-Real.pi) = 0 := by
    have hsin_pi : ∀ n : ℕ, g n (-Real.pi) = 0 := fun n ↦ by
      simp only [g, mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, mul_zero]
    simp [Φ, hsin_pi]
  have hΦ_zero : Φ θ = 0 := by
    rw [is_const_of_deriv_eq_zero (fun y ↦ (hΦ_deriv y).differentiableAt)
      (fun y ↦ (hΦ_deriv y).deriv) θ (-Real.pi), hΦ_pi]
  refine ⟨hg_sum θ, ?_⟩
  dsimp only [Φ, g] at hΦ_zero
  linarith

end HolonomyInverseMeasureAndPhase

end CircleSchrodinger

end Papers.arxiv_2610_36031
