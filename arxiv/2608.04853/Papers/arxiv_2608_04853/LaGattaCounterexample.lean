module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to Supremum-Norm Contraction for Gaussian Conditioning (LaGatta 2013)

This module formalizes the counterexample in Section 4.1 (`examples.tex`) of Daniel Winkle,
*"Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact Abelian Groups and
Gaussian Conditioning"* (`arXiv:2608.04853v1`), refuting the supremum-norm contraction bound
`‖M‖_{C(I) → C([0,2])} ≤ 1` claimed in Theorem 2.4 and Corollary 2.5 of LaGatta (2013).

## Main declarations

* `gaussianKernel`, `gaussianSpectralDensity`, `posSemidef_gaussianKernel`: the Gaussian
  covariance kernel `k(t, s) = exp(-(t - s)^2)`, its spectral density `√π exp(-π^2 ξ^2)`,
  Fourier integral representations, and positive semidefiniteness via `L²` feature realization.
* `lagattaCounterexampleFun`, `lagattaFull`, `lagattaSub`: the test function `x ↦ x^2 exp(-x^2)`
  and its restrictions to `[0, 2]` and `[0, 1/2]`.
* `exists_gaussianRKHSReal_eq_lagattaCounterexampleFun`, `lagattaFullRKHS`: membership of
  `x ↦ x^2 exp(-x^2)` in the Gaussian reproducing kernel Hilbert space via its spectral transform
  `ξ ↦ (1 - 2 π^2 ξ^2) / 2`.
* `gaussianRKHSInterval_eq_zero_of_eq_zero_on_sub`, `minimalNormExtensionOp_lagattaSubRKHS`:
  analytic continuation uniqueness on `[0, 2]` from `[0, 1/2]` and coincidence of the
  minimal-norm extension operator `M_W` with analytic continuation (`M_W (f|_{[0,1/2]}) = f`).
* `norm_lagattaFull_eq`, `norm_lagattaSub_eq`, `four_mul_exp_neg_three_quarters_gt_one`,
  `lagatta_contraction_counterexample`: exact supremum norms `‖f‖_{C([0,2])} = exp(-1)` and
  `‖f|_{[0,1/2]}‖_{C([0,1/2])} = exp(-1/4) / 4`, yielding `‖M‖ ≥ 4 exp(-3/4) > 1` for every
  bounded linear extension operator `M : C([0, 1/2]) →L[ℝ] C([0, 2])` mapping `f|_{[0,1/2]}` to `f`.

## Axioms

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate InnerProductSpace NNReal ENNReal Topology MeasureTheory
open MeasureTheory Filter Set TauCeti

namespace Papers.arxiv_2608_04853

/-! ### 1. Gaussian kernel, spectral representation, and positive semidefiniteness -/

/-- The Gaussian covariance kernel `k(t, s) = exp(-(t - s)^2)` on `ℝ`. -/
noncomputable def gaussianKernel (t s : ℝ) : ℝ := Real.exp (-(t - s) ^ 2)

/-- Unfolding equation for `gaussianKernel`. -/
lemma gaussianKernel_def (t s : ℝ) : gaussianKernel t s = Real.exp (-(t - s) ^ 2) := by rfl

/-- The spectral density `k̂(ξ) = √π exp(-π^2 ξ^2)` of the Gaussian kernel on `ℝ`. -/
noncomputable def gaussianSpectralDensity (ξ : ℝ) : ℝ :=
  Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ξ ^ 2)

/-- Unfolding equation for `gaussianSpectralDensity`. -/
lemma gaussianSpectralDensity_def (ξ : ℝ) :
    gaussianSpectralDensity ξ = Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ξ ^ 2) := by rfl

lemma gaussianSpectralDensity_pos (ξ : ℝ) : 0 < gaussianSpectralDensity ξ := by
  unfold gaussianSpectralDensity
  positivity

lemma gaussianSpectralDensity_nonneg (ξ : ℝ) : 0 ≤ gaussianSpectralDensity ξ :=
  (gaussianSpectralDensity_pos ξ).le

lemma gaussianSpectralDensity_neg (ξ : ℝ) :
    gaussianSpectralDensity (-ξ) = gaussianSpectralDensity ξ := by
  simp [gaussianSpectralDensity]

@[fun_prop]
lemma continuous_gaussianSpectralDensity : Continuous gaussianSpectralDensity := by
  unfold gaussianSpectralDensity
  fun_prop

lemma integrable_gaussianSpectralDensity : Integrable gaussianSpectralDensity := by
  unfold gaussianSpectralDensity
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2)).const_mul _

/-- Nonnegative real version of `gaussianSpectralDensity` for defining the spectral measure. -/
noncomputable def gaussianSpectralDensityNN (ξ : ℝ) : ℝ≥0 :=
  ⟨gaussianSpectralDensity ξ, gaussianSpectralDensity_nonneg ξ⟩

@[fun_prop]
lemma measurable_gaussianSpectralDensityNN : Measurable gaussianSpectralDensityNN :=
  (continuous_gaussianSpectralDensity.subtype_mk _).measurable

/-- The finite spectral measure `k̂(ξ) dξ` on `ℝ`. -/
noncomputable def gaussianSpectralMeasure : Measure ℝ :=
  volume.withDensity fun ξ ↦ (gaussianSpectralDensityNN ξ : ℝ≥0∞)

lemma integral_gaussianSpectralDensity : ∫ ξ : ℝ, gaussianSpectralDensity ξ = 1 := by
  unfold gaussianSpectralDensity
  rw [integral_const_mul, integral_gaussian (Real.pi ^ 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / Real.pi ^ 2 = (Real.pi⁻¹) := by field_simp
  rw [hdiv, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpi)]

instance instIsFiniteMeasureGaussianSpectralMeasure :
    IsFiniteMeasure gaussianSpectralMeasure where
  measure_univ_lt_top := by
    rw [gaussianSpectralMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have heq : (fun ξ : ℝ ↦ (gaussianSpectralDensityNN ξ : ℝ≥0∞)) =
        fun ξ : ℝ ↦ ‖gaussianSpectralDensity ξ‖ₑ := by
      ext ξ
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (gaussianSpectralDensity_nonneg ξ),
        ENNReal.ofReal_eq_coe_nnreal (gaussianSpectralDensity_nonneg ξ)]
      rfl
    rw [heq]
    exact integrable_gaussianSpectralDensity.hasFiniteIntegral

private lemma sqrt_pi_mul_cpow_pi_div_pi_sq :
    (Real.sqrt Real.pi : ℂ) * ((Real.pi : ℂ) / (Real.pi : ℂ) ^ 2) ^ (1 / 2 : ℂ) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have hdiv : (Real.pi : ℂ) / (Real.pi : ℂ) ^ 2 = ((Real.pi⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    field_simp
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv, hhalf, ← Complex.ofReal_cpow (inv_nonneg.mpr hpi.le), ← Real.sqrt_eq_rpow,
    Real.sqrt_inv, Complex.ofReal_inv,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpi))]

/-- Complex Fourier integral representation of `gaussianKernel`:
`exp(-(t - s)^2) = ∫ ξ : ℝ, k̂(ξ) exp(2π i ξ (t - s)) dξ`. -/
theorem integral_gaussianSpectralDensity_mul_cexp (u : ℝ) :
    ∫ ξ : ℝ, (gaussianSpectralDensity ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) =
      (Real.exp (-u ^ 2) : ℂ) := by
  have hb : 0 < ((Real.pi : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have hfour := fourierIntegral_gaussian hb (2 * Real.pi * (u : ℂ))
  have harg (ξ : ℝ) :
      Complex.exp (Complex.I * (2 * Real.pi * (u : ℂ)) * (ξ : ℂ)) *
        Complex.exp (-((Real.pi : ℂ) ^ 2) * (ξ : ℂ) ^ 2) =
      (Real.exp (-Real.pi ^ 2 * ξ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ)) := by
    rw [mul_comm (Complex.exp (Complex.I * _ * _))]
    congr 1
    · push_cast; rfl
    · congr 1; ring
  simp_rw [harg] at hfour
  unfold gaussianSpectralDensity
  have hmul : (fun ξ : ℝ ↦ ((Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) =
      fun ξ : ℝ ↦ (Real.sqrt Real.pi : ℂ) * ((Real.exp (-Real.pi ^ 2 * ξ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) := by
    ext ξ; push_cast; ring
  rw [hmul, integral_const_mul, hfour, ← mul_assoc, sqrt_pi_mul_cpow_pi_div_pi_sq, one_mul]
  have hexp : -(2 * (Real.pi : ℂ) * (u : ℂ)) ^ 2 / (4 * (Real.pi : ℂ) ^ 2) =
      ((-u ^ 2 : ℝ) : ℂ) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
    ring
  rw [hexp, Complex.ofReal_exp]

/-- Real cosine Fourier integral representation of `gaussianKernel`:
`k(t, s) = ∫ ξ : ℝ, k̂(ξ) cos(2π ξ (t - s)) dξ`. -/
theorem gaussianKernel_eq_integral_cos (t s : ℝ) :
    gaussianKernel t s =
      ∫ ξ : ℝ, gaussianSpectralDensity ξ * Real.cos (2 * Real.pi * ξ * (t - s)) := by
  have h := congrArg Complex.re (integral_gaussianSpectralDensity_mul_cexp (t - s))
  rw [Complex.ofReal_re] at h
  have hint : Integrable fun ξ : ℝ ↦ (gaussianSpectralDensity ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((t - s : ℝ) : ℂ) * (ξ : ℂ)) := by
    refine Integrable.mono' (integrable_gaussianSpectralDensity) (by fun_prop) ?_
    filter_upwards with ξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianSpectralDensity_nonneg ξ)]
    have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * ((t - s : ℝ) : ℂ) * (ξ : ℂ))‖ = 1 := by
      have hexp : 2 * Real.pi * Complex.I * ((t - s : ℝ) : ℂ) * (ξ : ℂ) =
          ((2 * Real.pi * (t - s) * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, mul_one]
  have hre_int := integral_re hint
  dsimp only [RCLike.re_to_complex] at hre_int
  rw [← hre_int] at h
  refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_))
  have hexp : 2 * Real.pi * Complex.I * ((t - s : ℝ) : ℂ) * (ξ : ℂ) =
      ((2 * Real.pi * ξ * (t - s) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  dsimp only
  rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma memLp_gaussianSpectralFeature (t : ℝ) :
    MemLp (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)))
      2 gaussianSpectralMeasure :=
  MemLp.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ξ : ℝ ↦ by
    have hexp : 2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ) =
        ((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I])

/-- Complex exponential feature map `t ↦ (ξ ↦ exp(2π i t ξ))` in `L²(ℝ, k̂(ξ) dξ)`. -/
noncomputable def gaussianSpectralFeature (t : ℝ) : Lp ℂ 2 gaussianSpectralMeasure :=
  (memLp_gaussianSpectralFeature t).toLp _

lemma gaussianSpectralFeature_ae_eq (t : ℝ) :
    (gaussianSpectralFeature t : ℝ → ℂ) =ᵐ[gaussianSpectralMeasure]
      fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) := by
  unfold gaussianSpectralFeature
  exact (memLp_gaussianSpectralFeature t).coeFn_toLp

lemma inner_gaussianSpectralFeature (t s : ℝ) :
    ⟪gaussianSpectralFeature t, gaussianSpectralFeature s⟫_ℂ = (gaussianKernel t s : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun ξ : ℝ ↦ ⟪(gaussianSpectralFeature t) ξ, (gaussianSpectralFeature s) ξ⟫_ℂ) =ᵐ[
      gaussianSpectralMeasure]
      fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ) * (ξ : ℂ)) := by
    filter_upwards [gaussianSpectralFeature_ae_eq t, gaussianSpectralFeature_ae_eq s] with ξ ht hs
    rw [ht, hs, RCLike.inner_apply', ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
    ring
  rw [integral_congr_ae hae, gaussianSpectralMeasure,
    integral_withDensity_eq_integral_smul measurable_gaussianSpectralDensityNN]
  have hsmul : (fun ξ : ℝ ↦ (gaussianSpectralDensityNN ξ) •
      Complex.exp (2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ) * (ξ : ℂ))) =
      fun ξ : ℝ ↦ (gaussianSpectralDensity ξ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ) * (ξ : ℂ)) := by
    ext ξ
    rw [NNReal.smul_def, Complex.real_smul]
    rfl
  rw [hsmul, integral_gaussianSpectralDensity_mul_cexp (s - t), gaussianKernel_def]
  congr 2
  ring

open scoped ComplexOrder in
/-- The Gaussian kernel `k(t, s) = exp(-(t - s)^2)` is positive semidefinite on `ℝ`. -/
theorem posSemidef_gaussianKernel : Matrix.PosSemidef gaussianKernel := by
  have hC : Matrix.PosSemidef (fun t s : ℝ ↦ (gaussianKernel t s : ℂ)) :=
    TauCeti.posSemidef_of_inner_eq inner_gaussianSpectralFeature
  refine ⟨?_, fun x ↦ ?_⟩
  · ext t s
    have hherm := hC.isHermitian.apply t s
    simp only [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_inj] at hherm
    exact hherm
  · let xC : ℝ →₀ ℂ := x.mapRange Complex.ofReal Complex.ofReal_zero
    have hnonneg := (Complex.nonneg_iff.mp (hC.2 xC)).1
    have hsum : (x.sum fun i a ↦ x.sum fun j b ↦ star a * gaussianKernel i j * b) =
        Complex.re (xC.sum fun i a ↦ xC.sum fun j b ↦
          star a * (gaussianKernel i j : ℂ) * b) := by
      have hsupp : xC.support ⊆ x.support := Finsupp.support_mapRange
      simp only [Finsupp.sum]
      rw [Finset.sum_subset hsupp (fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi])]
      have hinner : ∀ i ∈ x.support,
          (∑ j ∈ xC.support, star (xC i) * (gaussianKernel i j : ℂ) * xC j) =
            ∑ j ∈ x.support, ((star (x i) * gaussianKernel i j * x j : ℝ) : ℂ) := by
        intro i _
        rw [Finset.sum_subset hsupp (fun j _ hj ↦ by
          simp [Finsupp.notMem_support_iff.mp hj])]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [xC, RCLike.star_def]
      rw [Finset.sum_congr rfl hinner]
      simp_rw [← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hsum]
    exact hnonneg

/-! ### 2. Counterexample function, spectral transform, and Gaussian RKHS membership -/

/-- The counterexample function `f(x) = x^2 exp(-x^2)` on `ℝ`. -/
noncomputable def lagattaCounterexampleFun (x : ℝ) : ℝ := x ^ 2 * Real.exp (-x ^ 2)

/-- Unfolding equation for `lagattaCounterexampleFun`. -/
lemma lagattaCounterexampleFun_def (x : ℝ) :
    lagattaCounterexampleFun x = x ^ 2 * Real.exp (-x ^ 2) := by rfl

/-- Restriction of `lagattaCounterexampleFun` to `C([0, 2])`. -/
noncomputable def lagattaFull : C(Set.Icc (0 : ℝ) 2, ℝ) :=
  ⟨fun x ↦ lagattaCounterexampleFun x.1, by unfold lagattaCounterexampleFun; fun_prop⟩

/-- Restriction of `lagattaCounterexampleFun` to `C([0, 1/2])`. -/
noncomputable def lagattaSub : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
  ⟨fun x ↦ lagattaCounterexampleFun x.1, by unfold lagattaCounterexampleFun; fun_prop⟩

/-- Spectral density ratio `φ(ξ) = (1 - 2 π^2 ξ^2) / 2` representing `lagattaCounterexampleFun`
in `L²(ℝ, k̂(ξ) dξ)`. -/
noncomputable def lagattaCounterexampleSpectral (ξ : ℝ) : ℝ :=
  (1 - 2 * Real.pi ^ 2 * ξ ^ 2) / 2

@[fun_prop]
lemma continuous_lagattaCounterexampleSpectral : Continuous lagattaCounterexampleSpectral := by
  unfold lagattaCounterexampleSpectral
  fun_prop

private lemma integrable_pow_mul_exp_neg_pi_sq (n : ℕ) :
    Integrable fun ξ : ℝ ↦ ξ ^ n * Real.exp (-Real.pi ^ 2 * ξ ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := Real.pi ^ 2) (by positivity)
    (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Real.rpow_natCast] using h

private lemma integrable_pow_mul_cexp_quad (n : ℕ) (x : ℝ) :
    Integrable fun ξ : ℝ ↦ (ξ : ℂ) ^ n *
      Complex.exp (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  refine Integrable.mono' (integrable_pow_mul_exp_neg_pi_sq n).norm (by fun_prop) ?_
  filter_upwards with ξ
  have hre : (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)).re =
      -Real.pi ^ 2 * ξ ^ 2 := by
    simp [sq, Complex.mul_re, Complex.add_re]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    norm_mul, norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_nonneg _), hre]

private lemma integral_eq_zero_of_hasDerivAt_cexp_quad {F F' : ℝ → ℂ}
    (hderiv : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ)
    (hint : Integrable F')
    (htop : Tendsto F atTop (𝓝 0))
    (hbot : Tendsto F atBot (𝓝 0)) :
    ∫ ξ : ℝ, F' ξ = 0 := by
  have hint_t := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have heq : (fun T : ℝ ↦ ∫ ξ in -T..T, F' ξ) = fun T : ℝ ↦ F T - F (-T) := funext fun T ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hderiv ξ) hint.intervalIntegrable
  have hsub_t : Tendsto (fun T : ℝ ↦ F T - F (-T)) atTop (𝓝 (0 - 0)) :=
    htop.sub (hbot.comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at hsub_t
  exact tendsto_nhds_unique (hint_t.congr (congrFun heq)) hsub_t

private lemma tendsto_cexp_quad_zero (x : ℝ) :
    Tendsto (fun ξ : ℝ ↦
      Complex.exp (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm (ξ : ℝ) : ‖Complex.exp (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ = Real.exp (-Real.pi ^ 2 * ξ ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [sq, Complex.mul_re, Complex.add_re]
  simp_rw [hnorm]
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)))

private lemma tendsto_mul_cexp_quad_zero (x : ℝ) :
    Tendsto (fun ξ : ℝ ↦ (ξ : ℂ) *
      Complex.exp (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm (ξ : ℝ) : ‖(ξ : ℂ) * Complex.exp (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ = |ξ| * Real.exp (-Real.pi ^ 2 * ξ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp [sq, Complex.mul_re, Complex.add_re]
  simp_rw [hnorm]
  have hlim : Tendsto (fun ξ : ℝ ↦ ξ * Real.exp (-Real.pi ^ 2 * ξ ^ 2)) atTop (𝓝 0) := by
    have h0 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
      (b := Real.pi ^ 2) (by positivity) 1).tendsto_div_nhds_zero
    have h1 : Tendsto (fun ξ : ℝ ↦ (ξ ^ (1 : ℝ) * Real.exp (-Real.pi ^ 2 * ξ ^ 2)) /
        Real.exp (-(1 / 2) * ξ) * Real.exp (-(1 / 2) * ξ)) atTop (𝓝 (0 * 0)) :=
      h0.mul (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [Real.rpow_one, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  rw [abs_of_pos hξ]

/-- Fourier identity for the spectral transform of `x ↦ x^2 exp(-x^2)`:
`∫ ξ : ℝ, ((1 - 2 π^2 ξ^2) / 2) * k̂(ξ) * exp(2π i x ξ) dξ = x^2 exp(-x^2)`. -/
theorem integral_lagattaCounterexampleSpectral_mul_cexp (x : ℝ) :
    ∫ ξ : ℝ, (lagattaCounterexampleSpectral ξ : ℂ) * (gaussianSpectralDensity ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      (lagattaCounterexampleFun x : ℂ) := by
  let E : ℝ → ℂ := fun ξ ↦
    Complex.exp (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))
  have hE_eq (ξ : ℝ) : (gaussianSpectralDensity ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * E ξ := by
    unfold gaussianSpectralDensity
    simp only [E, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
      mul_assoc, ← Complex.exp_add]
  have hE_int : Integrable E := by
    simpa [E] using integrable_pow_mul_cexp_quad 0 x
  have hξE_int : Integrable (fun ξ : ℝ ↦ (ξ : ℂ) * E ξ) := by
    simpa [E] using integrable_pow_mul_cexp_quad 1 x
  have hξ2E_int : Integrable (fun ξ : ℝ ↦ (ξ : ℂ) ^ 2 * E ξ) := by
    simpa [E] using integrable_pow_mul_cexp_quad 2 x
  have hE_deriv (ξ : ℝ) : HasDerivAt E
      ((-2 * Real.pi ^ 2 * (ξ : ℂ) + 2 * Real.pi * Complex.I * (x : ℂ)) * E ξ) ξ := by
    have h1 : HasDerivAt (fun t : ℂ ↦
          -(Real.pi : ℂ) ^ 2 * t ^ 2 + 2 * Real.pi * Complex.I * (x : ℂ) * t)
        (-2 * Real.pi ^ 2 * (ξ : ℂ) + 2 * Real.pi * Complex.I * (x : ℂ)) (ξ : ℂ) := by
      have hp := (hasDerivAt_pow 2 (ξ : ℂ)).const_mul (-(Real.pi : ℂ) ^ 2)
      have hl := (hasDerivAt_id (ξ : ℂ)).const_mul (2 * Real.pi * Complex.I * (x : ℂ))
      convert hp.add hl using 1
      · ext t; simp only [Pi.add_apply, id_eq]
      · simp; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp
        (-(Real.pi : ℂ) ^ 2 * (t : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ)))
        ((-2 * Real.pi ^ 2 * (ξ : ℂ) + 2 * Real.pi * Complex.I * (x : ℂ)) * E ξ) ξ := by
      convert h1.cexp.comp_ofReal using 1
      simp only [E, mul_comm]
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [E]
  have hξE_deriv (ξ : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * E t)
      ((1 - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * E ξ) ξ := by
    have hcoe : HasDerivAt (Complex.ofReal : ℝ → ℂ) 1 ξ := (hasDerivAt_id ξ).ofReal_comp
    refine (hcoe.mul (hE_deriv ξ)).congr_deriv ?_
    ring
  have hE_bot : Tendsto E atBot (𝓝 0) := by
    refine ((tendsto_cexp_quad_zero (-x)).comp tendsto_neg_atBot_atTop).congr (fun ξ ↦ ?_)
    dsimp only [E, Function.comp_apply]
    push_cast
    ring_nf
  have hξE_bot : Tendsto (fun t : ℝ ↦ (t : ℂ) * E t) atBot (𝓝 0) := by
    have hneg : (fun t : ℝ ↦ -((-t : ℝ) : ℂ) *
          Complex.exp (-Real.pi ^ 2 * ((-t : ℝ) : ℂ) ^ 2 +
            2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) * ((-t : ℝ) : ℂ))) =
        fun t : ℝ ↦ (t : ℂ) * E t := by
      ext t
      dsimp only [E]
      simp only [Complex.ofReal_neg]
      ring_nf
    have hlim := ((tendsto_mul_cexp_quad_zero (-x)).neg).comp tendsto_neg_atBot_atTop
    rw [neg_zero] at hlim
    exact hlim.congr (fun t ↦ by
      simpa only [Function.comp_apply, Pi.neg_apply, neg_mul] using congrFun hneg t)
  have heq1 : (fun ξ : ℝ ↦
      (-2 * Real.pi ^ 2 * (ξ : ℂ) + 2 * Real.pi * Complex.I * (x : ℂ)) * E ξ) =
      fun ξ : ℝ ↦ -(2 * (Real.pi : ℂ) ^ 2 * ((ξ : ℂ) * E ξ)) +
        2 * Real.pi * Complex.I * (x : ℂ) * E ξ := by
    ext ξ; ring
  have heq2 : (fun ξ : ℝ ↦ (1 - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * E ξ) =
      fun ξ : ℝ ↦ (E ξ - 2 * (Real.pi : ℂ) ^ 2 * ((ξ : ℂ) ^ 2 * E ξ)) +
        2 * Real.pi * Complex.I * (x : ℂ) * ((ξ : ℂ) * E ξ) := by
    ext ξ; ring
  have hint1 : ∫ ξ : ℝ,
      ((-2 * Real.pi ^ 2 * (ξ : ℂ) + 2 * Real.pi * Complex.I * (x : ℂ)) * E ξ) = 0 :=
    integral_eq_zero_of_hasDerivAt_cexp_quad hE_deriv
      (by rw [heq1]; exact (hξE_int.const_mul _).neg.add (hE_int.const_mul _))
      (tendsto_cexp_quad_zero x) hE_bot
  have hint2 : ∫ ξ : ℝ, ((1 - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * E ξ) = 0 :=
    integral_eq_zero_of_hasDerivAt_cexp_quad hξE_deriv
      (by rw [heq2]; exact (hE_int.sub (hξ2E_int.const_mul _)).add (hξE_int.const_mul _))
      (tendsto_mul_cexp_quad_zero x) hξE_bot
  have hrel1 : 2 * (Real.pi : ℂ) ^ 2 * (∫ ξ : ℝ, (ξ : ℂ) * E ξ) =
      2 * Real.pi * Complex.I * (x : ℂ) * (∫ ξ : ℝ, E ξ) := by
    rw [heq1, integral_add (f := fun ξ : ℝ ↦ -(2 * (Real.pi : ℂ) ^ 2 * ((ξ : ℂ) * E ξ)))
      (g := fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (x : ℂ) * E ξ)
      (hξE_int.const_mul _).neg (hE_int.const_mul _),
      integral_neg, integral_const_mul, integral_const_mul] at hint1
    exact eq_of_sub_eq_zero (by linear_combination -hint1)
  have hrel2 : ∫ ξ : ℝ, (1 - 2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * E ξ =
      -(2 * Real.pi * Complex.I * (x : ℂ) * ∫ ξ : ℝ, (ξ : ℂ) * E ξ) := by
    have hsplit : ∫ ξ : ℝ, ((1 - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * E ξ) =
        (∫ ξ : ℝ, (1 - 2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * E ξ) +
          2 * Real.pi * Complex.I * (x : ℂ) * ∫ ξ : ℝ, (ξ : ℂ) * E ξ := by
      have hsub_eq : (fun ξ : ℝ ↦ (1 - 2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * E ξ) =
          fun ξ : ℝ ↦ E ξ - 2 * (Real.pi : ℂ) ^ 2 * ((ξ : ℂ) ^ 2 * E ξ) := by
        ext ξ; ring
      have hadd_eq : (fun ξ : ℝ ↦ (1 - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * E ξ) =
          fun ξ : ℝ ↦ ((1 - 2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * E ξ) +
            2 * Real.pi * Complex.I * (x : ℂ) * ((ξ : ℂ) * E ξ) := by
        ext ξ; ring
      rw [hadd_eq, integral_add (by rw [hsub_eq]; exact hE_int.sub (hξ2E_int.const_mul _))
        (hξE_int.const_mul _), integral_const_mul]
    rw [hsplit] at hint2
    exact eq_neg_of_add_eq_zero_left (by linear_combination hint2)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcomb : ∫ ξ : ℝ, (1 - 2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * E ξ =
      2 * (x : ℂ) ^ 2 * ∫ ξ : ℝ, E ξ := by
    rw [hrel2]
    have hξE_val : ∫ ξ : ℝ, (ξ : ℂ) * E ξ =
        (Complex.I * (x : ℂ) / Real.pi) * ∫ ξ : ℝ, E ξ := by
      apply mul_left_cancel₀ (show (2 * (Real.pi : ℂ) ^ 2) ≠ 0 by simp [hpi_ne])
      rw [hrel1]
      field_simp
    rw [hξE_val]
    calc
      -(2 * Real.pi * Complex.I * (x : ℂ) * ((Complex.I * (x : ℂ) / Real.pi) * ∫ ξ : ℝ, E ξ))
          = -2 * (Complex.I ^ 2) * (x : ℂ) ^ 2 * (∫ ξ : ℝ, E ξ) := by field_simp
      _ = 2 * (x : ℂ) ^ 2 * ∫ ξ : ℝ, E ξ := by rw [Complex.I_sq]; ring
  have hbase : (Real.sqrt Real.pi : ℂ) * ∫ ξ : ℝ, E ξ = (Real.exp (-x ^ 2) : ℂ) := by
    have h0 := integral_gaussianSpectralDensity_mul_cexp x
    have hfun : (fun ξ : ℝ ↦ (gaussianSpectralDensity ξ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) =
        fun ξ : ℝ ↦ (Real.sqrt Real.pi : ℂ) * E ξ := funext hE_eq
    rw [hfun, integral_const_mul] at h0
    exact h0
  have hmain : (fun ξ : ℝ ↦ (lagattaCounterexampleSpectral ξ : ℂ) *
      (gaussianSpectralDensity ξ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) =
      fun ξ : ℝ ↦ ((Real.sqrt Real.pi : ℂ) / 2) *
        ((1 - 2 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * E ξ) := by
    ext ξ
    rw [mul_assoc, hE_eq]
    unfold lagattaCounterexampleSpectral
    push_cast
    ring
  rw [hmain, integral_const_mul, hcomb]
  calc
    (Real.sqrt Real.pi : ℂ) / 2 * (2 * (x : ℂ) ^ 2 * ∫ ξ : ℝ, E ξ)
        = (x : ℂ) ^ 2 * ((Real.sqrt Real.pi : ℂ) * ∫ ξ : ℝ, E ξ) := by ring
    _ = (x : ℂ) ^ 2 * (Real.exp (-x ^ 2) : ℂ) := by rw [hbase]
    _ = (lagattaCounterexampleFun x : ℂ) := by
      unfold lagattaCounterexampleFun
      push_cast
      rfl

private lemma memLp_lagattaSpectralLp :
    MemLp (fun ξ : ℝ ↦ (lagattaCounterexampleSpectral ξ : ℂ)) 2 gaussianSpectralMeasure := by
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  dsimp only [gaussianSpectralMeasure]
  rw [integrable_withDensity_iff
    (measurable_gaussianSpectralDensityNN.coe_nnreal_ennreal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
  let f₀ : ℝ → ℝ := fun ξ ↦
    (Real.sqrt Real.pi / 4) * (ξ ^ 0 * Real.exp (-Real.pi ^ 2 * ξ ^ 2))
  let f₂ : ℝ → ℝ := fun ξ ↦
    Real.sqrt Real.pi * Real.pi ^ 2 * (ξ ^ 2 * Real.exp (-Real.pi ^ 2 * ξ ^ 2))
  let f₄ : ℝ → ℝ := fun ξ ↦
    Real.sqrt Real.pi * Real.pi ^ 4 * (ξ ^ 4 * Real.exp (-Real.pi ^ 2 * ξ ^ 2))
  have heq : (fun ξ : ℝ ↦ ‖(lagattaCounterexampleSpectral ξ : ℂ)‖ ^ 2 *
      (gaussianSpectralDensityNN ξ : ENNReal).toReal) = (f₀ - f₂) + f₄ := by
    ext ξ
    simp only [Pi.add_apply, Pi.sub_apply, f₀, f₂, f₄]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change (lagattaCounterexampleSpectral ξ) ^ 2 * gaussianSpectralDensity ξ = _
    unfold lagattaCounterexampleSpectral gaussianSpectralDensity
    ring
  rw [heq]
  exact (((integrable_pow_mul_exp_neg_pi_sq 0).const_mul _).sub
    ((integrable_pow_mul_exp_neg_pi_sq 2).const_mul _)).add
    ((integrable_pow_mul_exp_neg_pi_sq 4).const_mul _)

/-- Element of `L²(ℝ, k̂(ξ) dξ)` given by `ξ ↦ (1 - 2 π^2 ξ^2) / 2`. -/
noncomputable def lagattaSpectralLp : Lp ℂ 2 gaussianSpectralMeasure :=
  memLp_lagattaSpectralLp.toLp _

lemma lagattaSpectralLp_ae_eq :
    (lagattaSpectralLp : ℝ → ℂ) =ᵐ[gaussianSpectralMeasure]
      fun ξ : ℝ ↦ (lagattaCounterexampleSpectral ξ : ℂ) := by
  unfold lagattaSpectralLp
  exact memLp_lagattaSpectralLp.coeFn_toLp

/-! ### 3. Gaussian RKHS, analytic continuation uniqueness, and minimal-norm extension -/

local instance instFactPosSemidefGaussianKernelOp :
    Fact (positiveDefiniteKernelOperator gaussianKernel).PosSemidef :=
  ⟨posSemidef_positiveDefiniteKernelOperator posSemidef_gaussianKernel⟩

/-- Canonical real RKHS of `gaussianKernel` on `ℝ`. -/
noncomputable abbrev GaussianRKHSReal :=
  RKHS.OfKernel (positiveDefiniteKernelOperator gaussianKernel)

/-- Canonical real RKHS of `gaussianKernel` restricted to `[0, 2]`. -/
noncomputable abbrev GaussianRKHSInterval :=
  RKHS.RestrictSpace GaussianRKHSReal (Set.Icc (0 : ℝ) 2)

/-- Canonical inclusion `[0, 1/2] ↪ [0, 2]`. -/
def embedIcc : Set.Icc (0 : ℝ) (1 / 2) → Set.Icc (0 : ℝ) 2 :=
  fun x ↦ ⟨x.1, ⟨x.2.1, by linarith [x.2.2]⟩⟩

/-- Canonical real RKHS of `gaussianKernel` restricted to `[0, 1/2]` via `GaussianRKHSInterval`. -/
noncomputable abbrev GaussianRKHSSubInterval :=
  RKHS.PullbackSpace GaussianRKHSInterval embedIcc

private noncomputable def spectralAnalysisOpAux {X : Type*} (ι : X → ℝ) :
    (X →₀ ℝ) →ₗ[ℝ] Lp ℂ 2 gaussianSpectralMeasure :=
  Finsupp.linearCombination ℝ (fun x : X ↦ gaussianSpectralFeature (ι x))

private lemma norm_spectralAnalysisOpAux_eq {X : Type*} (ι : X → ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (hker : ∀ x y : X, RKHS.kernel H x y 1 = gaussianKernel (ι x) (ι y))
    (v : X →₀ ℝ) :
    ‖spectralAnalysisOpAux ι v‖ =
      ‖Finsupp.linearCombination ℝ (fun x : X ↦ RKHS.kerFun H x 1) v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hlhs : ‖spectralAnalysisOpAux ι v‖ ^ 2 =
      Complex.re ⟪spectralAnalysisOpAux ι v, spectralAnalysisOpAux ι v⟫_ℂ := by
    have hs : ⟪spectralAnalysisOpAux ι v, spectralAnalysisOpAux ι v⟫_ℂ =
        ((‖spectralAnalysisOpAux ι v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hs, Complex.ofReal_re]
  rw [hlhs, ← inner_self_eq_norm_sq (𝕜 := ℝ)]
  simp only [spectralAnalysisOpAux, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : Complex.re ⟪v b • gaussianSpectralFeature (ι b),
      v a • gaussianSpectralFeature (ι a)⟫_ℂ =
      v b * v a * gaussianKernel (ι b) (ι a) := by
    rw [← algebraMap_smul ℂ (v b), ← algebraMap_smul ℂ (v a), inner_smul_left, inner_smul_right,
      Complex.coe_algebraMap, Complex.conj_ofReal, inner_gaussianSpectralFeature]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have h2 : ⟪v b • RKHS.kerFun H b 1, v a • RKHS.kerFun H a 1⟫_ℝ =
      v b * v a * gaussianKernel (ι b) (ι a) := by
    rw [real_inner_smul_left, real_inner_smul_right, RKHS.kerFun_inner, RKHS.kerFun_apply,
      hker b a, RCLike.inner_apply, conj_trivial, mul_one]
    ring
  exact h1.trans h2.symm

private lemma denseRange_kerFunOne {X : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] :
    DenseRange (Finsupp.linearCombination ℝ (fun x : X ↦ RKHS.kerFun H x 1)) := by
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
    Finsupp.range_linearCombination]
  refine top_unique ?_
  rw [← RKHS.kerFun_dense H]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, r, rfl⟩
  have hsmul : RKHS.kerFun H x r = r • RKHS.kerFun H x 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hsmul]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨x, rfl⟩)

/-- Canonical `ℝ`-linear spectral analysis map `H →L[ℝ] L²(ℝ, k̂(ξ) dξ)` sending `kerFun H x 1`
to `ξ ↦ exp(2π i ι(x) ξ)`. -/
noncomputable def spectralAnalysisOp {X : Type*} (ι : X → ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] :
    H →L[ℝ] Lp ℂ 2 gaussianSpectralMeasure :=
  (spectralAnalysisOpAux ι).extendOfNorm
    (Finsupp.linearCombination ℝ (fun x : X ↦ RKHS.kerFun H x 1))

lemma spectralAnalysisOp_kerFun_one {X : Type*} (ι : X → ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (hker : ∀ x y : X, RKHS.kernel H x y 1 = gaussianKernel (ι x) (ι y))
    (x : X) :
    spectralAnalysisOp ι H (RKHS.kerFun H x 1) = gaussianSpectralFeature (ι x) := by
  unfold spectralAnalysisOp
  have happ := LinearMap.extendOfNorm_eq (denseRange_kerFunOne H)
    ⟨1, fun v ↦ by simpa only [one_mul] using (norm_spectralAnalysisOpAux_eq ι H hker v).le⟩
    (Finsupp.single x 1)
  simpa only [spectralAnalysisOpAux, Finsupp.linearCombination_single, one_smul] using happ

lemma spectralAnalysisOp_apply_eq {X : Type*} (ι : X → ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (hker : ∀ x y : X, RKHS.kernel H x y 1 = gaussianKernel (ι x) (ι y))
    (g : H) (x : X) :
    g x = Complex.re ⟪gaussianSpectralFeature (ι x), spectralAnalysisOp ι H g⟫_ℂ := by
  let L₁ : H →L[ℝ] ℝ := RKHS.eval H x
  let L₂ : H →L[ℝ] ℝ :=
    (Complex.reCLM.comp ((innerSL ℂ (gaussianSpectralFeature (ι x))).restrictScalars ℝ)).comp
      (spectralAnalysisOp ι H)
  have hL : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on (s := {z : H | ∃ y, RKHS.kerFun H y 1 = z})
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_) ?_
    · refine top_unique ?_
      rw [← RKHS.kerFun_dense H]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨y, r, rfl⟩
      have hsmul : RKHS.kerFun H y r = r • RKHS.kerFun H y 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨y, rfl⟩)
    · rintro _ ⟨y, rfl⟩
      dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
        RKHS.eval_apply, RKHS.kerFun_apply, hker x y,
        spectralAnalysisOp_kerFun_one ι H hker y,
        inner_gaussianSpectralFeature, Complex.ofReal_re]
  have hev : g x = L₁ g := (RKHS.eval_apply x g).symm
  rw [hev]
  exact congrArg (fun L : H →L[ℝ] ℝ ↦ L g) hL

lemma kernel_gaussianRKHSReal_one (t s : ℝ) :
    RKHS.kernel GaussianRKHSReal t s 1 = gaussianKernel t s := by
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp

lemma kernel_gaussianRKHSInterval_one (t s : Set.Icc (0 : ℝ) 2) :
    RKHS.kernel GaussianRKHSInterval t s 1 = gaussianKernel t.1 s.1 := by
  rw [RKHS.kernel_pullbackSpace]
  exact kernel_gaussianRKHSReal_one t.1 s.1

/-- `lagattaCounterexampleFun` belongs to the Gaussian RKHS on `ℝ`. -/
theorem exists_gaussianRKHSReal_eq_lagattaCounterexampleFun :
    ∃ f : GaussianRKHSReal, ∀ x : ℝ, f x = lagattaCounterexampleFun x := by
  let U := spectralAnalysisOp id GaussianRKHSReal
  let ℓ : GaussianRKHSReal →L[ℝ] ℝ :=
    (Complex.reCLM.comp ((innerSL ℂ lagattaSpectralLp).restrictScalars ℝ)).comp U
  refine ⟨(InnerProductSpace.toDual ℝ GaussianRKHSReal).symm ℓ, fun x ↦ ?_⟩
  have h1 : @inner ℝ ℝ _ (1 : ℝ) (((InnerProductSpace.toDual ℝ GaussianRKHSReal).symm ℓ) x) =
      ((InnerProductSpace.toDual ℝ GaussianRKHSReal).symm ℓ) x := by
    rw [RCLike.inner_apply, conj_trivial, mul_one]
  rw [← h1, ← RKHS.kerFun_inner (H := GaussianRKHSReal) (𝕜 := ℝ) (V := ℝ),
    real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp only [ℓ, U, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Complex.reCLM_apply, innerSL_apply_apply,
    spectralAnalysisOp_kerFun_one id GaussianRKHSReal kernel_gaussianRKHSReal_one, id_eq]
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun ξ : ℝ ↦ ⟪lagattaSpectralLp ξ, (gaussianSpectralFeature x) ξ⟫_ℂ) =ᵐ[
      gaussianSpectralMeasure]
      fun ξ : ℝ ↦ (lagattaCounterexampleSpectral ξ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    filter_upwards [gaussianSpectralFeature_ae_eq x, lagattaSpectralLp_ae_eq] with ξ hx hφ
    rw [hx, hφ, RCLike.inner_apply', Complex.conj_ofReal]
  rw [integral_congr_ae hae, gaussianSpectralMeasure,
    integral_withDensity_eq_integral_smul measurable_gaussianSpectralDensityNN]
  have hsmul : (fun ξ : ℝ ↦ (gaussianSpectralDensityNN ξ) •
      ((lagattaCounterexampleSpectral ξ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))) =
      fun ξ : ℝ ↦ (lagattaCounterexampleSpectral ξ : ℂ) * (gaussianSpectralDensity ξ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    ext ξ
    rw [NNReal.smul_def, Complex.real_smul]
    change (gaussianSpectralDensity ξ : ℂ) * _ = _
    ring
  rw [hsmul, integral_lagattaCounterexampleSpectral_mul_cexp x, Complex.ofReal_re]

/-- Canonical representative of `lagattaFull` in `GaussianRKHSInterval`. -/
noncomputable def lagattaFullRKHS : GaussianRKHSInterval :=
  Submodule.Quotient.mk (Classical.choose exists_gaussianRKHSReal_eq_lagattaCounterexampleFun)

lemma lagattaFullRKHS_apply (x : Set.Icc (0 : ℝ) 2) :
    lagattaFullRKHS x = lagattaFull x := by
  rw [lagattaFullRKHS, RKHS.pullbackSpace_mk_apply]
  exact Classical.choose_spec exists_gaussianRKHSReal_eq_lagattaCounterexampleFun x.1

/-- Canonical representative of `lagattaSub` in `GaussianRKHSSubInterval`. -/
noncomputable def lagattaSubRKHS : GaussianRKHSSubInterval :=
  Submodule.Quotient.mk lagattaFullRKHS

lemma lagattaSubRKHS_apply (x : Set.Icc (0 : ℝ) (1 / 2)) :
    lagattaSubRKHS x = lagattaSub x := by
  rw [lagattaSubRKHS, RKHS.pullbackSpace_mk_apply, lagattaFullRKHS_apply]
  rfl

private lemma measurePreserving_neg_gaussianSpectralMeasure :
    MeasurePreserving Neg.neg gaussianSpectralMeasure gaussianSpectralMeasure := by
  refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_neg hs, gaussianSpectralMeasure,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hvol : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  rw [← hvol.setLIntegral_comp_preimage hs
    (f := fun ξ ↦ (gaussianSpectralDensityNN ξ : ℝ≥0∞))
    (measurable_gaussianSpectralDensityNN.coe_nnreal_ennreal)]
  refine setLIntegral_congr_fun (measurable_neg hs) fun ξ _ ↦ ?_
  simp [gaussianSpectralDensityNN, gaussianSpectralDensity_neg]

private lemma spectralAnalysisOp_interval_ae_conj_neg (g : GaussianRKHSInterval) :
    (fun ξ : ℝ ↦ star ((spectralAnalysisOp Subtype.val GaussianRKHSInterval g) (-ξ))) =ᵐ[
      gaussianSpectralMeasure]
      (spectralAnalysisOp Subtype.val GaussianRKHSInterval g : ℝ → ℂ) := by
  let U := spectralAnalysisOp Subtype.val GaussianRKHSInterval
  have hmp : MeasurePreserving Neg.neg gaussianSpectralMeasure gaussianSpectralMeasure :=
    measurePreserving_neg_gaussianSpectralMeasure
  have hflip_mem (ψ : Lp ℂ 2 gaussianSpectralMeasure) :
      MemLp (fun ξ : ℝ ↦ star (ψ (-ξ))) 2 gaussianSpectralMeasure := by
    have hcomp : MemLp (fun ξ : ℝ ↦ ψ (-ξ)) 2 gaussianSpectralMeasure :=
      (Lp.memLp ψ).comp_measurePreserving hmp
    refine hcomp.of_le_mul (c := 1)
      ((continuous_star.comp_aestronglyMeasurable hcomp.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ξ ↦ by simp)
  let flipLin : Lp ℂ 2 gaussianSpectralMeasure →ₗ[ℝ] Lp ℂ 2 gaussianSpectralMeasure :=
    { toFun := fun ψ ↦ (hflip_mem ψ).toLp _
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_add ψ₁ ψ₂)] with ξ hadd
        simp only [Pi.add_apply] at hadd ⊢
        exact (congrArg star hadd).trans (star_add _ _)
      map_smul' := fun r ψ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul r ψ)] with ξ hsm
        simp only [Pi.smul_apply] at hsm
        simp [hsm, Complex.real_smul] }
  let flip : Lp ℂ 2 gaussianSpectralMeasure →L[ℝ] Lp ℂ 2 gaussianSpectralMeasure :=
    flipLin.mkContinuous 1 fun ψ ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have hcomp : MemLp (fun ξ : ℝ ↦ ψ (-ξ)) 2 gaussianSpectralMeasure :=
        (Lp.memLp ψ).comp_measurePreserving hmp
      have heq : eLpNorm (⇑(flipLin ψ)) 2 gaussianSpectralMeasure =
          eLpNorm ⇑ψ 2 gaussianSpectralMeasure := by
        calc
          eLpNorm (⇑((hflip_mem ψ).toLp _)) 2 gaussianSpectralMeasure
              = eLpNorm (fun ξ : ℝ ↦ star (ψ (-ξ))) 2 gaussianSpectralMeasure :=
                eLpNorm_congr_ae (hflip_mem ψ).coeFn_toLp
          _ = eLpNorm (fun ξ : ℝ ↦ ψ (-ξ)) 2 gaussianSpectralMeasure :=
                eLpNorm_congr_norm_ae
                  (continuous_star.comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
                  hcomp.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ norm_star _)
          _ = eLpNorm ⇑ψ 2 gaussianSpectralMeasure :=
                eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ) hmp
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ) heq.le
  have hflipU : flip.comp U = U := by
    refine ContinuousLinearMap.ext_on
      (s := {z : GaussianRKHSInterval | ∃ y, RKHS.kerFun GaussianRKHSInterval y 1 = z})
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_) ?_
    · refine top_unique ?_
      rw [← RKHS.kerFun_dense GaussianRKHSInterval]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨y, r, rfl⟩
      have hsmul : RKHS.kerFun GaussianRKHSInterval y r =
          r • RKHS.kerFun GaussianRKHSInterval y 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨y, rfl⟩)
    · rintro _ ⟨y, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, U,
        spectralAnalysisOp_kerFun_one Subtype.val GaussianRKHSInterval
          kernel_gaussianRKHSInterval_one,
        flip, flipLin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      ext1
      filter_upwards [(hflip_mem (gaussianSpectralFeature y.1)).coeFn_toLp,
        hmp.quasiMeasurePreserving.ae (gaussianSpectralFeature_ae_eq y.1),
        gaussianSpectralFeature_ae_eq y.1] with ξ hcoe hneg hpos
      rw [hcoe, hneg, hpos, RCLike.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg]
      ring
  have hfg : flip (U g) = U g := congrArg (fun T ↦ T g) hflipU
  conv_rhs => rw [← hfg]
  exact (hflip_mem (U g)).coeFn_toLp.symm

private lemma entire_of_spectralLp (ψ : Lp ℂ 2 gaussianSpectralMeasure) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ ξ : ℝ,
      Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ)) * ψ ξ ∂gaussianSpectralMeasure) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let F : ℂ → ℝ → ℂ := fun z ξ ↦
    Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ)) * ψ ξ *
      (gaussianSpectralDensity ξ : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z ξ ↦
    (-2 * Real.pi * Complex.I * (ξ : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ)) * ψ ξ *
      (gaussianSpectralDensity ξ : ℂ)
  let bound : ℝ → ℝ := fun ξ ↦
    ((1 + 2 * Real.pi * |ξ|) * Real.exp (2 * Real.pi * R * |ξ|) *
      Real.sqrt (gaussianSpectralDensity ξ)) *
    (‖ψ ξ‖ * Real.sqrt (gaussianSpectralDensity ξ))
  have hmeas_ψ : AEStronglyMeasurable (ψ : ℝ → ℂ) volume := by
    have h0 : AEStronglyMeasurable (ψ : ℝ → ℂ)
        (volume.withDensity fun ξ ↦ (gaussianSpectralDensityNN ξ : ℝ≥0∞)) :=
      Lp.aestronglyMeasurable ψ
    have hmul : AEStronglyMeasurable
        (fun ξ : ℝ ↦ (gaussianSpectralDensityNN ξ) • ψ ξ) volume :=
      (aestronglyMeasurable_withDensity_iff measurable_gaussianSpectralDensityNN).mp h0
    have hinv : Measurable (fun ξ : ℝ ↦ (gaussianSpectralDensityNN ξ : ℝ)⁻¹) :=
      (measurable_gaussianSpectralDensityNN.subtype_val).inv
    have hprod := hinv.aestronglyMeasurable.smul hmul
    refine hprod.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hne : (gaussianSpectralDensityNN ξ : ℝ) ≠ 0 :=
      ne_of_gt (gaussianSpectralDensity_pos ξ)
    rw [Pi.smul_apply', Complex.real_smul, NNReal.smul_def, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]
  have hbound_int : Integrable bound volume := by
    have h1 : MemLp (fun ξ : ℝ ↦ (1 + 2 * Real.pi * |ξ|) * Real.exp (2 * Real.pi * R * |ξ|) *
        Real.sqrt (gaussianSpectralDensity ξ)) 2 volume := by
      refine (MeasureTheory.memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
      let g₁ : ℝ → ℝ := fun ξ ↦ (2 * Real.sqrt Real.pi * Real.exp (8 * R ^ 2)) *
        Real.exp (-(Real.pi ^ 2 / 2) * ξ ^ 2)
      let g₂ : ℝ → ℝ := fun ξ ↦ (8 * Real.pi ^ 2 * Real.sqrt Real.pi * Real.exp (8 * R ^ 2)) *
        (ξ ^ 2 * Real.exp (-(Real.pi ^ 2 / 2) * ξ ^ 2))
      have hg₂_base : Integrable (fun ξ : ℝ ↦ ξ ^ (2 : ℕ) * Real.exp (-(Real.pi ^ 2 / 2) * ξ ^ 2))
          volume := by
        have hraw := integrable_rpow_mul_exp_neg_mul_sq (b := Real.pi ^ 2 / 2) (by positivity)
          (s := 2) (by norm_num)
        refine hraw.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
        norm_cast
      have hdom : Integrable (g₁ + g₂) volume :=
        ((integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 / 2)).const_mul _).add
          (hg₂_base.const_mul _)
      refine Integrable.mono' hdom (by fun_prop) ?_
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply, g₁, g₂]
      have hsq_dens : Real.sqrt (gaussianSpectralDensity ξ) ^ 2 = gaussianSpectralDensity ξ :=
        Real.sq_sqrt (gaussianSpectralDensity_nonneg ξ)
      have hquad : 4 * Real.pi * R * |ξ| - Real.pi ^ 2 * ξ ^ 2 ≤
          8 * R ^ 2 - (Real.pi ^ 2 / 2) * ξ ^ 2 := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hsq_nonneg : 0 ≤ (Real.pi * |ξ| - 4 * R) ^ 2 := sq_nonneg _
        have habs_sq : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
        nlinarith [sq_pos_of_pos hpi]
      have hlin_sq : (1 + 2 * Real.pi * |ξ|) ^ 2 ≤ 2 + 8 * Real.pi ^ 2 * ξ ^ 2 := by
        have hsq_nonneg : 0 ≤ (1 - 2 * Real.pi * |ξ|) ^ 2 := sq_nonneg _
        have habs_sq : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
        nlinarith
      have hexp_split : Real.exp (8 * R ^ 2 - (Real.pi ^ 2 / 2) * ξ ^ 2) =
          Real.exp (8 * R ^ 2) * Real.exp (-(Real.pi ^ 2 / 2) * ξ ^ 2) := by
        rw [sub_eq_add_neg, ← neg_mul, Real.exp_add]
      calc
        ((1 + 2 * Real.pi * |ξ|) * Real.exp (2 * Real.pi * R * |ξ|) *
            Real.sqrt (gaussianSpectralDensity ξ)) ^ 2
            = (1 + 2 * Real.pi * |ξ|) ^ 2 * (Real.exp (2 * Real.pi * R * |ξ|)) ^ 2 *
                Real.sqrt (gaussianSpectralDensity ξ) ^ 2 := by
              rw [mul_pow, mul_pow]
        _ = (1 + 2 * Real.pi * |ξ|) ^ 2 * Real.sqrt Real.pi *
              (Real.exp (2 * (2 * Real.pi * R * |ξ|)) * Real.exp (-Real.pi ^ 2 * ξ ^ 2)) := by
              rw [hsq_dens, gaussianSpectralDensity_def, ← Real.exp_nat_mul]
              norm_cast
              ring
        _ = (1 + 2 * Real.pi * |ξ|) ^ 2 * Real.sqrt Real.pi *
              Real.exp (4 * Real.pi * R * |ξ| - Real.pi ^ 2 * ξ ^ 2) := by
              rw [← Real.exp_add]
              congr 2
              ring
        _ ≤ (2 + 8 * Real.pi ^ 2 * ξ ^ 2) * Real.sqrt Real.pi *
              Real.exp (8 * R ^ 2 - (Real.pi ^ 2 / 2) * ξ ^ 2) := by
              gcongr
        _ = (2 * Real.sqrt Real.pi * Real.exp (8 * R ^ 2)) *
              Real.exp (-(Real.pi ^ 2 / 2) * ξ ^ 2) +
            (8 * Real.pi ^ 2 * Real.sqrt Real.pi * Real.exp (8 * R ^ 2)) *
              (ξ ^ 2 * Real.exp (-(Real.pi ^ 2 / 2) * ξ ^ 2)) := by
              rw [hexp_split]
              ring
    have h2 : MemLp (fun ξ : ℝ ↦ ‖ψ ξ‖ * Real.sqrt (gaussianSpectralDensity ξ)) 2 volume := by
      refine (MeasureTheory.memLp_two_iff_integrable_sq_norm
        ((hmeas_ψ.norm).mul
          (continuous_gaussianSpectralDensity.sqrt.aestronglyMeasurable))).mpr ?_
      have hlp := (MeasureTheory.memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
      conv at hlp => arg 2; unfold gaussianSpectralMeasure
      rw [integrable_withDensity_iff
        measurable_gaussianSpectralDensityNN.coe_nnreal_ennreal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)] at hlp
      refine hlp.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (by positivity), mul_pow,
        Real.sq_sqrt (gaussianSpectralDensity_nonneg ξ)]
      rfl
    exact h1.integrable_mul h2
  have hF_meas_all (z : ℂ) : AEStronglyMeasurable (F z) volume := by
    have hexp : Continuous fun ξ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
      fun_prop
    exact (hexp.aestronglyMeasurable.mul hmeas_ψ).mul
      (Complex.continuous_ofReal.comp continuous_gaussianSpectralDensity).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hexp : Continuous fun ξ : ℝ ↦ (-2 * Real.pi * Complex.I * (ξ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * z₀ * (ξ : ℂ)) := by
      fun_prop
    exact (hexp.aestronglyMeasurable.mul hmeas_ψ).mul
      (Complex.continuous_ofReal.comp continuous_gaussianSpectralDensity).aestronglyMeasurable
  have hball_exp (z : ℂ) (hz : z ∈ Metric.ball z₀ 1) (ξ : ℝ) :
      ‖Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ ≤
        Real.exp (2 * Real.pi * R * |ξ|) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (-2 * Real.pi * Complex.I * z * (ξ : ℂ)).re = 2 * Real.pi * z.im * ξ := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have him : z.im * ξ ≤ |z.im| * |ξ| := by
      simpa [abs_mul] using le_abs_self (z.im * ξ)
    have hnorm_im : |z.im| ≤ R := by
      have hdist : ‖z‖ ≤ R := by
        have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        calc
          ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = R := by dsimp only [R]; ring
      exact (Complex.abs_im_le_norm z).trans hdist
    have hpi : 0 < 2 * Real.pi := by positivity
    calc
      2 * Real.pi * z.im * ξ = (2 * Real.pi) * (z.im * ξ) := by ring
      _ ≤ (2 * Real.pi) * (R * |ξ|) :=
          mul_le_mul_of_nonneg_left
            (him.trans (mul_le_mul_of_nonneg_right hnorm_im (abs_nonneg ξ))) hpi.le
      _ = 2 * Real.pi * R * |ξ| := by ring
  have hF_int : Integrable (F z₀) volume := by
    refine Integrable.mono' hbound_int (hF_meas_all z₀) ?_
    filter_upwards with ξ
    have hsq : Real.sqrt (gaussianSpectralDensity ξ) * Real.sqrt (gaussianSpectralDensity ξ) =
        gaussianSpectralDensity ξ :=
      Real.mul_self_sqrt (gaussianSpectralDensity_nonneg ξ)
    have hexp := hball_exp z₀ (Metric.mem_ball_self zero_lt_one) ξ
    have h1 : 1 ≤ 1 + 2 * Real.pi * |ξ| := by linarith [show 0 ≤ 2 * Real.pi * |ξ| by positivity]
    calc
      ‖F z₀ ξ‖ = ‖Complex.exp (-2 * Real.pi * Complex.I * z₀ * (ξ : ℂ))‖ * ‖ψ ξ‖ *
          gaussianSpectralDensity ξ := by
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (gaussianSpectralDensity_nonneg ξ)]
      _ ≤ ((1 + 2 * Real.pi * |ξ|) * Real.exp (2 * Real.pi * R * |ξ|)) * ‖ψ ξ‖ *
          (Real.sqrt (gaussianSpectralDensity ξ) * Real.sqrt (gaussianSpectralDensity ξ)) := by
        rw [hsq]
        have hmul1 : ‖Complex.exp (-2 * Real.pi * Complex.I * z₀ * (ξ : ℂ))‖ ≤
            (1 + 2 * Real.pi * |ξ|) * Real.exp (2 * Real.pi * R * |ξ|) := by
          nlinarith [Real.exp_pos (2 * Real.pi * R * |ξ|)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _)) (gaussianSpectralDensity_nonneg ξ)
      _ = bound ξ := by dsimp only [bound]; ring
  have h_bound : ∀ᵐ ξ ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖F' z ξ‖ ≤ bound ξ := by
    refine Filter.Eventually.of_forall fun ξ z hz ↦ ?_
    have hsq : Real.sqrt (gaussianSpectralDensity ξ) * Real.sqrt (gaussianSpectralDensity ξ) =
        gaussianSpectralDensity ξ :=
      Real.mul_self_sqrt (gaussianSpectralDensity_nonneg ξ)
    have hpre : ‖(-2 * Real.pi * Complex.I * (ξ : ℂ))‖ ≤ 1 + 2 * Real.pi * |ξ| := by
      have hnorm_pre : ‖(-2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      linarith
    calc
      ‖F' z ξ‖ = ‖(-2 * Real.pi * Complex.I * (ξ : ℂ))‖ *
          ‖Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ))‖ * ‖ψ ξ‖ *
          gaussianSpectralDensity ξ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (gaussianSpectralDensity_nonneg ξ)]
      _ ≤ (1 + 2 * Real.pi * |ξ|) * Real.exp (2 * Real.pi * R * |ξ|) * ‖ψ ξ‖ *
          (Real.sqrt (gaussianSpectralDensity ξ) * Real.sqrt (gaussianSpectralDensity ξ)) := by
        rw [hsq]
        have h1 := mul_le_mul hpre (hball_exp z hz ξ) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (gaussianSpectralDensity_nonneg ξ)
      _ = bound ξ := by dsimp only [bound]; ring
  have h_diff : ∀ᵐ ξ ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · ξ) (F' z ξ) z := by
    refine Filter.Eventually.of_forall fun ξ z _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ -2 * Real.pi * Complex.I * w * (ξ : ℂ))
        (-2 * Real.pi * Complex.I * (ξ : ℂ)) z := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hasDerivAt_id z).const_mul (-2 * Real.pi * Complex.I * (ξ : ℂ))
    simpa [F, F', mul_assoc, mul_comm, mul_left_comm] using
      hlin.cexp.mul_const (ψ ξ * (gaussianSpectralDensity ξ : ℂ))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall hF_meas_all) hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq_fn : (fun z : ℂ ↦ ∫ ξ : ℝ,
      Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ)) * ψ ξ ∂gaussianSpectralMeasure) =
      fun z : ℂ ↦ ∫ ξ : ℝ, F z ξ ∂volume := by
    ext z
    dsimp only [gaussianSpectralMeasure]
    rw [integral_withDensity_eq_integral_smul measurable_gaussianSpectralDensityNN]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hsm : (gaussianSpectralDensityNN ξ) •
        (Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ)) * ψ ξ) = F z ξ := by
      rw [NNReal.smul_def, Complex.real_smul]
      change (gaussianSpectralDensity ξ : ℂ) * _ = F z ξ
      dsimp only [F]
      ring
    exact hsm
  rw [heq_fn]
  exact hderiv.differentiableAt

/-- **Analytic continuation uniqueness on `[0, 2]`**: any function in `GaussianRKHSInterval`
that vanishes on `[0, 1/2]` vanishes identically on `[0, 2]`. -/
theorem gaussianRKHSInterval_eq_zero_of_eq_zero_on_sub (g : GaussianRKHSInterval)
    (hg : ∀ x : Set.Icc (0 : ℝ) (1 / 2), g (embedIcc x) = 0) : g = 0 := by
  let U := spectralAnalysisOp Subtype.val GaussianRKHSInterval
  let ψ : Lp ℂ 2 gaussianSpectralMeasure := U g
  let G : ℂ → ℂ := fun z ↦ ∫ ξ : ℝ,
    Complex.exp (-2 * Real.pi * Complex.I * z * (ξ : ℂ)) * ψ ξ ∂gaussianSpectralMeasure
  have hG_entire : AnalyticOnNhd ℂ G Set.univ :=
    fun z _ ↦ (entire_of_spectralLp ψ).analyticAt z
  have hG_real_eval (x : ℝ) : Complex.re (G (x : ℂ)) =
      Complex.re ⟪gaussianSpectralFeature x, ψ⟫_ℂ := by
    congr 1
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gaussianSpectralFeature_ae_eq x] with ξ hx
    rw [hx, RCLike.inner_apply', ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring_nf
  have hG_im_zero (x : ℝ) : G (x : ℂ) = (Complex.re (G (x : ℂ)) : ℂ) := by
    let negEquiv : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
    have hmp : MeasurePreserving negEquiv gaussianSpectralMeasure gaussianSpectralMeasure :=
      measurePreserving_neg_gaussianSpectralMeasure
    have hconj : star (G (x : ℂ)) = G (x : ℂ) := by
      dsimp only [G]
      rw [RCLike.star_def, ← integral_conj]
      have hstep : (∫ ξ : ℝ, (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) *
          (ξ : ℂ)) * ψ ξ) ∂gaussianSpectralMeasure) =
          ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((-ξ : ℝ) : ℂ)) *
            star (ψ (-ξ)) ∂gaussianSpectralMeasure := by
        rw [← hmp.integral_comp' (g := fun ξ : ℝ ↦
          (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * ψ ξ))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        change (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) *
          ((-ξ : ℝ) : ℂ)) * ψ (-ξ)) = _
        rw [map_mul, ← Complex.exp_conj, RCLike.star_def]
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_neg]
        congr 2
        ring
      rw [hstep]
      refine integral_congr_ae ?_
      filter_upwards [spectralAnalysisOp_interval_ae_conj_neg g] with ξ hξ
      have hψ : star (ψ (-ξ)) = ψ ξ := hξ
      rw [hψ]
      simp only [Complex.ofReal_neg]
      congr 2
      ring
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hG_sub (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) : G (t : ℂ) = 0 := by
    let y : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht⟩
    have happ := spectralAnalysisOp_apply_eq Subtype.val GaussianRKHSInterval
      kernel_gaussianRKHSInterval_one g (embedIcc y)
    have heq0 : (⟪gaussianSpectralFeature t, ψ⟫_ℂ).re = g (embedIcc y) := by
      simpa [U, ψ, embedIcc, y] using happ.symm
    rw [hG_im_zero t, hG_real_eval t, heq0, hg y, Complex.ofReal_zero]
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 4 : ℝ) : ℂ), G z = 0 := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨V, hV_open, hV_mem, hV_sub⟩ := hS
    have hV_pre : {t : ℝ | ((t : ℝ) : ℂ) ∈ V} ∈ 𝓝 (1 / 4 : ℝ) :=
      (Complex.continuous_ofReal.continuousAt).preimage_mem_nhds (hV_open.mem_nhds hV_mem)
    have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝 (1 / 4 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hinter : ({t : ℝ | ((t : ℝ) : ℂ) ∈ V} ∩ Set.Ioo (0 : ℝ) (1 / 2)) ∈
        𝓝[≠] (1 / 4 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hV_pre hIoo)
    have hinter' : ({t : ℝ | ((t : ℝ) : ℂ) ∈ V} ∩ Set.Ioo (0 : ℝ) (1 / 2) ∩
        {t : ℝ | t ≠ 1 / 4}) ∈ 𝓝[≠] (1 / 4 : ℝ) :=
      Filter.inter_mem hinter self_mem_nhdsWithin
    obtain ⟨t, ⟨⟨htV, htIoo⟩, ht_ne⟩⟩ := Filter.nonempty_of_mem hinter'
    refine ⟨(t : ℂ), hV_sub ⟨htV, ?_⟩, hG_sub t (Ioo_subset_Icc_self htIoo)⟩
    intro heq
    exact ht_ne (Complex.ofReal_injective (by simpa using heq))
  have hG_zero : EqOn G 0 Set.univ :=
    hG_entire.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ _) hfreq
  ext x
  rw [RKHS.coe_zero, Pi.zero_apply,
    spectralAnalysisOp_apply_eq Subtype.val GaussianRKHSInterval
      kernel_gaussianRKHSInterval_one g x, ← hG_real_eval x.1,
    hG_zero (Set.mem_univ _), Pi.zero_apply, Complex.zero_re]

/-- The restriction kernel `RKHS.pullbackKer GaussianRKHSInterval embedIcc` is trivial (`⊥`). -/
theorem pullbackKer_embedIcc_eq_bot :
    RKHS.pullbackKer GaussianRKHSInterval embedIcc = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  exact gaussianRKHSInterval_eq_zero_of_eq_zero_on_sub g (RKHS.mem_pullbackKer_iff.mp hg)

/-- The minimal-norm extension operator `M_W : W_Y →L[ℝ] W_X` from the Gaussian RKHS on `[0, 1/2]`
to the Gaussian RKHS on `[0, 2]`. -/
noncomputable def minimalNormExtensionOp :
    GaussianRKHSSubInterval →L[ℝ] GaussianRKHSInterval :=
  let K := RKHS.pullbackKer GaussianRKHSInterval embedIcc
  Kᗮ.subtypeL.comp K.quotientEquivOrthogonal.toContinuousLinearEquiv.toContinuousLinearMap

lemma minimalNormExtensionOp_mk (f : GaussianRKHSInterval) :
    minimalNormExtensionOp (Submodule.Quotient.mk f) =
      (RKHS.pullbackKer GaussianRKHSInterval embedIcc)ᗮ.starProjection f := by
  unfold minimalNormExtensionOp
  dsimp only
  let K := RKHS.pullbackKer GaussianRKHSInterval embedIcc
  set p := Kᗮ.starProjection f
  have hp : p ∈ Kᗮ := Kᗮ.starProjection_apply_mem f
  have hmk : (Submodule.Quotient.mk f : GaussianRKHSSubInterval) = Submodule.Quotient.mk p := by
    rw [Submodule.Quotient.eq]
    have hmem := Kᗮ.sub_starProjection_mem_orthogonal f
    rwa [Submodule.orthogonal_orthogonal] at hmem
  rw [hmk]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [K.quotientEquivOrthogonal_mk p hp]
  simp only [Submodule.coe_subtypeL, Submodule.coe_subtype]

/-- `minimalNormExtensionOp` extends every element of `GaussianRKHSSubInterval` along
`embedIcc`. -/
theorem minimalNormExtensionOp_apply_embedIcc (h : GaussianRKHSSubInterval)
    (y : Set.Icc (0 : ℝ) (1 / 2)) :
    (minimalNormExtensionOp h) (embedIcc y) = h y := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [minimalNormExtensionOp_mk, RKHS.pullbackSpace_mk_apply]
  exact RKHS.starProjection_pullbackKer_orthogonal_comp_eq embedIcc f y

/-- `minimalNormExtensionOp h` has minimal `GaussianRKHSInterval`-norm among all extensions of
`h`. -/
theorem norm_minimalNormExtensionOp_le (h : GaussianRKHSSubInterval)
    (g : GaussianRKHSInterval) (hg : ∀ y : Set.Icc (0 : ℝ) (1 / 2), g (embedIcc y) = h y) :
    ‖minimalNormExtensionOp h‖ ≤ ‖g‖ := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [minimalNormExtensionOp_mk]
  exact RKHS.norm_starProjection_pullbackKer_orthogonal_le
    (fun y ↦ by simpa [RKHS.pullbackSpace_mk_apply] using hg y)

/-- By analytic continuation uniqueness, `M_W (f|_{[0, 1/2]}) = f` in `GaussianRKHSInterval`. -/
theorem minimalNormExtensionOp_lagattaSubRKHS :
    minimalNormExtensionOp lagattaSubRKHS = lagattaFullRKHS := by
  rw [lagattaSubRKHS, minimalNormExtensionOp_mk, Submodule.starProjection_eq_self_iff,
    pullbackKer_embedIcc_eq_bot, Submodule.bot_orthogonal_eq_top]
  trivial

/-! ### 4. Exact supremum norms and counterexample to LaGatta (2013) -/

private lemma lagattaCounterexampleFun_nonneg (x : ℝ) : 0 ≤ lagattaCounterexampleFun x := by
  unfold lagattaCounterexampleFun
  positivity

private lemma lagattaCounterexampleFun_le_exp_neg_one (x : ℝ) :
    lagattaCounterexampleFun x ≤ Real.exp (-1) := by
  unfold lagattaCounterexampleFun
  have h1 : x ^ 2 ≤ Real.exp (x ^ 2 - 1) := by
    linarith [Real.add_one_le_exp (x ^ 2 - 1)]
  calc
    x ^ 2 * Real.exp (-x ^ 2)
        ≤ Real.exp (x ^ 2 - 1) * Real.exp (-x ^ 2) := by gcongr
    _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        ring_nf

private lemma lagattaCounterexampleFun_le_quarter_exp_neg_quarter {x : ℝ} (hx : x ^ 2 ≤ 1 / 4) :
    lagattaCounterexampleFun x ≤ Real.exp (-(1 / 4 : ℝ)) / 4 := by
  unfold lagattaCounterexampleFun
  have h1 : 4 * x ^ 2 ≤ Real.exp (x ^ 2 - 1 / 4) := by
    linarith [Real.add_one_le_exp (x ^ 2 - 1 / 4)]
  calc
    x ^ 2 * Real.exp (-x ^ 2)
        = (4 * x ^ 2) * (Real.exp (-x ^ 2) / 4) := by ring
    _ ≤ Real.exp (x ^ 2 - 1 / 4) * (Real.exp (-x ^ 2) / 4) := by gcongr
    _ = Real.exp (-(1 / 4 : ℝ)) / 4 := by
        rw [mul_div_assoc', ← Real.exp_add]
        ring_nf

/-- `‖f‖_{C([0,2])} = exp(-1)` for `f(x) = x^2 exp(-x^2)`. -/
theorem norm_lagattaFull_eq : ‖lagattaFull‖ = Real.exp (-1) := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (Real.exp_pos _).le]
    intro x
    simp only [lagattaFull, ContinuousMap.coe_mk,
      Real.norm_of_nonneg (lagattaCounterexampleFun_nonneg x.1)]
    exact lagattaCounterexampleFun_le_exp_neg_one x.1
  · let x₁ : Set.Icc (0 : ℝ) 2 := ⟨1, ⟨zero_le_one, one_le_two⟩⟩
    have hval : ‖lagattaFull x₁‖ = Real.exp (-1) := by
      simp [lagattaFull, x₁, lagattaCounterexampleFun, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← hval]
    exact ContinuousMap.norm_coe_le_norm lagattaFull x₁

/-- `‖f|_{[0,1/2]}‖_{C([0,1/2])} = exp(-1/4) / 4` for `f(x) = x^2 exp(-x^2)`. -/
theorem norm_lagattaSub_eq : ‖lagattaSub‖ = Real.exp (-(1 / 4 : ℝ)) / 4 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    simp only [lagattaSub, ContinuousMap.coe_mk,
      Real.norm_of_nonneg (lagattaCounterexampleFun_nonneg x.1)]
    have hxsq : x.1 ^ 2 ≤ 1 / 4 := by
      have : x.1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [x.2.1, x.2.2]
      linarith
    exact lagattaCounterexampleFun_le_quarter_exp_neg_quarter hxsq
  · let x₂ : Set.Icc (0 : ℝ) (1 / 2) := ⟨1 / 2, ⟨by norm_num, le_rfl⟩⟩
    have hval : ‖lagattaSub x₂‖ = Real.exp (-(1 / 4 : ℝ)) / 4 := by
      have hpos : 0 ≤ (1 / 2 : ℝ) ^ 2 * Real.exp (-((1 / 2 : ℝ) ^ 2)) := by positivity
      simp only [lagattaSub, x₂, ContinuousMap.coe_mk, lagattaCounterexampleFun,
        Real.norm_of_nonneg hpos]
      ring_nf
    rw [← hval]
    exact ContinuousMap.norm_coe_le_norm lagattaSub x₂

/-- `4 exp(-3/4) > 1`. -/
theorem four_mul_exp_neg_three_quarters_gt_one : 1 < 4 * Real.exp (-(3 / 4 : ℝ)) := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hpow : (3 / 4 : ℝ) ^ 3 ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h1 3
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

/-- **Counterexample to Theorem 2.4 & Corollary 2.5 in LaGatta (2013)**:
any bounded linear operator `M : C([0, 1/2]) →L[ℝ] C([0, 2])` mapping `f|_{[0, 1/2]}` to `f`
(in particular any continuous extension of the minimal-norm / conditional expectation operator
`M_W`) satisfies `‖M‖ ≥ 4 exp(-3/4) > 1`. -/
theorem lagatta_contraction_counterexample
    (M : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 2, ℝ))
    (hM : M lagattaSub = lagattaFull) :
    4 * Real.exp (-(3 / 4 : ℝ)) ≤ ‖M‖ ∧ 1 < ‖M‖ := by
  have hle : Real.exp (-1) ≤ ‖M‖ * (Real.exp (-(1 / 4 : ℝ)) / 4) := by
    rw [← norm_lagattaFull_eq, ← norm_lagattaSub_eq, ← hM]
    exact M.le_opNorm lagattaSub
  have hdiv : 4 * Real.exp (-(3 / 4 : ℝ)) ≤ ‖M‖ := by
    have hpos : 0 < Real.exp (-(1 / 4 : ℝ)) / 4 := by positivity
    have hratio : 4 * Real.exp (-(3 / 4 : ℝ)) * (Real.exp (-(1 / 4 : ℝ)) / 4) =
        Real.exp (-1) := by
      rw [mul_div_assoc', mul_assoc, ← Real.exp_add]
      ring_nf
    nlinarith
  exact ⟨hdiv, lt_of_lt_of_le four_mul_exp_neg_three_quarters_gt_one hdiv⟩

/-- **Minimal-norm extension form of the LaGatta counterexample**: any bounded linear operator
`M : C([0, 1/2]) →L[ℝ] C([0, 2])` that agrees with `minimalNormExtensionOp` on
`GaussianRKHSSubInterval` maps `lagattaSub` to `lagattaFull` and hence has norm
`‖M‖ ≥ 4 exp(-3/4) > 1`. -/
theorem lagatta_contraction_counterexample_of_extends_minimalNormExtensionOp
    (M : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 2, ℝ))
    (hExt : ∀ (g : GaussianRKHSSubInterval) (gC : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)),
      (∀ x, gC x = g x) → ∀ y, M gC y = (minimalNormExtensionOp g) y) :
    4 * Real.exp (-(3 / 4 : ℝ)) ≤ ‖M‖ ∧ 1 < ‖M‖ := by
  refine lagatta_contraction_counterexample M ?_
  ext y
  have heq := hExt lagattaSubRKHS lagattaSub (fun x ↦ (lagattaSubRKHS_apply x).symm) y
  rw [heq, minimalNormExtensionOp_lagattaSubRKHS, lagattaFullRKHS_apply]

end Papers.arxiv_2608_04853
