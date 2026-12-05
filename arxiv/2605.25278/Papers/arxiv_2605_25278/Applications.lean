module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2605_25278.CovarianceDiagonalization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Spectral Inversion, Covariance Kernels, `C²` Reflection, and Damped Fourier Transforms

Core analytic tools supporting Section 4 and Appendix D of `arXiv:2605.25278`:
1. **Wiener–Khinchin inverse Fourier transform and covariance positivity**:
   identifying `r(t) = (2π)⁻¹ ∫ S(ω) cos(ω t) dω` from `𝓕 r = S(2π·)`
   (`acf_eq_fourierInv_of_fourier`), establishing `IsCovarianceKernel (statKernel r)` from
   nonnegative integrable spectral densities (`isCovarianceKernel_statKernel_of_nonneg_psd`), and
   instantiating `IsStationaryCenteredGaussianProcess` on `gaussianProcessLaw`
   (`isStationaryCenteredGaussianProcess_gaussianProcessLaw`).
2. **`C²` reflection and local Geman integrability**:
   showing `t ↦ g |t|` is `C²` when `g` is `C²` with `deriv g 0 = 0` (`contDiff_two_comp_abs`),
   together with local Geman integrability for `C³` (`isGemanIntegrable_of_contDiff_three`) and
   reflected `C³` (`isGemanIntegrable_comp_abs`) autocorrelation functions.
3. **Explicit damped exponential Fourier transforms**:
   evaluating `𝓕 ((1 + a |·|) exp (-a |·|))` (`fourier_one_add_mul_abs_mul_exp_neg_mul_abs`) and
   `𝓕 (exp (-a |·|) (cos (d |·|) + c sin (d |·|)))` (`fourier_exp_neg_mul_abs_mul_cos_add_sin`).

## Main declarations

- `Papers.arxiv_2605_25278.acf_eq_fourierInv_of_fourier`
- `Papers.arxiv_2605_25278.isCovarianceKernel_statKernel_of_nonneg_psd`
- `Papers.arxiv_2605_25278.isStationaryCenteredGaussianProcess_gaussianProcessLaw`
- `Papers.arxiv_2605_25278.contDiff_two_comp_abs`
- `Papers.arxiv_2605_25278.isGemanIntegrable_of_contDiff_three`
- `Papers.arxiv_2605_25278.isGemanIntegrable_comp_abs`
- `Papers.arxiv_2605_25278.fourier_one_add_mul_abs_mul_exp_neg_mul_abs`
- `Papers.arxiv_2605_25278.fourier_exp_neg_mul_abs_mul_cos_add_sin`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `section:applications_upcrossing`, `eq:geman_condition`, `section:sdho_derivation`,
  `eq:acf_ift_sdho`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology Matrix FourierTransform ComplexOrder

namespace Papers.arxiv_2605_25278

/-! ### 1. Spectral Inversion, Covariance Kernels, `C²` Reflection, and Realizations -/

/-- **Wiener–Khinchin inverse Fourier transform identity**: if `r : ℝ → ℝ` is continuous and
integrable with Fourier transform `𝓕 (fun x ↦ (r x : ℂ)) ξ = (S (2 * π * ξ) : ℂ)` for an
integrable real power spectral density `S`, then `r` is the inverse Fourier integral of `S` in
angular-frequency normalization `(2 * π)⁻¹ ∫ S(ω) exp (i ω t) dω`. -/
theorem acf_eq_fourierInv_of_fourier {r S : ℝ → ℝ} (hr_cont : Continuous r)
    (hr_int : Integrable r) (hS_int : Integrable S)
    (hF : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (r x : ℂ)) ξ = (S (2 * Real.pi * ξ) : ℂ)) (t : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω : ℝ, (S ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) = (r t : ℂ) ∧
      r t = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, S ω * Real.cos (ω * t) := by
  let f : ℝ → ℂ := fun x ↦ (r x : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp hr_cont
  have hf_int : Integrable f := hr_int.ofReal
  have hFf_eq : 𝓕 f = fun ξ ↦ (S (2 * Real.pi * ξ) : ℂ) := funext hF
  have hFf_int : Integrable (𝓕 f) := by
    rw [hFf_eq]
    have hSc : Integrable (fun ω : ℝ ↦ (S ω : ℂ)) := hS_int.ofReal
    exact hSc.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) t
  rw [hFf_eq, Real.fourierInv_eq'] at hinv
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsub : ∫ ξ : ℝ,
      Complex.exp ((↑(2 * Real.pi * (inner ℝ ξ t : ℝ)) * Complex.I)) •
        (S (2 * Real.pi * ξ) : ℂ) =
      (2 * Real.pi)⁻¹ •
        ∫ ω : ℝ, (S ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    have hrew : (fun ξ : ℝ ↦
        Complex.exp ((↑(2 * Real.pi * (inner ℝ ξ t : ℝ)) * Complex.I)) •
          (S (2 * Real.pi * ξ) : ℂ)) =
        fun ξ : ℝ ↦
          (S (2 * Real.pi * ξ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (t : ℂ)) := by
      ext ξ
      rw [smul_eq_mul, mul_comm]
      congr 2
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    rw [hrew, Measure.integral_comp_mul_left
      (fun ω : ℝ ↦ (S ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      (2 * Real.pi), abs_inv, abs_of_pos h2pi_pos]
  rw [hsub, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at hinv
  refine ⟨hinv, ?_⟩
  have hre := congrArg Complex.re hinv
  have hint_prod : Integrable
      (fun ω : ℝ ↦ (S ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
    refine (hS_int.ofReal).mul_bdd (c := 1) (by fun_prop) (.of_forall fun ω ↦ ?_)
    have hex : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hex, Complex.norm_exp_ofReal_mul_I]
  have hre_int : (∫ ω : ℝ, (S ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re =
      ∫ ω : ℝ, S ω * Real.cos (ω * t) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_prod]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hex : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    change ((S ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re = S ω * Real.cos (ω * t)
    rw [hex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hdiv : ((2 * Real.pi : ℂ)⁻¹ *
      ∫ ω : ℝ, (S ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, S ω * Real.cos (ω * t) := by
    rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) from by push_cast; rfl,
      Complex.re_ofReal_mul, hre_int]
  change ((2 * Real.pi : ℂ)⁻¹ *
      ∫ ω : ℝ, (S ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re = r t at hre
  rw [hdiv] at hre
  exact hre.symm

/-- Any real function `r` admitting a nonnegative integrable spectral cosine representation
`r t = c * ∫ ω, S ω * cos (ω * t)` defines a valid covariance kernel `statKernel r`. -/
theorem isCovarianceKernel_statKernel_of_nonneg_psd {r S : ℝ → ℝ} (hS_nn : ∀ ω, 0 ≤ S ω)
    (hS_int : Integrable S) {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ t, r t = c * ∫ ω, S ω * Real.cos (ω * t)) :
    IsCovarianceKernel (statKernel r) := by
  rw [isCovarianceKernel_iff]
  intro I
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hr_even : ∀ t, r (-t) = r t := fun t ↦ by
    rw [hr (-t), hr t]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [mul_neg, Real.cos_neg]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, statKernel_apply]
    rw [← hr_even (j - i), neg_sub]
  · have hcos_int : ∀ x : ℝ, Integrable (fun ω ↦ S ω * Real.cos (ω * x)) := fun x ↦
      hS_int.mul_bdd (c := 1) (by fun_prop)
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsum_eq : star v ⬝ᵥ (Matrix.of fun i j : I ↦ statKernel r i j) *ᵥ v =
        c * ∫ ω : ℝ, S ω *
          ((∑ i : I, v i * Real.cos (ω * (i : ℝ))) ^ 2 +
            (∑ i : I, v i * Real.sin (ω * (i : ℝ))) ^ 2) := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply, statKernel_apply,
        hr, Finset.mul_sum]
      have hterm : ∀ i j : I,
          v i * ((c * ∫ ω, S ω * Real.cos (ω * ((j : ℝ) - (i : ℝ)))) * v j) =
          c * ∫ ω, v i * v j * S ω * Real.cos (ω * ((j : ℝ) - (i : ℝ))) := fun i j ↦ by
        rw [show (fun ω ↦ v i * v j * S ω * Real.cos (ω * ((j : ℝ) - (i : ℝ)))) =
            fun ω ↦ (v i * v j) * (S ω * Real.cos (ω * ((j : ℝ) - (i : ℝ)))) from
            funext fun ω ↦ by ring,
          integral_const_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hsub_int : ∀ i j : I,
          Integrable (fun ω ↦ v i * v j * S ω * Real.cos (ω * ((j : ℝ) - (i : ℝ)))) :=
        fun i j ↦ by
          simpa [mul_assoc] using (hcos_int ((j : ℝ) - (i : ℝ))).const_mul (v i * v j)
      have hinner_int : ∀ i : I,
          Integrable (fun ω ↦ ∑ j : I,
            v i * v j * S ω * Real.cos (ω * ((j : ℝ) - (i : ℝ)))) :=
        fun i ↦ integrable_finsetSum _ fun j _ ↦ hsub_int i j
      simp_rw [← integral_finsetSum _ fun j _ ↦ hsub_int _ j]
      rw [← integral_finsetSum _ fun i _ ↦ hinner_int i]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have htrig : ∀ i j : I,
          v i * v j * S ω * Real.cos (ω * ((j : ℝ) - (i : ℝ))) =
          S ω * ((v i * Real.cos (ω * (i : ℝ))) * (v j * Real.cos (ω * (j : ℝ))) +
            (v i * Real.sin (ω * (i : ℝ))) * (v j * Real.sin (ω * (j : ℝ)))) :=
        fun i j ↦ by
          rw [mul_sub, Real.cos_sub]; ring
      simp_rw [htrig, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    rw [hsum_eq]
    refine mul_nonneg hc (integral_nonneg fun ω ↦ mul_nonneg (hS_nn ω) (by positivity))

/-- Canonical stationary centered Gaussian process realization on `ℝ → ℝ` via
`ProbabilityTheory.gaussianProcessLaw`. -/
theorem isStationaryCenteredGaussianProcess_gaussianProcessLaw {r : ℝ → ℝ}
    (hK : IsCovarianceKernel (statKernel r)) :
    IsStationaryCenteredGaussianProcess (fun t (ω : ℝ → ℝ) ↦ ω t)
      (gaussianProcessLaw 0 (statKernel r) hK) r := by
  rw [isStationaryCenteredGaussianProcess_iff]
  let P := gaussianProcessLaw 0 (statKernel r) hK
  have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (statKernel r) hK
  refine ⟨hgp, fun t ↦ by simp, fun s t ↦ ?_⟩
  have hs_lp : MemLp (fun ω : ℝ → ℝ ↦ ω s) 2 P :=
    (hgp.hasGaussianLaw_eval s).memLp_two
  have hst_lp : MemLp (fun ω : ℝ → ℝ ↦ ω (s + t)) 2 P :=
    (hgp.hasGaussianLaw_eval (s + t)).memLp_two
  have hcov := covariance_eq_sub hs_lp hst_lp
  have hm1 : ∫ ω : ℝ → ℝ, ω s ∂P = 0 := by simp [P]
  have hm2 : ∫ ω : ℝ → ℝ, ω (s + t) ∂P = 0 := by simp [P]
  rw [hm1, hm2, mul_zero, sub_zero] at hcov
  have heq : ∫ ω : ℝ → ℝ, ω s * ω (s + t) ∂P =
      ∫ x : ℝ → ℝ, ((fun ω : ℝ → ℝ ↦ ω s) * fun ω : ℝ → ℝ ↦ ω (s + t)) x ∂P := rfl
  rw [heq, ← hcov]
  simp [P, statKernel_apply]

/-- If `g : ℝ → ℝ` is `C²` with `deriv g 0 = 0`, then `t ↦ g |t|` is `C²` on `ℝ` with `deriv`
vanishing at `0` and second derivative `t ↦ deriv^[2] g |t|`. -/
theorem contDiff_two_comp_abs {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hg0 : deriv g 0 = 0) :
    ContDiff ℝ 2 (fun t : ℝ ↦ g |t|) ∧
      (∀ t : ℝ, deriv (fun s : ℝ ↦ g |s|) t = if 0 ≤ t then deriv g t else -deriv g (-t)) ∧
      (∀ t : ℝ, deriv^[2] (fun s : ℝ ↦ g |s|) t = deriv^[2] g |t|) := by
  let f : ℝ → ℝ := fun t ↦ g |t|
  let df : ℝ → ℝ := fun t ↦ if 0 ≤ t then deriv g t else -deriv g (-t)
  have hg_cd1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg)).2.2
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg_diff : Differentiable ℝ (deriv g) := hg_cd1.differentiable one_ne_zero
  have hd2g_cont : Continuous (deriv^[2] g) := by
    simpa [iteratedDeriv_eq_iterate] using hg.continuous_iteratedDeriv' 2
  have hhas_f : ∀ t : ℝ, HasDerivAt f (df t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hfeq : f =ᶠ[𝓝 t] fun s ↦ g (-s) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp [f, abs_of_neg hs]
      have hd : HasDerivAt (fun s : ℝ ↦ g (-s)) (-deriv g (-t)) t :=
        ((hg_diff (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      rw [show df t = -deriv g (-t) from ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim]
      exact hd.congr_of_eventuallyEq hfeq
    · rw [show df 0 = 0 from by simp [df, hg0], hasDerivAt_iff_tendsto_slope]
      have hdg0 : Tendsto (fun y : ℝ ↦ (g y - g 0) / y) (𝓝[≠] 0) (𝓝 0) := by
        have hs := hasDerivAt_iff_tendsto_slope.mp
          (by simpa [hg0] using (hg_diff 0).hasDerivAt : HasDerivAt g 0 0)
        refine hs.congr' (eventually_nhdsWithin_of_forall fun y _ ↦ ?_)
        simp [slope_def_field]
      have hnorm0 : Tendsto (fun y : ℝ ↦ ‖(g y - g 0) / y‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hdg0.norm
      have habs_to : Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_nhdsWithin_of_forall fun s hs ↦ abs_ne_zero.mpr hs)
        have hc : Tendsto (abs : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (continuous_abs : Continuous (abs : ℝ → ℝ)).continuousAt (x := (0 : ℝ))
            |>.tendsto
        exact hc.mono_left nhdsWithin_le_nhds
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hnorm_eq : (fun s : ℝ ↦ ‖slope f 0 s‖) =ᶠ[𝓝[≠] 0]
          (fun s : ℝ ↦ ‖(g |s| - g 0) / |s|‖) := by
        filter_upwards [self_mem_nhdsWithin] with s _
        simp only [slope_def_field, f, abs_zero, sub_zero, Real.norm_eq_abs, abs_div, abs_abs]
      exact (hnorm0.comp habs_to).congr' hnorm_eq.symm
    · have hfeq : f =ᶠ[𝓝 t] g := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp [f, abs_of_pos hs]
      rw [show df t = deriv g t from ite_eq_left_iff.mpr fun h ↦ (h ht.le).elim]
      exact (hg_diff t).hasDerivAt.congr_of_eventuallyEq hfeq
  have hderiv_f : deriv f = df := funext fun t ↦ (hhas_f t).deriv
  have hhas_df : ∀ t : ℝ, HasDerivAt df (deriv^[2] g |t|) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hdeq : df =ᶠ[𝓝 t] fun s ↦ -deriv g (-s) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp [df, not_le.mpr hs]
      have hd : HasDerivAt (fun s : ℝ ↦ -deriv g (-s)) (deriv (deriv g) (-t)) t := by
        have hcomp : HasDerivAt (fun s : ℝ ↦ deriv g (-s)) (-deriv (deriv g) (-t)) t :=
          ((hdg_diff (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
        exact hcomp.neg.congr_deriv (by ring)
      rw [abs_of_neg ht]
      exact hd.congr_of_eventuallyEq hdeq
    · rw [abs_zero, hasDerivAt_iff_tendsto_slope]
      have hsplit : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := (nhdsLT_sup_nhdsGT (0 : ℝ)).symm
      rw [hsplit, tendsto_sup]
      have hgt : Tendsto (fun s : ℝ ↦ (deriv g s - deriv g 0) / s) (𝓝[>] 0)
          (𝓝 (deriv (deriv g) 0)) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp (hdg_diff 0).hasDerivAt).mono_left
          (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
        refine hs.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
        simp [slope_def_field]
      have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝[<] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Tendsto (fun x : ℝ ↦ -x) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa using (continuous_neg (G := ℝ)).continuousAt (x := (0 : ℝ)) |>.tendsto
          exact hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact neg_pos.mpr hs
      refine ⟨?_, ?_⟩
      · refine (hgt.comp hneg).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
        simp only [Function.comp_apply, slope_def_field, sub_zero, df, hg0]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
          ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hs h).elim)]
        ring
      · refine hgt.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [slope_def_field, df, hs.le, hg0]
    · have hdeq : df =ᶠ[𝓝 t] deriv g := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp [df, hs.le]
      rw [abs_of_pos ht]
      exact (hdg_diff t).hasDerivAt.congr_of_eventuallyEq hdeq
  have hd2_f : ∀ t : ℝ, deriv^[2] f t = deriv^[2] g |t| := fun t ↦ by
    change deriv (deriv f) t = _
    rw [hderiv_f]
    exact (hhas_df t).deriv
  have hf_cd2 : ContDiff ℝ 2 f := by
    have hsucc := contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := f)
    have h1 : ContDiff ℝ 1 (deriv f) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨by rw [hderiv_f]; exact fun t ↦ (hhas_df t).differentiableAt, ?_⟩
      have heq : deriv (deriv f) = fun t ↦ deriv^[2] g |t| := funext hd2_f
      rw [heq]
      exact hd2g_cont.comp continuous_abs
    exact hsucc.mpr ⟨fun t ↦ (hhas_f t).differentiableAt, by simp, h1⟩
  exact ⟨hf_cd2, fun t ↦ (hhas_f t).deriv, hd2_f⟩

/-- Any `C³` function satisfies the local Geman integrability condition on `(0, T]` for `T > 0`. -/
theorem isGemanIntegrable_of_contDiff_three {g : ℝ → ℝ} (hg3 : ContDiff ℝ 3 g) {T : ℝ}
    (hT : 0 < T) : IsGemanIntegrable g T := by
  rw [isGemanIntegrable_iff]
  have hd2_cd1 : ContDiff ℝ 1 (deriv^[2] g) := hg3.iterate_deriv' 1 2
  have hd2_diff : Differentiable ℝ (deriv^[2] g) := hd2_cd1.differentiable one_ne_zero
  have hd3_cont : Continuous (deriv (deriv^[2] g)) :=
    (contDiff_one_iff_deriv.mp hd2_cd1).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv (deriv^[2] g)) hd3_cont.continuousOn (s := Set.Icc 0 T)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (deriv^[2] g t - deriv^[2] g 0) / t)
      (volume.restrict (Set.Ioc 0 T)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
    exact ((hd2_diff.continuous.sub continuous_const).continuousAt.div
      continuousAt_id ht.1.ne').continuousWithinAt
  refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun x _ ↦ hd2_diff x)
    (fun x hx ↦ hM x hx) (convex_Icc 0 T) ⟨le_rfl, hT.le⟩ ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos ht.1] at hmv
  exact (div_le_iff₀ ht.1).mpr hmv

/-- Any function `t ↦ g |t|` with `g : ℝ → ℝ` `C³` and `deriv g 0 = 0` satisfies the local Geman
integrability condition on `(0, T]` for `T > 0`. -/
theorem isGemanIntegrable_comp_abs {g : ℝ → ℝ} (hg3 : ContDiff ℝ 3 g) (hg0 : deriv g 0 = 0)
    {T : ℝ} (hT : 0 < T) : IsGemanIntegrable (fun t : ℝ ↦ g |t|) T := by
  obtain ⟨_, _, hd2_eq⟩ := contDiff_two_comp_abs (hg3.of_le (by norm_num)) hg0
  rw [isGemanIntegrable_iff]
  refine ((isGemanIntegrable_iff g T).mp (isGemanIntegrable_of_contDiff_three hg3 hT)).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioc
  rw [hd2_eq t, hd2_eq 0, abs_zero, abs_of_pos ht.1]

/-- Exponential-linear right-half-line integral `∫_{0}^{∞} x exp(z x) dx = 1 / z ^ 2` for
`Re z < 0`. -/
private lemma integral_mul_exp_mul_complex_Ioi {z : ℂ} (hz : z.re < 0) :
    ∫ x : ℝ in Set.Ioi 0, (x : ℂ) * Complex.exp (z * (x : ℂ)) = 1 / z ^ 2 := by
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hint_real : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(-z.re * x))) (Set.Ioi 0) := by
    simpa [pow_one] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (neg_pos.mpr hz)
  have hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * Complex.exp (z * (x : ℂ))) (Set.Ioi 0) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← hasFiniteIntegral_norm_iff]
    refine hint_real.hasFiniteIntegral.congr' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      abs_of_pos hx, neg_mul, neg_neg, abs_of_pos (Real.exp_pos _)]
  let F : ℝ → ℂ := fun x ↦ ((z * (x : ℂ) - 1) / z ^ 2) * Complex.exp (z * (x : ℂ))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((x : ℂ) * Complex.exp (z * (x : ℂ))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) z x := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul z
    have hpre : HasDerivAt (fun t : ℝ ↦ (z * (t : ℂ) - 1) / z ^ 2) (z / z ^ 2) x :=
      (hlin.sub_const 1).div_const (z ^ 2)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (z * (t : ℂ)))
        (Complex.exp (z * (x : ℂ)) * z) x := hlin.cexp
    convert hpre.mul hexp using 1
    field_simp [hz_ne]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun x : ℝ ↦ ((‖z‖ * x + 1) / ‖z‖ ^ 2) * Real.exp (-(-z.re) * x))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (‖z‖ / ‖z‖ ^ 2) * (x ^ (1 : ℝ) * Real.exp (-(-z.re) * x)))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-z.re) (neg_pos.mpr hz)
          |>.const_mul (‖z‖ / ‖z‖ ^ 2))
      have h2 : Tendsto (fun x : ℝ ↦ (‖z‖ ^ 2)⁻¹ * Real.exp (-(-z.re) * x))
          atTop (𝓝 0) := by
        have he := Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr (neg_pos.mpr hz)))
        simpa using he.const_mul (‖z‖ ^ 2)⁻¹
      have h12 : Tendsto (fun x : ℝ ↦
          (‖z‖ / ‖z‖ ^ 2) * (x ^ (1 : ℝ) * Real.exp (-(-z.re) * x)) +
            (‖z‖ ^ 2)⁻¹ * Real.exp (-(-z.re) * x)) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine h12.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x _
      simp only [Real.rpow_one]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    dsimp only [F]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_neg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    gcongr
    calc ‖z * (x : ℂ) - 1‖ ≤ ‖z * (x : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ * x + 1 := by simp [abs_of_pos hx]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, Complex.ofReal_zero, mul_zero, zero_sub, Complex.exp_zero, mul_one,
    neg_div, neg_neg] at hftc
  simpa [one_div] using hftc

/-- Fourier transform of `(1 + a * |x|) * exp (-a * |x|)` for `0 < a`. -/
theorem fourier_one_add_mul_abs_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((1 + a * |x|) * Real.exp (-a * |x|) : ℂ)) ξ =
      ((4 * a ^ 3 / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ 2 : ℝ) : ℂ) := by
  let b : ℝ := -(2 * Real.pi * ξ)
  have hint_exp : Integrable
      (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ)) :=
    TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs ha b
  have hint_xexp : Integrable
      (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) *
        ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ)) := by
    have hdom : Integrable (fun x : ℝ ↦ (2 / a) * Real.exp (-((a / 2) * |x|))) :=
      (TauCeti.integrable_exp_neg_mul_abs (half_pos ha)).const_mul (2 / a)
    refine hdom.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    have hex : (b : ℂ) * x * Complex.I = ((b * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hlin : (a / 2) * |x| ≤ Real.exp ((a / 2) * |x|) := by
      linarith [Real.add_one_le_exp ((a / 2) * |x|)]
    have hbd : |x| * Real.exp (-(a * |x|)) ≤ (2 / a) * Real.exp (-((a / 2) * |x|)) := by
      have h1 : |x| ≤ (2 / a) * Real.exp ((a / 2) * |x|) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
      calc |x| * Real.exp (-(a * |x|))
          ≤ ((2 / a) * Real.exp ((a / 2) * |x|)) * Real.exp (-(a * |x|)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (2 / a) * (Real.exp ((a / 2) * |x|) * Real.exp (-(a * |x|))) := by ring
        _ = (2 / a) * Real.exp (-((a / 2) * |x|)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hex_norm : ‖Complex.exp ((b : ℂ) * x * Complex.I) *
        ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ)‖ = |x| * Real.exp (-(a * |x|)) := by
      rw [norm_mul, hex, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg x) (Real.exp_pos _).le)]
    rw [hex_norm]
    exact hbd
  have hval_xexp :
      ∫ x : ℝ, Complex.exp ((b : ℂ) * x * Complex.I) *
        ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ) =
      ((2 * (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint_xexp.integrableOn
      hint_xexp.integrableOn]
    have hpos : ∫ x : ℝ in Set.Ioi 0, Complex.exp ((b : ℂ) * x * Complex.I) *
        ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ) =
        1 / (-(a : ℂ) + (b : ℂ) * Complex.I) ^ 2 := by
      have hcongr : Set.EqOn
          (fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) *
            ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ))
          (fun x : ℝ ↦ (x : ℂ) * Complex.exp ((-(a : ℂ) + (b : ℂ) * Complex.I) * (x : ℂ)))
          (Set.Ioi 0) := fun x hx ↦ by
        dsimp only
        have hxp : 0 < x := Set.mem_Ioi.mp hx
        rw [Complex.ofReal_mul, abs_of_pos hxp, ← mul_assoc,
          mul_comm (Complex.exp _) (x : ℂ), mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact integral_mul_exp_mul_complex_Ioi (by
        rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        linarith)
    have hneg : ∫ x : ℝ in Set.Iic 0, Complex.exp ((b : ℂ) * x * Complex.I) *
        ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ) =
        1 / (-(a : ℂ) - (b : ℂ) * Complex.I) ^ 2 := by
      have hsub : ∫ x : ℝ in Set.Iic 0, Complex.exp ((b : ℂ) * x * Complex.I) *
          ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ) =
          ∫ x : ℝ in Set.Ioi 0, Complex.exp ((b : ℂ) * ((-x : ℝ) : ℂ) * Complex.I) *
            ((|-x| * Real.exp (-(a * |-x|)) : ℝ) : ℂ) := by
        simpa using (integral_comp_neg_Ioi (c := (0 : ℝ))
          (f := fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) *
            ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ))).symm
      rw [hsub]
      have hcongr : Set.EqOn
          (fun x : ℝ ↦ Complex.exp ((b : ℂ) * ((-x : ℝ) : ℂ) * Complex.I) *
            ((|-x| * Real.exp (-(a * |-x|)) : ℝ) : ℂ))
          (fun x : ℝ ↦ (x : ℂ) * Complex.exp ((-(a : ℂ) - (b : ℂ) * Complex.I) * (x : ℂ)))
          (Set.Ioi 0) := fun x hx ↦ by
        dsimp only
        have hxp : 0 < x := Set.mem_Ioi.mp hx
        rw [abs_neg, abs_of_pos hxp, Complex.ofReal_mul, ← mul_assoc,
          mul_comm (Complex.exp _) (x : ℂ), mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact integral_mul_exp_mul_complex_Ioi (by
        rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        linarith)
    rw [hneg, hpos]
    have hne1 : -(a : ℂ) - (b : ℂ) * Complex.I ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h
      simp at hr
      linarith
    have hne2 : -(a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h
      simp at hr
      linarith
    have huv : (-(a : ℂ) - (b : ℂ) * Complex.I) * (-(a : ℂ) + (b : ℂ) * Complex.I) =
        (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    have hv2_add_u2 : (-(a : ℂ) + (b : ℂ) * Complex.I) ^ 2 +
        (-(a : ℂ) - (b : ℂ) * Complex.I) ^ 2 = 2 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [div_add_div _ _ (pow_ne_zero 2 hne1) (pow_ne_zero 2 hne2), one_mul, mul_one,
      ← mul_pow, huv, hv2_add_u2, Complex.ofReal_div]
    push_cast; rfl
  rw [Real.fourier_eq']
  have hsplit : (fun x : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * (inner ℝ x ξ : ℝ)) * Complex.I)) •
      ((1 + a * |x|) * Real.exp (-a * |x|) : ℂ)) =
      fun x : ℝ ↦ Complex.exp ((b : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ) +
        (a : ℂ) * (Complex.exp ((b : ℂ) * x * Complex.I) *
          ((|x| * Real.exp (-(a * |x|)) : ℝ) : ℂ)) := by
    ext x
    rw [smul_eq_mul]
    simp only [RCLike.inner_apply, conj_trivial, b]
    push_cast
    ring_nf
  rw [hsplit, integral_add hint_exp (hint_xexp.const_mul (a : ℂ)), integral_const_mul,
    TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs ha b, hval_xexp]
  have hden : (a : ℝ) ^ 2 + b ^ 2 ≠ 0 := by positivity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  dsimp only [b]
  field_simp [hden]
  ring

private lemma integral_exp_mul_complex_Ioi {z : ℂ} (hz : z.re < 0) :
    ∫ x : ℝ in Set.Ioi 0, Complex.exp (z * (x : ℂ)) = -1 / z := by
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hint_real : IntegrableOn (fun x : ℝ ↦ Real.exp (-(-z.re * x))) (Set.Ioi 0) := by
    simpa [pow_zero, one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (neg_pos.mpr hz)
  have hint : IntegrableOn (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) (Set.Ioi 0) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← hasFiniteIntegral_norm_iff]
    refine hint_real.hasFiniteIntegral.congr' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, neg_mul, neg_neg]
  let F : ℝ → ℂ := fun x ↦ (1 / z) * Complex.exp (z * (x : ℂ))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (z * (x : ℂ))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) z x := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul z
    convert hlin.cexp.const_mul (1 / z) using 1
    field_simp [hz_ne]
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun x : ℝ ↦ (1 / ‖z‖) * Real.exp (-(-z.re) * x)) atTop (𝓝 0) := by
      have he := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr (neg_pos.mpr hz)))
      simpa using he.const_mul (1 / ‖z‖)
    refine h0.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x _
    dsimp only [F]
    rw [norm_mul, norm_div, norm_one, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_neg]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at hftc
  simpa [neg_div] using hftc

/-- Fourier transform of `t ↦ exp (-a * |t|) * (cos (d * |t|) + c * sin (d * |t|))` for
`0 < a`. -/
theorem fourier_exp_neg_mul_abs_mul_cos_add_sin {a d c : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦
        (Real.exp (-a * |t|) * (Real.cos (d * |t|) + c * Real.sin (d * |t|)) : ℂ)) ξ =
      (((2 * (a + c * d) * (a ^ 2 + d ^ 2) + 2 * (a - c * d) * (2 * Real.pi * ξ) ^ 2) /
        ((a ^ 2 + d ^ 2 - (2 * Real.pi * ξ) ^ 2) ^ 2 +
          4 * a ^ 2 * (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
  let b : ℝ := -(2 * Real.pi * ξ)
  let g : ℝ → ℂ := fun t ↦
    Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I) *
      ((Real.exp (-a * |t|) * (Real.cos (d * |t|) + c * Real.sin (d * |t|)) : ℝ) : ℂ)
  have hg_int : Integrable g := by
    have hdom : Integrable (fun t : ℝ ↦ (1 + |c|) * Real.exp (-(a * |t|))) :=
      (TauCeti.integrable_exp_neg_mul_abs ha).const_mul (1 + |c|)
    refine hdom.mono' (by fun_prop) (.of_forall fun t ↦ ?_)
    have hex : (b : ℂ) * (t : ℂ) * Complex.I = ((b * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have htrig : |Real.cos (d * |t|) + c * Real.sin (d * |t|)| ≤ 1 + |c| :=
      (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _)
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_sin_le_one _)))
    dsimp only [g]
    rw [norm_mul, hex, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (1 + |c|), neg_mul]
    exact mul_le_mul_of_nonneg_left htrig (Real.exp_pos _).le
  have hcos_sin_exp : ∀ x : ℝ,
      ((Real.cos (d * x) + c * Real.sin (d * x) : ℝ) : ℂ) =
        ((1 - (c : ℂ) * Complex.I) * Complex.exp ((d : ℂ) * (x : ℂ) * Complex.I) +
          (1 + (c : ℂ) * Complex.I) * Complex.exp (-(d : ℂ) * (x : ℂ) * Complex.I)) / 2 := by
    intro x
    have h1 : Complex.exp ((d : ℂ) * (x : ℂ) * Complex.I) =
        (Real.cos (d * x) : ℂ) + (Real.sin (d * x) : ℂ) * Complex.I := by
      rw [show (d : ℂ) * (x : ℂ) * Complex.I = ((d * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
    have h2 : Complex.exp (-(d : ℂ) * (x : ℂ) * Complex.I) =
        (Real.cos (d * x) : ℂ) - (Real.sin (d * x) : ℂ) * Complex.I := by
      rw [show -(d : ℂ) * (x : ℂ) * Complex.I = ((-(d * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1, h2]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  let z1 : ℂ := -(a : ℂ) + (d + b : ℝ) * Complex.I
  let z2 : ℂ := -(a : ℂ) + (-d + b : ℝ) * Complex.I
  let z3 : ℂ := -(a : ℂ) + (d - b : ℝ) * Complex.I
  let z4 : ℂ := -(a : ℂ) + (-d - b : ℝ) * Complex.I
  have hre_neg : ∀ r : ℝ, (-(a : ℂ) + (r : ℂ) * Complex.I).re < 0 := fun r ↦ by
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  have hbranch : ∀ sign_b : ℝ,
      (∫ x : ℝ in Set.Ioi 0,
          Complex.exp ((sign_b * b : ℂ) * (x : ℂ) * Complex.I) *
            ((Real.exp (-a * x) * (Real.cos (d * x) + c * Real.sin (d * x)) : ℝ) : ℂ)) =
        (((1 - (c : ℂ) * Complex.I) / 2) *
            (-1 / (-(a : ℂ) + ((d + sign_b * b : ℝ) : ℂ) * Complex.I)) +
          ((1 + (c : ℂ) * Complex.I) / 2) *
            (-1 / (-(a : ℂ) + ((-d + sign_b * b : ℝ) : ℂ) * Complex.I))) := by
    intro sb
    let f1 : ℝ → ℂ := fun x ↦
      ((1 - (c : ℂ) * Complex.I) / 2) *
        Complex.exp ((-(a : ℂ) + ((d + sb * b : ℝ) : ℂ) * Complex.I) * (x : ℂ))
    let f2 : ℝ → ℂ := fun x ↦
      ((1 + (c : ℂ) * Complex.I) / 2) *
        Complex.exp ((-(a : ℂ) + ((-d + sb * b : ℝ) : ℂ) * Complex.I) * (x : ℂ))
    have hint1 : IntegrableOn f1 (Set.Ioi 0) := by
      have hi : IntegrableOn (fun x : ℝ ↦
          Complex.exp ((-(a : ℂ) + ((d + sb * b : ℝ) : ℂ) * Complex.I) * (x : ℂ))) (Set.Ioi 0) :=
        ⟨by fun_prop, by
          rw [← hasFiniteIntegral_norm_iff]
          have hr := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 ha).hasFiniteIntegral
          refine hr.congr' ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          simp only [Complex.norm_exp, Complex.mul_re, Complex.add_re, Complex.neg_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, sub_zero, mul_one, add_zero, pow_zero, one_mul, neg_mul]⟩
      exact hi.const_mul _
    have hint2 : IntegrableOn f2 (Set.Ioi 0) := by
      have hi : IntegrableOn (fun x : ℝ ↦
          Complex.exp ((-(a : ℂ) + ((-d + sb * b : ℝ) : ℂ) * Complex.I) * (x : ℂ))) (Set.Ioi 0) :=
        ⟨by fun_prop, by
          rw [← hasFiniteIntegral_norm_iff]
          have hr := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 ha).hasFiniteIntegral
          refine hr.congr' ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          simp only [Complex.norm_exp, Complex.mul_re, Complex.add_re, Complex.neg_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, sub_zero, mul_one, add_zero, pow_zero, one_mul, neg_mul]⟩
      exact hi.const_mul _
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ Complex.exp ((sb * b : ℂ) * (x : ℂ) * Complex.I) *
          ((Real.exp (-a * x) * (Real.cos (d * x) + c * Real.sin (d * x)) : ℝ) : ℂ))
        (fun x : ℝ ↦ f1 x + f2 x) (Set.Ioi 0) := fun x _ ↦ by
      dsimp only [f1, f2]
      rw [Complex.ofReal_mul, hcos_sin_exp x, Complex.ofReal_exp]
      have harg1 : (-(a : ℂ) + ((d + sb * b : ℝ) : ℂ) * Complex.I) * (x : ℂ) =
          ((-a * x : ℝ) : ℂ) + (d : ℂ) * (x : ℂ) * Complex.I +
            (sb * b : ℂ) * (x : ℂ) * Complex.I := by
        push_cast; ring
      have harg2 : (-(a : ℂ) + ((-d + sb * b : ℝ) : ℂ) * Complex.I) * (x : ℂ) =
          ((-a * x : ℝ) : ℂ) + -(d : ℂ) * (x : ℂ) * Complex.I +
            (sb * b : ℂ) * (x : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg1, harg2, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add hint1 hint2]
    dsimp only [f1, f2]
    rw [integral_const_mul, integral_const_mul,
      integral_exp_mul_complex_Ioi (hre_neg (d + sb * b)),
      integral_exp_mul_complex_Ioi (hre_neg (-d + sb * b))]
  have hpos : ∫ x : ℝ in Set.Ioi 0, g x =
      ((1 - (c : ℂ) * Complex.I) / 2) * (-1 / z1) +
        ((1 + (c : ℂ) * Complex.I) / 2) * (-1 / z2) := by
    have hcongr : Set.EqOn g (fun x : ℝ ↦ Complex.exp (((1 : ℝ) * b : ℂ) * (x : ℂ) * Complex.I) *
        ((Real.exp (-a * x) * (Real.cos (d * x) + c * Real.sin (d * x)) : ℝ) : ℂ))
        (Set.Ioi 0) := fun x hx ↦ by
      dsimp only [g]
      rw [abs_of_pos (Set.mem_Ioi.mp hx), Complex.ofReal_one, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    simpa [z1, z2] using hbranch 1
  have hneg : ∫ x : ℝ in Set.Iic 0, g x =
      ((1 - (c : ℂ) * Complex.I) / 2) * (-1 / z3) +
        ((1 + (c : ℂ) * Complex.I) / 2) * (-1 / z4) := by
    have hsub : ∫ x : ℝ in Set.Iic 0, g x = ∫ x : ℝ in Set.Ioi 0, g (-x) := by
      simp [neg_zero]
    rw [hsub]
    have hcongr : Set.EqOn (fun x ↦ g (-x))
        (fun x : ℝ ↦ Complex.exp (((-1 : ℝ) * b : ℂ) * (x : ℂ) * Complex.I) *
          ((Real.exp (-a * x) * (Real.cos (d * x) + c * Real.sin (d * x)) : ℝ) : ℂ))
        (Set.Ioi 0) := fun x hx ↦ by
      dsimp only [g]
      rw [abs_neg, abs_of_pos (Set.mem_Ioi.mp hx)]
      congr 2; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    simpa [z3, z4, sub_eq_add_neg] using hbranch (-1)
  rw [Real.fourier_eq']
  have hfg : (fun t : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * (inner ℝ t ξ : ℝ)) * Complex.I)) •
      (↑(Real.exp (-a * |t|)) * (↑(Real.cos (d * |t|)) + ↑c * ↑(sin (d * |t|))) : ℂ)) =
      g := by
    ext t
    rw [smul_eq_mul]
    simp only [g, b, RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [hfg, ← intervalIntegral.integral_Iic_add_Ioi hg_int.integrableOn hg_int.integrableOn,
    hneg, hpos]
  have hz1 : z1 ≠ 0 := fun h ↦ absurd (congrArg Complex.re h) (hre_neg (d + b)).ne
  have hz2 : z2 ≠ 0 := fun h ↦ absurd (congrArg Complex.re h) (hre_neg (-d + b)).ne
  have hz3 : z3 ≠ 0 := fun h ↦ absurd (congrArg Complex.re h) (hre_neg (d - b)).ne
  have hz4 : z4 ≠ 0 := fun h ↦ absurd (congrArg Complex.re h) (hre_neg (-d - b)).ne
  have hden_real : (a ^ 2 + d ^ 2 - (2 * Real.pi * ξ) ^ 2) ^ 2 +
      4 * a ^ 2 * (2 * Real.pi * ξ) ^ 2 ≠ 0 := by
    intro h0
    have ha2 : 4 * a ^ 2 * (2 * Real.pi * ξ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a ^ 2 + d ^ 2 - (2 * Real.pi * ξ) ^ 2)]
    have hxi0 : (2 * Real.pi * ξ) = 0 := by
      have : (4 * a ^ 2) ≠ 0 := by positivity
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ha2).resolve_left this)
    rw [hxi0] at h0
    have : 0 < (a ^ 2 + d ^ 2) ^ 2 := by positivity
    nlinarith
  let p1 : ℂ := ((a ^ 2 + (d + b) ^ 2 : ℝ) : ℂ)
  let p2 : ℂ := ((a ^ 2 + (d - b) ^ 2 : ℝ) : ℂ)
  have hp1 : p1 ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp2 : p2 ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hz14 : z1 * z4 = p1 := by
    dsimp only [z1, z4, p1]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hz23 : z2 * z3 = p2 := by
    dsimp only [z2, z3, p2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hz1_inv : (-1 : ℂ) / z1 = -z4 / p1 := by
    rw [div_eq_div_iff hz1 hp1]; calc (-1 : ℂ) * p1 = -1 * (z1 * z4) := by rw [hz14]
      _ = -z4 * z1 := by ring
  have hz4_inv : (-1 : ℂ) / z4 = -z1 / p1 := by
    rw [div_eq_div_iff hz4 hp1]; calc (-1 : ℂ) * p1 = -1 * (z1 * z4) := by rw [hz14]
      _ = -z1 * z4 := by ring
  have hz2_inv : (-1 : ℂ) / z2 = -z3 / p2 := by
    rw [div_eq_div_iff hz2 hp2]; calc (-1 : ℂ) * p2 = -1 * (z2 * z3) := by rw [hz23]
      _ = -z3 * z2 := by ring
  have hz3_inv : (-1 : ℂ) / z3 = -z2 / p2 := by
    rw [div_eq_div_iff hz3 hp2]; calc (-1 : ℂ) * p2 = -1 * (z2 * z3) := by rw [hz23]
      _ = -z2 * z3 := by ring
  have hp12 : p1 * p2 = (((a ^ 2 + d ^ 2 - (2 * Real.pi * ξ) ^ 2) ^ 2 +
      4 * a ^ 2 * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
    dsimp only [p1, p2, b]; push_cast; ring
  rw [hz1_inv, hz2_inv, hz3_inv, hz4_inv, Complex.ofReal_div, ← hp12]
  field_simp [hp1, hp2]
  dsimp only [z1, z2, z3, z4, p1, p2, b]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end Papers.arxiv_2605_25278
