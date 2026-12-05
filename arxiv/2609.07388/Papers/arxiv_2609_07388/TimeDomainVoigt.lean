module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2609_07388.Formulations

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Time-Domain Harmonic Reduction and Abbreviated Voigt Operators

Causal memory-kernel time-to-frequency reduction of the dynamic viscoelastic Biot equations and
three-dimensional Auld–Voigt subscript differential and plane-wave symbol identities under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2609_07388.timeHarmonic`, `hasDerivAt_timeHarmonic`, `deriv_timeHarmonic`,
  `hasDerivAt_deriv_timeHarmonic`, `deriv_deriv_timeHarmonic`, `causalKernelFourier`,
  `integrableOn_causalConvolution_timeHarmonic`, `integral_causalConvolution_timeHarmonic`,
  `causalKernelFourier_neg_eq_star`.
- `Papers.arxiv_2609_07388.timeDomainViscoelasticStress`, `SatisfiesTimeDomainBiot`,
  `satisfiesTimeDomainBiot_timeHarmonic_iff`.
- `Papers.arxiv_2609_07388.voigtIndex`, `voigtWaveMatrix`, `voigtDivWaveMatrix`,
  `tensorToVoigtStrain`, `voigtStressToTensor`, `voigtToFourthOrder`, `voigtStrainOp`,
  `voigtDivOp`, `voigtStrainOp_eq_tensorToVoigtStrain`, `voigtDivOp_eq_spatialTensorDiv`,
  `strongBlockA11_voigt_eq`, `strongBlockA12_voigt_eq`, `strongBlockA21_voigt_eq`,
  `strongBlockA22_voigt_eq`.
- `Papers.arxiv_2609_07388.planeWave`, `spatialPartial_planeWave`,
  `voigtStrainOp_planeWave`, `voigtDivOp_planeWave`, `strongBlockA11_voigt_planeWave`,
  `strongBlockA12_voigt_planeWave`, `strongBlockA21_voigt_planeWave`,
  `strongBlockA22_voigt_planeWave`.
- `Papers.arxiv_2609_07388.rickerWavelet`, `rickerWavelet_peak`, `rickerWavelet_le_one`,
  `rickerWavelet_symm`, `jkdDynamicPermeability`, `jkdDynamicPermeability_denom_re_ge_one`,
  `jkdDynamicPermeability_denom_ne_zero`, `jkdDynamicPermeability_zero`,
  `jkdDynamicPermeability_neg`, `jkdDynamicPermeability_re_pos`,
  `jkdDynamicPermeability_im_pos`, `jkdDynamicPermeability_inv_quadratic`,
  `jkdDynamicPermeability_tendsto_zero`, `jkdDynamicPermeability_tendsto_highFreq`.

## Source correspondence
- `SplittingarXivV2.tex` (`arXiv:2609.07388`), Section 5 (`eq: ricker`,
  `eq: JKD dynamic permeability`, lines 1130–1139), Appendix A (`app:time_domain`,
  lines 1524–1645), and Appendix E (`sec: psm`, lines 2255–2356, 2393).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2609_07388
open MeasureTheory Set
open scoped BigOperators ComplexConjugate

local notation "Pt" d:max => EuclideanSpace ℝ (Fin d)
local notation "Scal" d:max => EuclideanSpace ℝ (Fin d) → ℂ
local notation "Vec" d:max => EuclideanSpace ℝ (Fin d) → Fin d → ℂ
local notation "Mat" d:max => Matrix (Fin d) (Fin d) ℂ
local notation "ebasis" j:max => EuclideanSpace.single j (1 : ℝ)
local notation "iω" ω:max => Complex.I * (ω : ℂ)

/-! ### Time-Domain Harmonic Reduction and Causal Memory Kernels -/
/-- Time-harmonic field $a(x) e^{i\omega t}$ with complex spatial amplitude $a$. -/
noncomputable def timeHarmonic {α : Type*} (ω : ℝ) (a : α → ℂ) (x : α) (t : ℝ) : ℂ :=
  a x * Complex.exp (iω ω * (t : ℂ))
theorem timeHarmonic_def {α : Type*} (ω : ℝ) (a : α → ℂ) :
    timeHarmonic ω a = fun x (t : ℝ) ↦ a x * Complex.exp (iω ω * (t : ℂ)) := by rfl
@[simp] theorem timeHarmonic_apply {α : Type*} (ω : ℝ) (a : α → ℂ) (x t) :
    timeHarmonic ω a x t = a x * Complex.exp (iω ω * (t : ℂ)) := by rfl
/-- Exact `HasDerivAt` identity $\partial_t (a(x)e^{i\omega t}) = i\omega\,a(x)e^{i\omega t}$. -/
theorem hasDerivAt_timeHarmonic {α : Type*} (ω : ℝ) (a : α → ℂ) (x : α) (t : ℝ) :
    HasDerivAt (timeHarmonic ω a x) (iω ω * timeHarmonic ω a x t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ iω ω * (s : ℂ)) (iω ω * (Complex.ofRealCLM 1)) t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul (iω ω)
  have hexp := ((Complex.hasDerivAt_exp _).comp t hlin).const_mul (a x)
  have hfun : (fun s : ℝ ↦ a x * Complex.exp (iω ω * (s : ℂ))) = timeHarmonic ω a x := by rfl
  dsimp only [Function.comp_def] at hexp; rw [hfun] at hexp; convert hexp using 1
  simp only [timeHarmonic_apply, Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
/-- First time derivative of `timeHarmonic`. -/
theorem deriv_timeHarmonic {α : Type*} (ω : ℝ) (a : α → ℂ) (x : α) (t : ℝ) :
    deriv (timeHarmonic ω a x) t = iω ω * timeHarmonic ω a x t :=
  (hasDerivAt_timeHarmonic ω a x t).deriv
/-- Exact `HasDerivAt` identity for the second time derivative of `timeHarmonic`. -/
theorem hasDerivAt_deriv_timeHarmonic {α : Type*} (ω : ℝ) (a : α → ℂ) (x : α) (t : ℝ) :
    HasDerivAt (deriv (timeHarmonic ω a x)) (-(ω : ℂ) ^ 2 * timeHarmonic ω a x t) t := by
  rw [show deriv (timeHarmonic ω a x) = fun s ↦ iω ω * timeHarmonic ω a x s from
    funext (deriv_timeHarmonic ω a x)]
  convert (hasDerivAt_timeHarmonic ω a x t).const_mul (iω ω) using 1
  rw [show iω ω * (iω ω * timeHarmonic ω a x t) =
    Complex.I ^ 2 * (ω : ℂ) ^ 2 * timeHarmonic ω a x t by ring]; simp [Complex.I_sq]
/-- Second time derivative $\partial_t^2(a(x)e^{i\omega t}) = -\omega^2 a(x)e^{i\omega t}$. -/
theorem deriv_deriv_timeHarmonic {α : Type*} (ω : ℝ) (a : α → ℂ) (x : α) (t : ℝ) :
    deriv (deriv (timeHarmonic ω a x)) t = -(ω : ℂ) ^ 2 * timeHarmonic ω a x t :=
  (hasDerivAt_deriv_timeHarmonic ω a x t).deriv
/-- Causal Fourier–Laplace transform $\widehat{K}(\omega)$ on $(0, \infty)$. -/
noncomputable def causalKernelFourier (K : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), K τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))
theorem causalKernelFourier_def (K : ℝ → ℂ) (ω : ℝ) : causalKernelFourier K ω =
    ∫ τ in Ioi (0 : ℝ), K τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) := by rfl
/-- Integrability of the `causalKernelFourier` integrand for any $L^1(0, \infty)$ kernel $K$. -/
theorem integrableOn_causalKernelFourier_integrand {K : ℝ → ℂ}
    (hK : IntegrableOn K (Ioi (0 : ℝ))) (ω : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ K τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)))
      (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun τ : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) := by fun_prop
  refine Integrable.mono hK (hK.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  rw [norm_mul, show -Complex.I * (ω : ℂ) * (τ : ℂ) = ((-(ω * τ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
/-- Integrability on $(0, \infty)$ and $(-\infty, t)$ of causal convolutions against a
time-harmonic input for any $L^1(0, \infty)$ kernel $K$. -/
theorem integrableOn_causalConvolution_timeHarmonic {K : ℝ → ℂ}
    (hK : IntegrableOn K (Ioi (0 : ℝ))) (ω : ℝ) (g : ℂ) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ K s * (g * Complex.exp (iω ω * ((t - s : ℝ) : ℂ)))) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun τ : ℝ ↦ K (t - τ) * (g * Complex.exp (iω ω * (τ : ℂ)))) (Iio t) := by
  have hcongr : (fun s : ℝ ↦ K s * (g * Complex.exp (iω ω * ((t - s : ℝ) : ℂ)))) = fun s : ℝ ↦
      (K s * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) * (g * Complex.exp (iω ω * (t : ℂ))) :=
    by ext s; rw [show iω ω * ((t - s : ℝ) : ℂ) =
         -Complex.I * (ω : ℂ) * (s : ℂ) + iω ω * (t : ℂ) by push_cast; ring, Complex.exp_add]; ring
  have hIoi := hcongr ▸ (integrableOn_causalKernelFourier_integrand hK ω).mul_const _
  refine ⟨hIoi, ?_⟩; have hmp := (volume : Measure ℝ).measurePreserving_sub_left t
  have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Ioi (0 : ℝ) = Iio t := by ext τ; simp
  have hcomp := (hmp.integrableOn_comp_preimage
    (MeasurableEquiv.subLeft t).measurableEmbedding).mpr hIoi
  rw [hpre] at hcomp; simpa [Function.comp_def, sub_sub_cancel] using hcomp
/-- Causal convolution against a time-harmonic input reduces to `causalKernelFourier K ω`. -/
theorem integral_causalConvolution_timeHarmonic (K : ℝ → ℂ) (ω : ℝ) (g : ℂ) (t : ℝ) :
    ∫ τ in Ioi (0 : ℝ), K τ * (g * Complex.exp (iω ω * ((t - τ : ℝ) : ℂ))) =
      (causalKernelFourier K ω * g) * Complex.exp (iω ω * (t : ℂ)) := by
  have hcongr : (fun τ : ℝ ↦ K τ * (g * Complex.exp (iω ω * ((t - τ : ℝ) : ℂ)))) = fun τ : ℝ ↦
      (K τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) * (g * Complex.exp (iω ω * (t : ℂ))) :=
    by ext τ; rw [show iω ω * ((t - τ : ℝ) : ℂ) =
         -Complex.I * (ω : ℂ) * (τ : ℂ) + iω ω * (t : ℂ) by push_cast; ring, Complex.exp_add]; ring
  rw [hcongr, MeasureTheory.integral_mul_const, causalKernelFourier_def]; ring
/-- Change of variables between $(-\infty, t)$ and $(0, \infty)$ causal convolution integrals. -/
theorem integral_causalConvolution_Iio_eq_Ioi (K f : ℝ → ℂ) (t : ℝ) :
    (∫ τ in Iio t, K (t - τ) * f τ) = ∫ s in Ioi (0 : ℝ), K s * f (t - s) := by
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left t
  have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Ioi (0 : ℝ) = Iio t := by ext τ; simp
  rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft t).measurableEmbedding]
  simp [sub_sub_cancel]
/-- Kramers–Kronig reality symmetry $\widehat{K}(-\omega) = \overline{\widehat{K}(\omega)}$. -/
theorem causalKernelFourier_neg_eq_star (K : ℝ → ℝ) (ω : ℝ) :
    causalKernelFourier (fun τ ↦ (K τ : ℂ)) (-ω) =
      star (causalKernelFourier (fun τ ↦ (K τ : ℂ)) ω) := by
  simp only [causalKernelFourier_def, RCLike.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal]

section TimeDomain
variable {d : ℕ} (ρ : Pt d → ℝ) (ρ_f : ℝ) (C_t : Pt d → Fin d → Fin d → Fin d → Fin d → ℝ → ℂ)
  (α : Pt d → Mat d) (B_t : Pt d → Fin d → Fin d → ℝ → ℂ) (M : Scal d)

/-- Time-domain viscoelastic stress history integral $\boldsymbol{\sigma}(x, t)$. -/
noncomputable def timeDomainViscoelasticStress (u_t : Pt d → ℝ → Fin d → ℂ) (p_t : Pt d → ℝ → ℂ)
    (x : Pt d) (t : ℝ) : Mat d := Matrix.of fun i j ↦
  (∑ k, ∑ l, ∫ τ in Iio t, C_t x i j k l (t - τ) *
    smallStrainTensor (fun y m ↦ u_t y τ m) x k l) - p_t x t * α x i j
theorem timeDomainViscoelasticStress_def (u_t p_t) : timeDomainViscoelasticStress C_t α u_t p_t =
    fun x t ↦ Matrix.of fun i j ↦ (∑ k, ∑ l, ∫ τ in Iio t, C_t x i j k l (t - τ) *
      smallStrainTensor (fun y m ↦ u_t y τ m) x k l) - p_t x t * α x i j := by rfl
@[simp] theorem timeDomainViscoelasticStress_apply (u_t p_t x t i j) :
    timeDomainViscoelasticStress C_t α u_t p_t x t i j =
      (∑ k, ∑ l, ∫ τ in Iio t, C_t x i j k l (t - τ) *
        smallStrainTensor (fun y m ↦ u_t y τ m) x k l) - p_t x t * α x i j := by rfl
/-- Time-domain dynamic Biot equations with integrable causal memory convolutions at $(x, t)$. -/
def SatisfiesTimeDomainBiot (f_t u_t w_t : Pt d → ℝ → Fin d → ℂ) (q_t p_t : Pt d → ℝ → ℂ)
    (U : Set (Pt d)) (t : ℝ) : Prop := ∀ x ∈ U,
  (∀ i j k l, IntegrableOn (fun τ ↦ C_t x i j k l (t - τ) *
    smallStrainTensor (fun y m ↦ u_t y τ m) x k l) (Iio t)) ∧
  (∀ i j, IntegrableOn (fun τ ↦ B_t x i j (t - τ) * (spatialGrad (fun y ↦ p_t y τ) x j +
    (ρ_f : ℂ) * deriv (deriv (fun s ↦ u_t x s j)) τ)) (Iio t)) ∧
  (∀ i, spatialTensorDiv (fun y ↦ timeDomainViscoelasticStress C_t α u_t p_t y t) x i -
    (ρ x : ℂ) * deriv (deriv (fun s ↦ u_t x s i)) t -
    (ρ_f : ℂ) * deriv (deriv (fun s ↦ w_t x s i)) t + f_t x t i = 0) ∧
  (∀ i, deriv (fun s ↦ w_t x s i) t + ∑ j, (∫ τ in Iio t, B_t x i j (t - τ) *
    (spatialGrad (fun y ↦ p_t y τ) x j + (ρ_f : ℂ) * deriv (deriv (fun s ↦ u_t x s j)) τ)) = 0) ∧
  (deriv (fun s ↦ p_t x s / M x +
    matrixDoubleContract (α x) (smallStrainTensor (fun y m ↦ u_t y s m) x) +
    spatialDiv (fun y m ↦ w_t y s m) x) t - q_t x t = 0)
@[simp] theorem satisfiesTimeDomainBiot_iff (f_t u_t w_t q_t p_t U t) :
    SatisfiesTimeDomainBiot ρ ρ_f C_t α B_t M f_t u_t w_t q_t p_t U t ↔ ∀ x ∈ U,
      (∀ i j k l, IntegrableOn (fun τ ↦ C_t x i j k l (t - τ) *
        smallStrainTensor (fun y m ↦ u_t y τ m) x k l) (Iio t)) ∧
      (∀ i j, IntegrableOn (fun τ ↦ B_t x i j (t - τ) * (spatialGrad (fun y ↦ p_t y τ) x j +
        (ρ_f : ℂ) * deriv (deriv (fun s ↦ u_t x s j)) τ)) (Iio t)) ∧
      (∀ i, spatialTensorDiv (fun y ↦ timeDomainViscoelasticStress C_t α u_t p_t y t) x i -
        (ρ x : ℂ) * deriv (deriv (fun s ↦ u_t x s i)) t -
        (ρ_f : ℂ) * deriv (deriv (fun s ↦ w_t x s i)) t + f_t x t i = 0) ∧
      (∀ i, deriv (fun s ↦ w_t x s i) t + ∑ j, (∫ τ in Iio t, B_t x i j (t - τ) *
        (spatialGrad (fun y ↦ p_t y τ) x j +
          (ρ_f : ℂ) * deriv (deriv (fun s ↦ u_t x s j)) τ)) = 0) ∧
      (deriv (fun s ↦ p_t x s / M x +
        matrixDoubleContract (α x) (smallStrainTensor (fun y m ↦ u_t y s m) x) +
        spatialDiv (fun y m ↦ w_t y s m) x) t - q_t x t = 0) := by rfl
private theorem timeHarmonic_vec_swap (ω s : ℝ) (u : Vec d) :
    (fun y m ↦ timeHarmonic ω (fun r ↦ u r m) y s) = fun y m ↦ Complex.exp (iω ω * (s : ℂ)) *
      u y m := by ext y m; simp [timeHarmonic_apply, mul_comm]
/-- Evaluating `SatisfiesTimeDomainBiot` at time $t$ on time-harmonic fields is equivalent to
`SatisfiesBiotThreeField` with $\mathbf{B}(\omega)=\widehat{\mathbf{B}_t}(\omega)$ and
$\mathbf{C}(\omega)=\widehat{\mathbf{C}_t}(\omega)$ for $L^1(0, \infty)$ causal kernels. -/
theorem satisfiesTimeDomainBiot_timeHarmonic_iff (ω t : ℝ) (f u w : Vec d) (q p : Scal d)
    (U : Set (Pt d)) (hC_int : ∀ x ∈ U, ∀ i j k l, IntegrableOn (C_t x i j k l) (Ioi (0 : ℝ)))
    (hB_int : ∀ x ∈ U, ∀ i j, IntegrableOn (B_t x i j) (Ioi (0 : ℝ))) :
    SatisfiesTimeDomainBiot ρ ρ_f C_t α B_t M (fun x s i ↦ timeHarmonic ω (fun y ↦ f y i) x s)
        (fun x s i ↦ timeHarmonic ω (fun y ↦ u y i) x s)
        (fun x s i ↦ timeHarmonic ω (fun y ↦ w y i) x s)
        (fun x s ↦ timeHarmonic ω q x s) (fun x s ↦ timeHarmonic ω p x s) U t ↔
      SatisfiesBiotThreeField ω ρ ρ_f (fun x i j k l ↦ causalKernelFourier (C_t x i j k l) ω)
        α (fun x ↦ Matrix.of fun i j ↦ causalKernelFourier (B_t x i j) ω) M f q u w p U := by
  set E : ℂ := Complex.exp (iω ω * (t : ℂ)) with hE_def
  have hE_ne : E ≠ 0 := hE_def ▸ Complex.exp_ne_zero _
  have hstrain_th : ∀ z k l τ,
      smallStrainTensor (fun y m ↦ timeHarmonic ω (fun r ↦ u r m) y τ) z k l =
        smallStrainTensor u z k l * Complex.exp (iω ω * (τ : ℂ)) := fun z k l τ ↦ by
    rw [timeHarmonic_vec_swap, smallStrainTensor_const_mul, Matrix.smul_apply, smul_eq_mul]; ring
  have hdarcy_th : ∀ x j τ, spatialGrad (fun y ↦ timeHarmonic ω p y τ) x j +
        (ρ_f : ℂ) * deriv (deriv (fun s ↦ timeHarmonic ω (fun y ↦ u y j) x s)) τ =
      (spatialGrad p x j - (ω : ℂ) ^ 2 * (ρ_f : ℂ) * u x j) * Complex.exp (iω ω * (τ : ℂ)) :=
    fun x j τ ↦ by
      have hp : (fun y ↦ timeHarmonic ω p y τ) = fun y ↦ Complex.exp (iω ω * (τ : ℂ)) * p y := by
        ext y; simp [timeHarmonic_apply, mul_comm]
      rw [hp, spatialGrad_const_mul, deriv_deriv_timeHarmonic, timeHarmonic_apply]; ring
  have hstress : ∀ y, timeDomainViscoelasticStress C_t α
        (fun z s i ↦ timeHarmonic ω (fun r ↦ u r i) z s) (fun z s ↦ timeHarmonic ω p z s) y t =
      E • poroelasticStress (fun z i j k l ↦ causalKernelFourier (C_t z i j k l) ω) α u p y := by
    intro y; ext i j; simp only [timeDomainViscoelasticStress_apply, poroelasticStress_apply,
      fourthOrderContract_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hstrain_th, integral_causalConvolution_Iio_eq_Ioi,
      integral_causalConvolution_timeHarmonic, ← hE_def, ← Finset.sum_mul, timeHarmonic_apply,
      ← hE_def]; ring
  rw [satisfiesTimeDomainBiot_iff, satisfiesBiotThreeField_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hintC : ∀ i j k l, IntegrableOn (fun τ ↦ C_t x i j k l (t - τ) *
      smallStrainTensor (fun y m ↦ timeHarmonic ω (fun r ↦ u r m) y τ) x k l) (Iio t) :=
    fun i j k l ↦ by
      simp_rw [hstrain_th]
      exact (integrableOn_causalConvolution_timeHarmonic (hC_int x hx i j k l) ω _ t).2
  have hintB : ∀ i j, IntegrableOn (fun τ ↦ B_t x i j (t - τ) *
      (spatialGrad (fun y ↦ timeHarmonic ω p y τ) x j +
        (ρ_f : ℂ) * deriv (deriv (fun s ↦ timeHarmonic ω (fun y ↦ u y j) x s)) τ)) (Iio t) :=
    fun i j ↦ by simp_rw [hdarcy_th]
                 exact (integrableOn_causalConvolution_timeHarmonic (hB_int x hx i j) ω _ t).2
  rw [and_iff_right hintC, and_iff_right hintB]
  refine and_congr (forall_congr' fun i ↦ ?_) (and_congr (forall_congr' fun i ↦ ?_) ?_)
  · simp_rw [hstress, spatialTensorDiv_const_smul, deriv_deriv_timeHarmonic,
      timeHarmonic_apply, ← hE_def]
    exact ⟨fun h ↦ mul_right_cancel₀ hE_ne (by rw [zero_mul]; linear_combination h),
      fun h ↦ by linear_combination E * h⟩
  · simp_rw [deriv_timeHarmonic, hdarcy_th, integral_causalConvolution_Iio_eq_Ioi,
      integral_causalConvolution_timeHarmonic, ← Finset.sum_mul, timeHarmonic_apply,
      ← hE_def, Matrix.of_apply]
    exact ⟨fun h ↦ mul_right_cancel₀ hE_ne (by rw [zero_mul]; linear_combination h),
      fun h ↦ by linear_combination E * h⟩
  · have hmass_fun : (fun s : ℝ ↦ timeHarmonic ω p x s / M x +
          matrixDoubleContract (α x)
            (smallStrainTensor (fun y m ↦ timeHarmonic ω (fun r ↦ u r m) y s) x) +
          spatialDiv (fun y m ↦ timeHarmonic ω (fun r ↦ w r m) y s) x) =
        timeHarmonic ω (fun z ↦ p z / M z +
          matrixDoubleContract (α z) (smallStrainTensor u z) + spatialDiv w z) x := by
      ext s; rw [timeHarmonic_vec_swap ω s u, timeHarmonic_vec_swap ω s w,
        smallStrainTensor_const_mul, matrixDoubleContract_smul_right, spatialDiv_const_mul,
        timeHarmonic_apply, timeHarmonic_apply]; ring
    rw [hmass_fun, deriv_timeHarmonic, timeHarmonic_apply, timeHarmonic_apply, ← hE_def]
    exact ⟨fun h ↦ mul_right_cancel₀ hE_ne (by rw [zero_mul]; linear_combination h),
      fun h ↦ by linear_combination E * h⟩
end TimeDomain

/-! ### Three-Dimensional Abbreviated Voigt Subscript Operators and Fourier Symbols -/
/-- Standard 3D Voigt pair-to-component map. -/
def voigtIndex : Fin 3 → Fin 3 → Fin 6
  | 0, 0 => 0 | 1, 1 => 1 | 2, 2 => 2 | 1, 2 | 2, 1 => 3 | 0, 2 | 2, 0 => 4 | 0, 1 | 1, 0 => 5
/-- Symmetry of the 3D Voigt index mapping in its two spatial indices. -/
theorem voigtIndex_symm (i j : Fin 3) : voigtIndex i j = voigtIndex j i := by
  fin_cases i <;> fin_cases j <;> rfl
/-- Three-dimensional $6 \times 3$ Voigt wave-vector symbol matrix $k_{Ij}$. -/
def voigtWaveMatrix (k : Fin 3 → ℂ) : Matrix (Fin 6) (Fin 3) ℂ :=
  Matrix.of fun I j ↦ match I, j with
    | 0, 0 => k 0 | 1, 1 => k 1 | 2, 2 => k 2 | 3, 1 => k 2 | 3, 2 => k 1
    | 4, 0 => k 2 | 4, 2 => k 0 | 5, 0 => k 1 | 5, 1 => k 0 | _, _ => 0
theorem voigtWaveMatrix_def (k : Fin 3 → ℂ) : voigtWaveMatrix k =
    Matrix.of fun I j ↦ match I, j with
      | 0, 0 => k 0 | 1, 1 => k 1 | 2, 2 => k 2 | 3, 1 => k 2 | 3, 2 => k 1
      | 4, 0 => k 2 | 4, 2 => k 0 | 5, 0 => k 1 | 5, 1 => k 0 | _, _ => 0 := by rfl
/-- Transpose $3 \times 6$ Voigt divergence wave-vector symbol matrix $k_{iJ} = (k_{Ji})^\top$. -/
def voigtDivWaveMatrix (k : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 6) ℂ := (voigtWaveMatrix k).transpose
theorem voigtDivWaveMatrix_def (k : Fin 3 → ℂ) :
    voigtDivWaveMatrix k = (voigtWaveMatrix k).transpose := by rfl
@[simp] theorem voigtDivWaveMatrix_apply (k i J) :
    voigtDivWaveMatrix k i J = voigtWaveMatrix k J i := by rfl
/-- Engineering 6-component Voigt strain vector from a $3 \times 3$ tensor. -/
def tensorToVoigtStrain (E : Mat 3) : Fin 6 → ℂ :=
  ![E 0 0, E 1 1, E 2 2, 2 * E 1 2, 2 * E 0 2, 2 * E 0 1]
theorem tensorToVoigtStrain_def (E : Mat 3) :
    tensorToVoigtStrain E = ![E 0 0, E 1 1, E 2 2, 2 * E 1 2, 2 * E 0 2, 2 * E 0 1] := by rfl
/-- Symmetric $3 \times 3$ stress tensor reconstructed from a 6-component Voigt stress vector. -/
def voigtStressToTensor (σ : Fin 6 → ℂ) : Mat 3 := Matrix.of fun i j ↦ σ (voigtIndex i j)
theorem voigtStressToTensor_def (σ : Fin 6 → ℂ) :
    voigtStressToTensor σ = Matrix.of fun i j ↦ σ (voigtIndex i j) := by rfl
@[simp] theorem voigtStressToTensor_apply (σ i j) :
    voigtStressToTensor σ i j = σ (voigtIndex i j) := by rfl
/-- Symmetry of any $3 \times 3$ tensor reconstructed via `voigtStressToTensor`. -/
theorem voigtStressToTensor_isSymm (σ : Fin 6 → ℂ) : (voigtStressToTensor σ).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, voigtIndex_symm]
/-- Fourth-order 3D stiffness tensor $C_{ijkl}$ induced by a $6 \times 6$ Voigt matrix. -/
def voigtToFourthOrder (C_V : Matrix (Fin 6) (Fin 6) ℂ) (i j k l : Fin 3) : ℂ :=
  C_V (voigtIndex i j) (voigtIndex k l)
theorem voigtToFourthOrder_def (C_V) :
    voigtToFourthOrder C_V = fun i j k l ↦ C_V (voigtIndex i j) (voigtIndex k l) := by rfl
@[simp] theorem voigtToFourthOrder_apply (C_V i j k l) :
    voigtToFourthOrder C_V i j k l = C_V (voigtIndex i j) (voigtIndex k l) := by rfl
private theorem sum_fin_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ I : Fin 6, f I) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_five]; change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5) = _; ac_rfl
/-- Matrix-vector multiplication of a $6 \times 6$ Voigt stiffness matrix against
`tensorToVoigtStrain E` agrees with `fourthOrderContract` for any symmetric $3 \times 3$ strain. -/
theorem voigtStressToTensor_mulVec_eq_fourthOrderContract (C_V : Matrix (Fin 6) (Fin 6) ℂ)
    {E : Mat 3} (hE : E.IsSymm) : voigtStressToTensor (C_V.mulVec (tensorToVoigtStrain E)) =
      fourthOrderContract (voigtToFourthOrder C_V) E := by
  have h21 := hE.apply 1 2; have h20 := hE.apply 0 2; have h10 := hE.apply 0 1
  ext i j; rw [voigtStressToTensor_apply, fourthOrderContract_apply, Matrix.mulVec, dotProduct,
    sum_fin_six, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, tensorToVoigtStrain_def, voigtToFourthOrder_apply,
    voigtIndex, h21, h20, h10]; fin_cases i <;> fin_cases j <;> simp <;> ring
/-- Physical-space Voigt differential strain operator $(\nabla_{Ij} v_j)_{I}$. -/
noncomputable def voigtStrainOp (v : Vec 3) (x : Pt 3) (I : Fin 6) : ℂ :=
  ∑ j, ∑ l, voigtWaveMatrix (Pi.single l 1) I j * spatialPartial l (fun y ↦ v y j) x
theorem voigtStrainOp_def (v : Vec 3) : voigtStrainOp v = fun x I ↦
    ∑ j, ∑ l, voigtWaveMatrix (Pi.single l 1) I j * spatialPartial l (fun y ↦ v y j) x := by rfl
@[simp] theorem voigtStrainOp_apply (v x I) : voigtStrainOp v x I =
    ∑ j, ∑ l, voigtWaveMatrix (Pi.single l 1) I j * spatialPartial l (fun y ↦ v y j) x := by rfl
/-- Physical-space Voigt differential divergence operator $(\nabla_{iJ} \sigma_J)_{i}$. -/
noncomputable def voigtDivOp (σ : Pt 3 → Fin 6 → ℂ) (x : Pt 3) (i : Fin 3) : ℂ :=
  ∑ J, ∑ l, voigtDivWaveMatrix (Pi.single l 1) i J * spatialPartial l (fun y ↦ σ y J) x
theorem voigtDivOp_def (σ) : voigtDivOp σ = fun x i ↦
    ∑ J, ∑ l, voigtDivWaveMatrix (Pi.single l 1) i J * spatialPartial l (fun y ↦ σ y J) x := by rfl
@[simp] theorem voigtDivOp_apply (σ x i) : voigtDivOp σ x i =
    ∑ J, ∑ l, voigtDivWaveMatrix (Pi.single l 1) i J * spatialPartial l (fun y ↦ σ y J) x := by rfl
/-- Equivalence of `voigtStrainOp` with `tensorToVoigtStrain (smallStrainTensor v x)`. -/
theorem voigtStrainOp_eq_tensorToVoigtStrain (v : Vec 3) (x : Pt 3) :
    voigtStrainOp v x = tensorToVoigtStrain (smallStrainTensor v x) := by
  ext I; rw [voigtStrainOp_apply, tensorToVoigtStrain_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  fin_cases I <;> simp [voigtWaveMatrix, smallStrainTensor_apply] <;> ring
/-- Equivalence of `voigtDivOp` with `spatialTensorDiv` of `voigtStressToTensor`. -/
theorem voigtDivOp_eq_spatialTensorDiv (σ : Pt 3 → Fin 6 → ℂ) (x : Pt 3) (i : Fin 3) :
    voigtDivOp σ x i = spatialTensorDiv (fun y ↦ voigtStressToTensor (σ y)) x i := by
  rw [voigtDivOp_apply, spatialTensorDiv_apply, sum_fin_six, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, voigtDivWaveMatrix_apply, voigtStressToTensor_apply]
  fin_cases i <;> simp [voigtWaveMatrix, voigtIndex] <;> ring
/-- Equivalence of `strongBlockA11` with its 3D abbreviated Voigt operator representation. -/
theorem strongBlockA11_voigt_eq (ω : ℝ) (ρ : Pt 3 → ℝ) (ρ_f : ℝ)
    (C_V : Pt 3 → Matrix (Fin 6) (Fin 6) ℂ) (B : Pt 3 → Mat 3) (v : Vec 3) (x : Pt 3) (i : Fin 3) :
    strongBlockA11 ω ρ ρ_f (fun y ↦ voigtToFourthOrder (C_V y)) B v x i =
      -(ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * v x j) -
        voigtDivOp (fun y ↦ (C_V y).mulVec (voigtStrainOp v y)) x i := by
  rw [strongBlockA11_apply, voigtDivOp_eq_spatialTensorDiv]
  simp_rw [voigtStrainOp_eq_tensorToVoigtStrain,
    voigtStressToTensor_mulVec_eq_fourthOrderContract _ (smallStrainTensor_isSymm v _)]
/-- Equivalence of `strongBlockA12` with its 3D abbreviated Voigt operator representation. -/
theorem strongBlockA12_voigt_eq (ω ρ_f : ℝ) (α_V : Pt 3 → Fin 6 → ℂ) (B : Pt 3 → Mat 3)
    (pDot : Scal 3) (x : Pt 3) (i : Fin 3) :
    strongBlockA12 ω ρ_f (fun y ↦ voigtStressToTensor (α_V y)) B pDot x i =
      voigtDivOp (fun y J ↦ pDot y * α_V y J) x i -
        iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad pDot x j := by
  rw [strongBlockA12_apply, voigtDivOp_eq_spatialTensorDiv]; congr 1
/-- Equivalence of `strongBlockA21` with its 3D abbreviated Voigt operator representation. -/
theorem strongBlockA21_voigt_eq (ω ρ_f : ℝ) (α_V : Pt 3 → Fin 6 → ℂ) (B : Pt 3 → Mat 3)
    (v : Vec 3) (x : Pt 3) : strongBlockA21 ω ρ_f (fun y ↦ voigtStressToTensor (α_V y)) B v x =
      dotProduct (α_V x) (voigtStrainOp v x) -
        iω ω * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * v y j) x := by
  rw [strongBlockA21_apply, voigtStrainOp_eq_tensorToVoigtStrain]; congr 1
  have hsymm := smallStrainTensor_isSymm v x
  have h21 := hsymm.apply 1 2; have h20 := hsymm.apply 0 2; have h10 := hsymm.apply 0 1
  rw [matrixDoubleContract_apply, dotProduct, sum_fin_six, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, voigtStressToTensor_apply, tensorToVoigtStrain_def,
    voigtIndex, h21, h20, h10]; simp; ring
/-- Spatial plane-wave mode $u_0 \exp(i \mathbf{k} \cdot \mathbf{x})$ on $\mathbb{R}^d$. -/
noncomputable def planeWave {d : ℕ} (k : Fin d → ℂ) (u₀ : ℂ) (x : Pt d) : ℂ :=
  u₀ * Complex.exp (Complex.I * ∑ m : Fin d, k m * (x m : ℂ))
theorem planeWave_def {d : ℕ} (k : Fin d → ℂ) (u₀ : ℂ) :
    planeWave k u₀ = fun x ↦ u₀ * Complex.exp (Complex.I * ∑ m : Fin d, k m * (x m : ℂ)) := by rfl
@[simp] theorem planeWave_apply {d : ℕ} (k : Fin d → ℂ) (u₀ x) :
    planeWave k u₀ x = u₀ * Complex.exp (Complex.I * ∑ m : Fin d, k m * (x m : ℂ)) := by rfl
/-- Exact Fourier derivative symbol identity on any spatial plane wave. -/
theorem spatialPartial_planeWave {d : ℕ} (k : Fin d → ℂ) (u₀ : ℂ) (j : Fin d) (x : Pt d) :
    spatialPartial j (planeWave k u₀) x = (Complex.I * k j) * planeWave k u₀ x := by
  let L : Pt d →L[ℝ] ℂ := ∑ m : Fin d, (k m) • (Complex.ofRealCLM.comp (EuclideanSpace.proj m))
  have hL_apply : ∀ y : Pt d, L y = ∑ m : Fin d, k m * (y m : ℂ) := fun y ↦ by simp [L, smul_eq_mul]
  have hL_single : L (ebasis j) = k j := by
    rw [hL_apply]
    have hterm : ∀ m : Fin d, k m * ((ebasis j).ofLp m : ℂ) = if m = j then k j else 0 := fun m ↦ by
      rw [EuclideanSpace.single, PiLp.single_apply]; by_cases hm : m = j <;> simp [hm]
    simp_rw [hterm]; simp
  have hexp : HasFDerivAt (fun y : Pt d ↦ Complex.exp (Complex.I * L y))
      (Complex.exp (Complex.I * L x) • ((Complex.I : ℂ) • L)) x :=
    (Complex.hasDerivAt_exp (Complex.I * L x)).comp_hasFDerivAt x
      (L.hasFDerivAt.const_mul Complex.I)
  have hpw_eq : planeWave k u₀ = fun y ↦ u₀ * Complex.exp (Complex.I * L y) := by
    ext y; simp [planeWave_apply, hL_apply]
  rw [spatialPartial_apply, hpw_eq, (hexp.const_mul u₀).fderiv]
  simp only [smul_apply, hL_single, smul_eq_mul, hL_apply]; ring
private theorem voigtWaveMatrix_basis_sum (k : Fin 3 → ℂ) (I : Fin 6) (j : Fin 3) :
    (∑ l : Fin 3, voigtWaveMatrix (Pi.single l 1) I j * k l) = voigtWaveMatrix k I j := by
  rw [Fin.sum_univ_three]; fin_cases I <;> fin_cases j <;> simp [voigtWaveMatrix]
/-- On a 3D vector plane wave, `voigtStrainOp` reduces to multiplication by $i k_{Ij}$. -/
theorem voigtStrainOp_planeWave (k : Fin 3 → ℂ) (v₀ : Fin 3 → ℂ) (x : Pt 3) :
    voigtStrainOp (fun y j ↦ planeWave k (v₀ j) y) x =
      (Complex.I • voigtWaveMatrix k).mulVec (fun j ↦ planeWave k (v₀ j) x) := by
  ext I; rw [voigtStrainOp_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [spatialPartial_planeWave, Matrix.smul_apply, smul_eq_mul]
  rw [← voigtWaveMatrix_basis_sum k I j, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring
/-- On a 3D Voigt stress plane wave, `voigtDivOp` reduces to multiplication by $i k_{iJ}$. -/
theorem voigtDivOp_planeWave (k : Fin 3 → ℂ) (σ₀ : Fin 6 → ℂ) (x : Pt 3) :
    voigtDivOp (fun y J ↦ planeWave k (σ₀ J) y) x =
      (Complex.I • voigtDivWaveMatrix k).mulVec (fun J ↦ planeWave k (σ₀ J) x) := by
  ext i; rw [voigtDivOp_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [spatialPartial_planeWave, Matrix.smul_apply, smul_eq_mul, voigtDivWaveMatrix_apply]
  rw [← voigtWaveMatrix_basis_sum k J i, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring
/-- Coordinate form of `strongBlockA22` matching the 3D abbreviated subscript representation. -/
theorem strongBlockA22_voigt_eq (ω : ℝ) (B : Pt 3 → Mat 3) (M pDot : Scal 3) (x : Pt 3) :
    strongBlockA22 ω B M pDot x = pDot x / M x - (iω ω)⁻¹ * ∑ i : Fin 3,
      spatialPartial i (fun y ↦ ∑ j : Fin 3, B y i j * spatialPartial j pDot y) x := by
  rw [strongBlockA22_apply, spatialDiv_apply]; simp only [spatialGrad_apply]
private theorem mulVec_planeWave {d m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (k : Fin d → ℂ) (v₀ : Fin n → ℂ) (x : Pt d) (i : Fin m) :
    M.mulVec (fun j ↦ planeWave k (v₀ j) x) i = planeWave k (M.mulVec v₀ i) x := by
  simp only [Matrix.mulVec, dotProduct, planeWave_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Constant-coefficient 3D plane-wave symbol identity for `strongBlockA11`. -/
theorem strongBlockA11_voigt_planeWave (ω ρ₀ ρ_f : ℝ) (C_V : Matrix (Fin 6) (Fin 6) ℂ)
    (B₀ : Mat 3) (k v₀ : Fin 3 → ℂ) (x : Pt 3) (i : Fin 3) :
    strongBlockA11 ω (fun _ ↦ ρ₀) ρ_f (fun _ ↦ voigtToFourthOrder C_V) (fun _ ↦ B₀)
        (fun y j ↦ planeWave k (v₀ j) y) x i =
      (((-(ω : ℂ) ^ 2 • effectiveDensityTensor ω (fun _ ↦ ρ₀) ρ_f (fun _ ↦ B₀) 0 +
        voigtDivWaveMatrix k * C_V * voigtWaveMatrix k).mulVec
          (fun j ↦ planeWave k (v₀ j) x)) i) := by
  have hρ : effectiveDensityTensor ω (fun _ ↦ ρ₀) ρ_f (fun _ ↦ B₀) x =
      effectiveDensityTensor ω (fun _ ↦ ρ₀) ρ_f (fun _ ↦ B₀) 0 := by
    ext a b; simp [effectiveDensityTensor_apply]
  have hstress : ∀ y : Pt 3, C_V.mulVec (voigtStrainOp (fun z j ↦ planeWave k (v₀ j) z) y) =
      fun J ↦ planeWave k ((C_V * (Complex.I • voigtWaveMatrix k)).mulVec v₀ J) y := fun y ↦ by
    ext J; rw [voigtStrainOp_planeWave, funext (mulVec_planeWave _ k v₀ y), mulVec_planeWave,
      Matrix.mulVec_mulVec]
  have h0 : (Complex.I • voigtDivWaveMatrix k).mulVec (fun J ↦
        planeWave k ((C_V * (Complex.I • voigtWaveMatrix k)).mulVec v₀ J) x) =
      -((voigtDivWaveMatrix k * C_V * voigtWaveMatrix k).mulVec
        (fun j ↦ planeWave k (v₀ j) x)) := by
    ext a; rw [mulVec_planeWave, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, neg_one_smul,
      Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, mulVec_planeWave]; simp [planeWave_apply]
  rw [strongBlockA11_voigt_eq]; simp_rw [hstress]
  rw [voigtDivOp_planeWave, h0, Pi.neg_apply, sub_neg_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hρ]
/-- Constant-coefficient 3D plane-wave symbol identity for `strongBlockA12`. -/
theorem strongBlockA12_voigt_planeWave (ω ρ_f : ℝ) (α_V : Fin 6 → ℂ) (B₀ : Mat 3)
    (k : Fin 3 → ℂ) (p₀ : ℂ) (x : Pt 3) (i : Fin 3) :
    strongBlockA12 ω ρ_f (fun _ ↦ voigtStressToTensor α_V) (fun _ ↦ B₀)
        (planeWave k p₀) x i =
      ((Complex.I • voigtDivWaveMatrix k).mulVec α_V i +
        (ω : ℂ) * (ρ_f : ℂ) * B₀.mulVec k i) * planeWave k p₀ x := by
  rw [strongBlockA12_voigt_eq]
  have hα : (fun y J ↦ planeWave k p₀ y * α_V J) = fun y J ↦ planeWave k (p₀ * α_V J) y :=
    funext fun y ↦ funext fun J ↦ by simp [planeWave_apply]; ring
  rw [hα, voigtDivOp_planeWave, mulVec_planeWave]
  simp only [spatialGrad_apply, spatialPartial_planeWave, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul, planeWave_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg, add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]; congr 1
  · exact Finset.sum_congr rfl fun J _ ↦ by ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring_nf; simp [Complex.I_sq]
/-- Constant-coefficient 3D plane-wave symbol identity for `strongBlockA21`. -/
theorem strongBlockA21_voigt_planeWave (ω ρ_f : ℝ) (α_V : Fin 6 → ℂ) (B₀ : Mat 3)
    (k v₀ : Fin 3 → ℂ) (x : Pt 3) :
    strongBlockA21 ω ρ_f (fun _ ↦ voigtStressToTensor α_V) (fun _ ↦ B₀)
        (fun y j ↦ planeWave k (v₀ j) y) x =
      dotProduct α_V ((Complex.I • voigtWaveMatrix k).mulVec (fun j ↦ planeWave k (v₀ j) x)) +
        (ω : ℂ) * (ρ_f : ℂ) * dotProduct k (B₀.mulVec (fun j ↦ planeWave k (v₀ j) x)) := by
  rw [strongBlockA21_voigt_eq, voigtStrainOp_planeWave]
  have hB : (fun y i ↦ ∑ j, B₀ i j * planeWave k (v₀ j) y) =
      fun y i ↦ planeWave k (B₀.mulVec v₀ i) y := funext fun y ↦ funext (mulVec_planeWave B₀ k v₀ y)
  rw [hB, spatialDiv_apply]; simp_rw [spatialPartial_planeWave]
  simp only [dotProduct, Matrix.mulVec, planeWave_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring_nf; simp [Complex.I_sq]
/-- Constant-coefficient 3D plane-wave symbol identity for `strongBlockA22`. -/
theorem strongBlockA22_voigt_planeWave (ω : ℝ) (B₀ : Mat 3) (M₀ : ℂ) (k : Fin 3 → ℂ)
    (p₀ : ℂ) (x : Pt 3) :
    strongBlockA22 ω (fun _ ↦ B₀) (fun _ ↦ M₀) (planeWave k p₀) x =
      planeWave k p₀ x / M₀ + (iω ω)⁻¹ * (∑ i, ∑ j, k i * B₀ i j * k j) * planeWave k p₀ x := by
  rw [strongBlockA22_voigt_eq]
  have h1 : ∀ i : Fin 3, (fun y ↦ ∑ j : Fin 3, B₀ i j * spatialPartial j (planeWave k p₀) y) =
      fun y ↦ planeWave k (∑ j : Fin 3, B₀ i j * (Complex.I * k j * p₀)) y := fun i ↦ by
    ext y; simp only [spatialPartial_planeWave, planeWave_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1, spatialPartial_planeWave]
  rw [sub_eq_add_neg, neg_mul_eq_mul_neg, mul_assoc ((iω ω)⁻¹)]; congr 2
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  simp only [planeWave_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring_nf; simp [Complex.I_sq]

/-! ### Section 5 Source Wavelet and JKD Dynamic Permeability -/

/-- Ricker wavelet seismic source time function with peak frequency $f_0$ and delay $f_0^{-1}$. -/
noncomputable def rickerWavelet (f₀ t : ℝ) : ℝ :=
  (1 - 2 * (Real.pi * f₀ * (t - f₀⁻¹)) ^ 2) * Real.exp (-(Real.pi * f₀ * (t - f₀⁻¹)) ^ 2)
theorem rickerWavelet_def (f₀ t : ℝ) : rickerWavelet f₀ t =
    (1 - 2 * (Real.pi * f₀ * (t - f₀⁻¹)) ^ 2) * Real.exp (-(Real.pi * f₀ * (t - f₀⁻¹)) ^ 2) := by
  rfl
/-- Peak value `rickerWavelet f₀ f₀⁻¹ = 1` at $t_0 = f_0^{-1}$ for $f_0 \neq 0$. -/
theorem rickerWavelet_peak {f₀ : ℝ} (hf₀ : f₀ ≠ 0) : rickerWavelet f₀ f₀⁻¹ = 1 := by
  rw [rickerWavelet_def, mul_assoc Real.pi, mul_sub, mul_inv_cancel₀ hf₀, sub_self, mul_zero]
  simp
/-- Global upper bound `rickerWavelet f₀ t ≤ 1`. -/
theorem rickerWavelet_le_one (f₀ t : ℝ) : rickerWavelet f₀ t ≤ 1 := by
  rw [rickerWavelet_def]; set u : ℝ := (Real.pi * f₀ * (t - f₀⁻¹)) ^ 2
  have hexp : 1 - 2 * u ≤ Real.exp u := by
    have hu : 0 ≤ u := sq_nonneg _; linarith [Real.add_one_le_exp u]
  calc (1 - 2 * u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-u)).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
/-- Even symmetry of `rickerWavelet` around $t_0 = f_0^{-1}$ for $f_0 \neq 0$. -/
theorem rickerWavelet_symm {f₀ : ℝ} (hf₀ : f₀ ≠ 0) (s : ℝ) :
    rickerWavelet f₀ (f₀⁻¹ - s) = rickerWavelet f₀ (f₀⁻¹ + s) := by
  have h1 : f₀ * (f₀⁻¹ - s - f₀⁻¹) = -(f₀ * s) := by
    rw [mul_sub, mul_sub, mul_inv_cancel₀ hf₀]; ring
  have h2 : f₀ * (f₀⁻¹ + s - f₀⁻¹) = f₀ * s := by
    rw [mul_sub, mul_add, mul_inv_cancel₀ hf₀]; ring
  rw [rickerWavelet_def, rickerWavelet_def, mul_assoc Real.pi, mul_assoc Real.pi, h1, h2]
  simp [mul_neg]

/-- Johnson–Koplik–Dashen (JKD) frequency-dependent dynamic permeability $\kappa(\omega)$
from `eq: JKD dynamic permeability` (in the $e^{-i\omega t}$ convention; its complex conjugate
`star (jkdDynamicPermeability ...)` gives the passive $e^{i\omega t}$ branch). -/
noncomputable def jkdDynamicPermeability (k₀ α_inf ρ_f Λ η φ ω : ℝ) : ℂ := (k₀ : ℂ) /
  (Complex.sqrt (1 - 4 * Complex.I * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ) * (ω : ℂ) /
    ((Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2)) -
    Complex.I * (α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ) * (ω : ℂ) / ((η : ℂ) * (φ : ℂ)))
theorem jkdDynamicPermeability_def (k₀ α_inf ρ_f Λ η φ ω : ℝ) :
    jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ ω = (k₀ : ℂ) /
      (Complex.sqrt (1 - 4 * Complex.I * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ) * (ω : ℂ) /
        ((Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2)) -
        Complex.I * (α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ) * (ω : ℂ) / ((η : ℂ) * (φ : ℂ))) := by rfl
private theorem jkdRadicand_eq (k₀ α_inf ρ_f : ℝ) {Λ η φ : ℝ} (hΛ : Λ ≠ 0) (hη : η ≠ 0)
    (hφ : φ ≠ 0) (ω : ℝ) :
    1 - 4 * Complex.I * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ) * (ω : ℂ) /
      ((Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2) =
      1 - Complex.I * ((4 * α_inf ^ 2 * k₀ ^ 2 * ρ_f / (Λ ^ 2 * η * φ ^ 2) * ω : ℝ) : ℂ) := by
  have hden : (Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hΛ))
      (Complex.ofReal_ne_zero.mpr hη)) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hφ))
  have hcancel := div_mul_cancel₀ (4 * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ)) hden
  congr 1; push_cast; rw [div_eq_iff hden]; linear_combination -Complex.I * (ω : ℂ) * hcancel
private theorem jkdLin_eq (k₀ α_inf ρ_f : ℝ) {η φ : ℝ} (hη : η ≠ 0) (hφ : φ ≠ 0) (ω : ℝ) :
    Complex.I * (α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ) * (ω : ℂ) / ((η : ℂ) * (φ : ℂ)) =
      Complex.I * ((α_inf * k₀ * ρ_f / (η * φ) * ω : ℝ) : ℂ) := by
  have hden : (η : ℂ) * (φ : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hη) (Complex.ofReal_ne_zero.mpr hφ)
  have hcancel := div_mul_cancel₀ ((α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ)) hden
  push_cast; rw [div_eq_iff hden]; linear_combination -Complex.I * (ω : ℂ) * hcancel
private theorem sqrt_one_sub_I_mul_re_ge_one (b : ℝ) :
    1 ≤ (Complex.sqrt (1 - Complex.I * (b : ℂ))).re := by
  have hzre : (1 - Complex.I * (b : ℂ)).re = 1 := by simp
  have hznorm : 1 ≤ ‖1 - Complex.I * (b : ℂ)‖ := by
    simpa [hzre] using Complex.abs_re_le_norm (1 - Complex.I * (b : ℂ))
  rw [Complex.sqrt, Complex.cpow_inv_two_re, hzre]; exact Real.one_le_sqrt.mpr (by linarith)
/-- The JKD denominator has real part at least `1` for nonzero $\Lambda, \eta, \phi$. -/
theorem jkdDynamicPermeability_denom_re_ge_one (k₀ α_inf ρ_f : ℝ) {Λ η φ : ℝ} (hΛ : Λ ≠ 0)
    (hη : η ≠ 0) (hφ : φ ≠ 0) (ω : ℝ) :
    1 ≤ (Complex.sqrt (1 - 4 * Complex.I * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ) * (ω : ℂ) /
        ((Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2)) -
      Complex.I * (α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ) * (ω : ℂ) / ((η : ℂ) * (φ : ℂ))).re := by
  rw [jkdRadicand_eq k₀ α_inf ρ_f hΛ hη hφ ω, jkdLin_eq k₀ α_inf ρ_f hη hφ ω, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self,
    sub_zero]
  exact sqrt_one_sub_I_mul_re_ge_one _
/-- The JKD denominator never vanishes for nonzero $(\Lambda, \eta, \phi)$ and any real $\omega$. -/
theorem jkdDynamicPermeability_denom_ne_zero (k₀ α_inf ρ_f : ℝ) {Λ η φ : ℝ} (hΛ : Λ ≠ 0)
    (hη : η ≠ 0) (hφ : φ ≠ 0) (ω : ℝ) :
    Complex.sqrt (1 - 4 * Complex.I * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ) * (ω : ℂ) /
        ((Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2)) -
      Complex.I * (α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ) * (ω : ℂ) / ((η : ℂ) * (φ : ℂ)) ≠ 0 := by
  intro h; have hre := jkdDynamicPermeability_denom_re_ge_one k₀ α_inf ρ_f hΛ hη hφ ω
  rw [h, Complex.zero_re] at hre; linarith
/-- Zero-frequency limit $\kappa(0) = k_0$ for nonzero $(\Lambda, \eta, \phi)$. -/
theorem jkdDynamicPermeability_zero (k₀ α_inf ρ_f : ℝ) {Λ η φ : ℝ} (hΛ : Λ ≠ 0) (hη : η ≠ 0)
    (hφ : φ ≠ 0) : jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ 0 = (k₀ : ℂ) := by
  rw [jkdDynamicPermeability_def, jkdRadicand_eq k₀ α_inf ρ_f hΛ hη hφ 0,
    jkdLin_eq k₀ α_inf ρ_f hη hφ 0]
  simp
/-- Kramers–Kronig symmetry $\kappa(-\omega) = \overline{\kappa(\omega)}$ (relating the
$e^{-i\omega t}$ and $e^{i\omega t}$ branches) for nonzero $(\Lambda, \eta, \phi)$. -/
theorem jkdDynamicPermeability_neg (k₀ α_inf ρ_f : ℝ) {Λ η φ : ℝ} (hΛ : Λ ≠ 0) (hη : η ≠ 0)
    (hφ : φ ≠ 0) (ω : ℝ) :
    jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ (-ω) =
      star (jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ ω) := by
  rw [jkdDynamicPermeability_def, jkdDynamicPermeability_def,
    jkdRadicand_eq k₀ α_inf ρ_f hΛ hη hφ (-ω), jkdRadicand_eq k₀ α_inf ρ_f hΛ hη hφ ω,
    jkdLin_eq k₀ α_inf ρ_f hη hφ (-ω), jkdLin_eq k₀ α_inf ρ_f hη hφ ω, Complex.star_def, map_div₀,
    Complex.conj_ofReal, map_sub]
  set b : ℝ := 4 * α_inf ^ 2 * k₀ ^ 2 * ρ_f / (Λ ^ 2 * η * φ ^ 2) * ω
  have harg : (1 - Complex.I * (b : ℂ)).arg ≠ Real.pi := fun hpi ↦ by
    have hneg := Complex.arg_eq_pi_iff.mp hpi; simp at hneg; linarith
  have hc := congr_arg (starRingEnd ℂ) (Complex.cpow_conj (1 - Complex.I * (b : ℂ)) 2⁻¹ harg)
  rw [show starRingEnd ℂ (2⁻¹ : ℂ) = 2⁻¹ by rw [map_inv₀, map_ofNat], Complex.conj_conj] at hc
  have hstar : 1 - Complex.I * ((-b : ℝ) : ℂ) = starRingEnd ℂ (1 - Complex.I * (b : ℂ)) := by
    apply Complex.ext <;> simp
  rw [show 4 * α_inf ^ 2 * k₀ ^ 2 * ρ_f / (Λ ^ 2 * η * φ ^ 2) * -ω = -b by simp [b], hstar,
    Complex.sqrt, Complex.sqrt, hc]
  congr 1; congr 1; apply Complex.ext <;> simp
/-- Positivity of $\mathrm{Re}\,\kappa(\omega)$ for $k_0 > 0$ and $\Lambda, \eta, \phi \neq 0$. -/
theorem jkdDynamicPermeability_re_pos {k₀ : ℝ} (hk₀ : 0 < k₀) (α_inf ρ_f : ℝ) {Λ η φ : ℝ}
    (hΛ : Λ ≠ 0) (hη : η ≠ 0) (hφ : φ ≠ 0) (ω : ℝ) :
    0 < (jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ ω).re := by
  rw [jkdDynamicPermeability_def, Complex.div_re]
  have hre := jkdDynamicPermeability_denom_re_ge_one k₀ α_inf ρ_f hΛ hη hφ ω
  have hns := Complex.normSq_pos.mpr (jkdDynamicPermeability_denom_ne_zero k₀ α_inf ρ_f hΛ hη hφ ω)
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos hk₀ (by linarith)) hns
/-- Sign of $\mathrm{Im}\,\kappa(\omega)$ for positive $k_0, \alpha_\infty, \rho_f, \eta, \phi,
\omega$ and $\Lambda \neq 0$ (positive for `eq: JKD dynamic permeability`, negative for its
$e^{i\omega t}$ conjugate). -/
theorem jkdDynamicPermeability_im_pos {k₀ α_inf ρ_f Λ η φ ω : ℝ} (hk₀ : 0 < k₀) (hα : 0 < α_inf)
    (hρ : 0 < ρ_f) (hΛ : Λ ≠ 0) (hη : 0 < η) (hφ : 0 < φ) (hω : 0 < ω) :
    0 < (jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ ω).im := by
  rw [jkdDynamicPermeability_def, Complex.div_im]
  have hns := Complex.normSq_pos.mpr
    (jkdDynamicPermeability_denom_ne_zero k₀ α_inf ρ_f hΛ hη.ne' hφ.ne' ω)
  have him : (Complex.sqrt (1 - 4 * Complex.I * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ) *
        (ω : ℂ) / ((Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2)) -
      Complex.I * (α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ) * (ω : ℂ) / ((η : ℂ) * (φ : ℂ))).im < 0 := by
    rw [jkdRadicand_eq k₀ α_inf ρ_f hΛ hη.ne' hφ.ne' ω, jkdLin_eq k₀ α_inf ρ_f hη.ne' hφ.ne' ω,
      Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    set b : ℝ := 4 * α_inf ^ 2 * k₀ ^ 2 * ρ_f / (Λ ^ 2 * η * φ ^ 2) * ω
    have hb_pos : 0 < b := mul_pos (div_pos (by positivity)
      (mul_pos (mul_pos (sq_pos_of_ne_zero hΛ) hη) (sq_pos_of_pos hφ))) hω
    have ha : 0 < α_inf * k₀ * ρ_f / (η * φ) * ω := by positivity
    have hs : (Complex.sqrt (1 - Complex.I * (b : ℂ))).im ≤ 0 := by
      have hneg : (1 - Complex.I * (b : ℂ)).im < 0 := by simpa using neg_lt_zero.mpr hb_pos
      rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_neg_sqrt hneg]
      linarith [Real.sqrt_nonneg ((‖1 - Complex.I * (b : ℂ)‖ - (1 - Complex.I * (b : ℂ)).re) / 2)]
    linarith
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub, ← neg_div]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hk₀ him)) hns
/-- Algebraic quadratic inverse identity for `jkdDynamicPermeability` when
$k_0, \Lambda, \eta, \phi \neq 0$. -/
theorem jkdDynamicPermeability_inv_quadratic {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (α_inf ρ_f : ℝ) {Λ η φ : ℝ}
    (hΛ : Λ ≠ 0) (hη : η ≠ 0) (hφ : φ ≠ 0) (ω : ℝ) :
    ((k₀ : ℂ) / jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ ω +
        Complex.I * (α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ) * (ω : ℂ) / ((η : ℂ) * (φ : ℂ))) ^ 2 =
      1 - 4 * Complex.I * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ) * (ω : ℂ) /
        ((Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2) := by
  have hk₀c : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀
  have hne := jkdDynamicPermeability_denom_ne_zero k₀ α_inf ρ_f hΛ hη hφ ω
  rw [jkdDynamicPermeability_def]; field_simp [hk₀c, hne]
  rw [sub_add_cancel, Complex.sqrt]; exact Complex.cpow_ofNat_inv_pow _ 2
/-- Continuity-based zero-frequency limit $\lim_{\omega \to 0} \kappa(\omega) = k_0$ for nonzero
$(\Lambda, \eta, \phi)$. -/
theorem jkdDynamicPermeability_tendsto_zero (k₀ α_inf ρ_f : ℝ) {Λ η φ : ℝ} (hΛ : Λ ≠ 0)
    (hη : η ≠ 0) (hφ : φ ≠ 0) :
    Filter.Tendsto (jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ) (nhds 0) (nhds (k₀ : ℂ)) := by
  set c₁ : ℝ := 4 * α_inf ^ 2 * k₀ ^ 2 * ρ_f / (Λ ^ 2 * η * φ ^ 2)
  set c₂ : ℝ := α_inf * k₀ * ρ_f / (η * φ)
  have hrew : jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ = fun ω ↦ (k₀ : ℂ) /
      (Complex.sqrt (1 - Complex.I * ((c₁ * ω : ℝ) : ℂ)) - Complex.I * ((c₂ * ω : ℝ) : ℂ)) :=
    funext fun ω ↦ by
      rw [jkdDynamicPermeability_def, jkdRadicand_eq k₀ α_inf ρ_f hΛ hη hφ ω,
        jkdLin_eq k₀ α_inf ρ_f hη hφ ω]
  have hslit : (1 - Complex.I * ((c₁ * (0 : ℝ) : ℝ) : ℂ)) ∈ Complex.slitPlane := by simp
  have hsqrt : ContinuousAt (fun ω : ℝ ↦ Complex.sqrt (1 - Complex.I * ((c₁ * ω : ℝ) : ℂ))) 0 :=
    (continuousAt_cpow_const hslit).comp (f := fun ω : ℝ ↦ 1 - Complex.I * ((c₁ * ω : ℝ) : ℂ))
      (by fun_prop)
  rw [← jkdDynamicPermeability_zero k₀ α_inf ρ_f hΛ hη hφ, hrew]
  refine (continuousAt_const.div (hsqrt.sub (by fun_prop)) ?_).tendsto
  dsimp only [Pi.sub_apply]; simp [Complex.sqrt_one]
/-- High-frequency tortuosity asymptotic $\lim_{\omega \to \infty} (-i\omega\,\kappa(\omega)) =
\frac{\eta\phi}{\alpha_\infty \rho_f}$ for nonzero physical parameters. -/
theorem jkdDynamicPermeability_tendsto_highFreq {k₀ α_inf ρ_f Λ η φ : ℝ}
    (hk₀ : k₀ ≠ 0) (hα : α_inf ≠ 0) (hρ : ρ_f ≠ 0) (hΛ : Λ ≠ 0) (hη : η ≠ 0) (hφ : φ ≠ 0) :
    Filter.Tendsto (fun ω : ℝ ↦ (-Complex.I * (ω : ℂ)) *
        jkdDynamicPermeability k₀ α_inf ρ_f Λ η φ ω)
      Filter.atTop (nhds (((η * φ / (α_inf * ρ_f) : ℝ) : ℂ))) := by
  set b : ℝ := 4 * α_inf ^ 2 * k₀ ^ 2 * ρ_f / (Λ ^ 2 * η * φ ^ 2)
  set a : ℝ := α_inf * k₀ * ρ_f / (η * φ)
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hα hk₀) hρ) (mul_ne_zero hη hφ)
  have hka : (k₀ : ℂ) / (a : ℂ) = ((η * φ / (α_inf * ρ_f) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]; congr 1; simp only [a]; field_simp
  have hlim0 : Filter.Tendsto (fun ω : ℝ ↦ ω⁻¹ * (ω⁻¹ + |b|)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add (tendsto_const_nhds (x := |b|)))
  have hsq : Filter.Tendsto (fun ω : ℝ ↦ (‖Complex.sqrt (1 - Complex.I * ((b * ω : ℝ) : ℂ))‖ /
      |ω|) ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ω hω
    have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω
    rw [div_pow, ← norm_pow, Complex.sqrt, Complex.cpow_ofNat_inv_pow _ 2, abs_of_pos hω_pos]
    have htri : ‖1 - Complex.I * ((b * ω : ℝ) : ℂ)‖ ≤ 1 + |b| * ω := (norm_sub_le _ _).trans
      (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos])
    exact (div_le_div_of_nonneg_right htri (sq_nonneg ω)).trans_eq (by field_simp)
  have hsqrt_div : Filter.Tendsto (fun ω : ℝ ↦ Complex.sqrt (1 - Complex.I * ((b * ω : ℝ) : ℂ)) /
      (ω : ℂ)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := hsq.sqrt; simp only [Real.sqrt_zero] at h0
    refine (h0.congr fun ω ↦ Real.sqrt_sq (by positivity)).congr fun ω ↦ ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hden : Filter.Tendsto (fun ω : ℝ ↦ (a : ℂ) + Complex.I *
      (Complex.sqrt (1 - Complex.I * ((b * ω : ℝ) : ℂ)) / (ω : ℂ)))
      Filter.atTop (nhds (a : ℂ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsqrt_div)
  have hlim : Filter.Tendsto (fun ω : ℝ ↦ (k₀ : ℂ) / ((a : ℂ) + Complex.I *
      (Complex.sqrt (1 - Complex.I * ((b * ω : ℝ) : ℂ)) / (ω : ℂ))))
      Filter.atTop (nhds ((k₀ : ℂ) / (a : ℂ))) :=
    tendsto_const_nhds.div hden (Complex.ofReal_ne_zero.mpr ha)
  rw [hka] at hlim; refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with ω hω
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hD : Complex.sqrt (1 - 4 * Complex.I * (α_inf : ℂ) ^ 2 * (k₀ : ℂ) ^ 2 * (ρ_f : ℂ) *
        (ω : ℂ) / ((Λ : ℂ) ^ 2 * (η : ℂ) * (φ : ℂ) ^ 2)) -
      Complex.I * (α_inf : ℂ) * (k₀ : ℂ) * (ρ_f : ℂ) * (ω : ℂ) / ((η : ℂ) * (φ : ℂ)) =
      Complex.sqrt (1 - Complex.I * ((b * ω : ℝ) : ℂ)) - Complex.I * (a : ℂ) * (ω : ℂ) := by
    rw [jkdRadicand_eq k₀ α_inf ρ_f hΛ hη hφ ω, jkdLin_eq k₀ α_inf ρ_f hη hφ ω,
      show 4 * α_inf ^ 2 * k₀ ^ 2 * ρ_f / (Λ ^ 2 * η * φ ^ 2) * ω = b * ω from rfl,
      show α_inf * k₀ * ρ_f / (η * φ) * ω = a * ω from rfl, Complex.ofReal_mul a ω, ← mul_assoc]
  have hne := jkdDynamicPermeability_denom_ne_zero k₀ α_inf ρ_f hΛ hη hφ ω; rw [hD] at hne
  have hmul : Complex.sqrt (1 - Complex.I * ((b * ω : ℝ) : ℂ)) - Complex.I * (a : ℂ) * (ω : ℂ) =
      (-Complex.I * (ω : ℂ)) * ((a : ℂ) + Complex.I *
        (Complex.sqrt (1 - Complex.I * ((b * ω : ℝ) : ℂ)) / (ω : ℂ))) := by
    field_simp [hωc]; ring_nf; simp [Complex.I_sq]
  have hden_ne : (a : ℂ) + Complex.I *
      (Complex.sqrt (1 - Complex.I * ((b * ω : ℝ) : ℂ)) / (ω : ℂ)) ≠ 0 := fun h ↦ by
    apply hne; rw [hmul, h, mul_zero]
  rw [jkdDynamicPermeability_def, hD, hmul]
  field_simp [hne, hden_ne, mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hωc]
end Papers.arxiv_2609_07388
