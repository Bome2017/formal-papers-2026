module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Mas, Fatma Terzioglu, Ilse C. F.
   Ipsen, "THE ROLE OF FOURIER ANALYSIS IN TWO DIMENSIONAL TOMOGRAPHY", arXiv:2604.18541 (v1),
   https://arxiv.org/abs/2604.18541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.Fourier.PoissonLittlewoodPaley
public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Cauchy.ApproximateIdentity

/-!
# Appendix: Regularized Exponential Integral and Fourier Transform of the Heaviside Function

This module formalizes Appendix A of Mas, Terzioglu, and Ipsen, *The Role of Fourier Analysis in
Two Dimensional Tomography* (`arXiv:2604.18541v1`):

* Evaluation of the exponentially regularized half-line integral
  $\int_0^\infty e^{-\varepsilon t} e^{i 2\pi s t}\,dt = (\varepsilon - i 2\pi s)^{-1}$ for
  $\varepsilon > 0$.
* Decomposition into real and imaginary parts $\frac{\varepsilon}{\varepsilon^2 + (2\pi s)^2} +
  i \frac{2\pi s}{\varepsilon^2 + (2\pi s)^2}$.
* Distributional limit of the real part via the Cauchy–Poisson approximate identity
  (`Fourier.poissonKernel`), yielding $\frac{1}{2}\delta(s)$.
* Pointwise off-origin limit and distributional Cauchy principal-value limit `pvInvTwoPiIDist` of
  the imaginary part, yielding $\mathrm{p.v.}\frac{-1}{i 2\pi s}$.
* Identification of the distributional inverse Fourier transform
  `𝓕⁻ TemperedDistribution.heavisideReal` with `pvInvTwoPiIDist + (1 / 2 : ℂ) • δ 0`, plus
  `-2πi s` annihilation.

## Main declarations

* `Papers.arxiv_2604_18541.integral_cexp_reg_Ioi`
* `Papers.arxiv_2604_18541.inv_sub_I_mul_eq_re_add_im`
* `Papers.arxiv_2604_18541.re_reg_kernel_eq_poissonKernel`
* `Papers.arxiv_2604_18541.tendsto_integral_poissonKernel_mul`
* `Papers.arxiv_2604_18541.tendsto_integral_re_reg_kernel`
* `Papers.arxiv_2604_18541.tendsto_im_reg_kernel_pointwise`
* `Papers.arxiv_2604_18541.pvInvTwoPiIDist`
* `Papers.arxiv_2604_18541.pvInvTwoPiIDist_apply_eq_trunc`
* `Papers.arxiv_2604_18541.tendsto_integral_im_reg_kernel`
* `Papers.arxiv_2604_18541.tendsto_integral_reg_exp_kernel`
* `Papers.arxiv_2604_18541.fourierInv_heavisideReal`
* `Papers.arxiv_2604_18541.smulLeftCLM_neg_two_pi_I_mul_fourierInv_heavisideReal`

## Source correspondence

Corresponds to Appendix A (`\label{appendix}`) of `main.tex`
(`arXiv:2604.18541v1`):
* Regularization and evaluation of the exponential integral (`\label{appendix}`):
  `integral_cexp_reg_Ioi`.
* Real/imaginary decomposition: `inv_sub_I_mul_eq_re_add_im`.
* Poisson kernel limit (`\label{s1}`): `re_reg_kernel_eq_poissonKernel`,
  `tendsto_integral_poissonKernel_mul`, `tendsto_integral_re_reg_kernel`.
* Principal value limit (`\label{s2}`): `tendsto_im_reg_kernel_pointwise`, `pvInvTwoPiIDist`,
  `pvInvTwoPiIDist_apply_eq_trunc`, `tendsto_integral_im_reg_kernel`.
* Combined result (`\label{keyint}` / `\label{appendix_eq}`):
  `tendsto_integral_reg_exp_kernel`, `fourierInv_heavisideReal`,
  `smulLeftCLM_neg_two_pi_I_mul_fourierInv_heavisideReal`.
-/

public section

namespace Papers.arxiv_2604_18541

open Filter MeasureTheory ProbabilityTheory SchwartzMap Set Topology
open scoped FourierTransform NNReal RealInnerProductSpace SchwartzMap TemperedDistribution

noncomputable section

section RegularizedIntegral

/-- The regularized integrand `t ↦ exp (-((ε : ℂ) - I * (2π s)) * t)` is integrable on `(0, ∞)`
whenever `ε > 0`. -/
theorem integrableOn_cexp_reg_Ioi {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((ε : ℂ) - Complex.I * (2 * Real.pi * s)) * (t : ℂ)))
      (Ioi 0) := by
  have hcont : Continuous
      (fun t : ℝ ↦ Complex.exp (-((ε : ℂ) - Complex.I * (2 * Real.pi * s)) * (t : ℂ))) := by
    fun_prop
  refine (exp_neg_integrableOn_Ioi 0 (b := ε) hε).mono' hcont.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Complex.norm_exp]
  have hre : (-((ε : ℂ) - Complex.I * (2 * Real.pi * s)) * (t : ℂ)).re = -ε * t := by
    simp
  rw [hre]

/-- **Evaluation of the regularized exponential integral**: for `ε > 0` and `s : ℝ`,
`∫ t in Ioi 0, cexp (-ε t) * cexp (I * 2π s t) = (ε - I * 2π s)⁻¹`. -/
theorem integral_cexp_reg_Ioi {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (∫ t in Ioi (0 : ℝ),
        Complex.exp (-((ε : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * s * t))) =
      ((ε : ℂ) - Complex.I * (2 * Real.pi * s))⁻¹ := by
  set α : ℂ := (ε : ℂ) - Complex.I * (2 * Real.pi * s)
  have hα_re : α.re = ε := by
    simp [α]
  have hα_ne : α ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp [hα_re] at this
    linarith
  have heq : (fun t : ℝ ↦
        Complex.exp (-((ε : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * s * t))) =
      fun t : ℝ ↦ Complex.exp (-α * (t : ℂ)) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    simp only [α]
    ring
  rw [heq]
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ ↦ -α⁻¹ * Complex.exp (-α * (r : ℂ)))
        (Complex.exp (-α * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun r : ℝ ↦ -α * (r : ℂ)) (-α) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-α)
    have h2 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-α * (r : ℂ)))
        (Complex.exp (-α * (t : ℂ)) * (-α)) t := by
      simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
        (Complex.hasDerivAt_exp _).scomp t h1
    have h3 := h2.const_mul (-α⁻¹)
    convert h3 using 1
    field_simp [hα_ne]
  have htend : Tendsto (fun r : ℝ ↦ -α⁻¹ * Complex.exp (-α * (r : ℂ))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ ↦ Complex.exp (-α * (r : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun r : ℝ ↦ ‖Complex.exp (-α * (r : ℂ))‖) =
          fun r : ℝ ↦ Real.exp (-ε * r) := by
        ext r
        rw [Complex.norm_exp]
        congr 1
        simp [α]
      rw [hnorm]
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hε)))
    simpa using hexp.const_mul (-α⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_cexp_reg_Ioi hε s) htend]
  simp

/-- Real and imaginary decomposition of `(ε - I * 2π s)⁻¹`. -/
theorem inv_sub_I_mul_eq_re_add_im {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ((ε : ℂ) - Complex.I * (2 * Real.pi * s))⁻¹ =
      ((ε / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ) +
        Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ) := by
  have hden_pos : 0 < ε ^ 2 + (2 * Real.pi * s) ^ 2 := by positivity
  have hden_c : ((ε : ℂ) ^ 2 + ((2 * Real.pi * s : ℝ) : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  symm
  apply eq_inv_of_mul_eq_one_left
  calc
    (((ε / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ) +
        Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) *
      ((ε : ℂ) - Complex.I * (2 * Real.pi * s))
    _ = (((ε : ℂ) + Complex.I * (2 * Real.pi * s)) *
          ((ε : ℂ) - Complex.I * (2 * Real.pi * s))) /
          ((ε : ℂ) ^ 2 + ((2 * Real.pi * s : ℝ) : ℂ) ^ 2) := by push_cast; ring
    _ = ((ε : ℂ) ^ 2 + ((2 * Real.pi * s : ℝ) : ℂ) ^ 2) /
          ((ε : ℂ) ^ 2 + ((2 * Real.pi * s : ℝ) : ℂ) ^ 2) := by
        congr 1
        push_cast
        linear_combination -(2 * Real.pi * s : ℂ) ^ 2 * Complex.I_sq
    _ = 1 := div_self hden_c

end RegularizedIntegral

section PoissonLimit

/-- The real part `ε / (ε^2 + (2π s)^2)` expressed via `Fourier.poissonKernel`. -/
theorem re_reg_kernel_eq_poissonKernel (ε s : ℝ) :
    ε / (ε ^ 2 + (2 * Real.pi * s) ^ 2) =
      (1 / 2 : ℝ) * Fourier.poissonKernel (ε / (2 * Real.pi)) s := by
  rw [Fourier.poissonKernel_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- The real part `ε / (ε^2 + (2π s)^2)` at `x = 2π s` equals
`π * Fourier.poissonKernel ε (2π s)`. -/
theorem re_reg_kernel_eq_pi_mul_poissonKernel (ε s : ℝ) :
    ε / (ε ^ 2 + (2 * Real.pi * s) ^ 2) =
      Real.pi * Fourier.poissonKernel ε (2 * Real.pi * s) := by
  rw [Fourier.poissonKernel_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Any Schwartz function `g : 𝓢(ℝ, ℂ)` is uniformly continuous on `ℝ`. -/
private lemma schwartz_uniformContinuous (g : 𝓢(ℝ, ℂ)) : UniformContinuous (g : ℝ → ℂ) := by
  set C : ℝ≥0 := ⟨max (SchwartzMap.seminorm ℝ 0 1 g) 0, le_max_right _ _⟩
  have hlip : LipschitzWith C (g : ℝ → ℂ) := by
    apply lipschitzWith_of_nnNorm_fderiv_le g.differentiable
    intro x
    have h1 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g 1 x
    rw [norm_iteratedFDeriv_one] at h1
    change ‖fderiv ℝ (g : ℝ → ℂ) x‖ ≤ (C : ℝ)
    exact h1.trans (le_max_left _ _)
  exact hlip.uniformContinuous

/-- Distributional Poisson kernel approximation to the identity on `𝓢(ℝ, ℂ)`:
`∫ s, P_ε(s) * g(s) → g 0` as `ε → 0⁺`. -/
theorem tendsto_integral_poissonKernel_mul (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ s : ℝ, (Fourier.poissonKernel ε s : ℂ) * g s)
      (𝓝[>] 0) (𝓝 (g 0)) := by
  have hunif : TendstoUniformly
      (fun (γ : ℝ≥0) (t : ℝ) ↦ ∫ s : ℝ, ((1 : ℝ) * cauchyPDFReal 0 γ s) • g (t - s))
      g (𝓝[≠] 0) :=
    TauCeti.Probability.tendstoUniformly_integral_mul_cauchyPDFReal_smul
      (schwartz_uniformContinuous g) (fun t ↦ SchwartzMap.norm_le_seminorm ℝ g t)
      continuous_const (H := 1) (fun _ ↦ by simp) rfl
  have h0 : Tendsto (fun γ : ℝ≥0 ↦ ∫ s : ℝ, (cauchyPDFReal 0 γ s : ℂ) * g (-s))
      (𝓝[≠] 0) (𝓝 (g 0)) := by
    simpa [one_mul, Complex.real_smul, zero_sub] using hunif.tendsto_at 0
  have heven : ∀ γ : ℝ≥0,
      (∫ s : ℝ, (cauchyPDFReal 0 γ s : ℂ) * g (-s)) =
        ∫ s : ℝ, (cauchyPDFReal 0 γ s : ℂ) * g s := by
    intro γ
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    have hpdf : cauchyPDFReal 0 γ (-s) = cauchyPDFReal 0 γ s := by
      simp [cauchyPDFReal_def]
    rw [hpdf, neg_neg]
  have h1 : Tendsto (fun γ : ℝ≥0 ↦ ∫ s : ℝ, (cauchyPDFReal 0 γ s : ℂ) * g s)
      (𝓝[≠] 0) (𝓝 (g 0)) := h0.congr (fun γ ↦ heven γ)
  have hmap : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ≥0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans
      (by simp), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    intro h
    have : (Real.toNNReal ε : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    rw [Real.coe_toNNReal _ hε.le] at this
    exact hε.ne' this
  have hcomp := h1.comp hmap
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  have hmk : Real.toNNReal ε = NNReal.mk ε hε.le := by
    ext; exact Real.coe_toNNReal ε hε.le
  rw [hmk, ← Fourier.poissonKernel_eq_cauchyPDFReal hε s]

/-- **Real part limit (`\label{s1}`)**: for `g : 𝓢(ℝ, ℂ)`,
`∫ s, (ε / (ε^2 + (2π s)^2)) * g s → (1 / 2) * g 0` as `ε → 0⁺`. -/
theorem tendsto_integral_re_reg_kernel (g : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦ ∫ s : ℝ, ((ε / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ) * g s)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * g 0)) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ ε / (2 * Real.pi)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id.div_const (2 * Real.pi)).tendsto 0).mono_left
      nhdsWithin_le_nhds |>.trans (by simp), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_pos hε (mul_pos two_pos Real.pi_pos)
  have hlim := ((tendsto_integral_poissonKernel_mul g).comp hdiv).const_mul (1 / 2 : ℂ)
  rw [Function.comp_def] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [re_reg_kernel_eq_poissonKernel ε s]
  push_cast
  ring

end PoissonLimit

section PrincipalValueLimit

/-- **Imaginary part pointwise limit (`\label{s2}`)**: for `s ≠ 0`,
`I * (2π s / (ε^2 + (2π s)^2)) → -1 / (I * 2π s)` as `ε → 0⁺`. -/
theorem tendsto_im_reg_kernel_pointwise {s : ℝ} (hs : s ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦
        Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-1 / (Complex.I * 2 * Real.pi * s))) := by
  have hlim_real :
      Tendsto (fun ε : ℝ ↦ (2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2))
        (𝓝[>] 0) (𝓝 ((2 * Real.pi * s) / (0 ^ 2 + (2 * Real.pi * s) ^ 2))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine ContinuousAt.tendsto ?_
    refine continuousAt_const.div (by fun_prop) ?_
    have h2pis : 2 * Real.pi * s ≠ 0 := mul_ne_zero (mul_pos two_pos Real.pi_pos).ne' hs
    simpa [sq_eq_zero_iff] using pow_ne_zero 2 h2pis
  have hlim_c :
      Tendsto
        (fun ε : ℝ ↦
          Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (Complex.I * (((2 * Real.pi * s) / (0 ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real).const_mul Complex.I
  convert hlim_c using 2
  have h2pis : (2 * Real.pi * s : ℂ) ≠ 0 := by
    norm_cast
    exact mul_ne_zero (mul_pos two_pos Real.pi_pos).ne' hs
  have hsq : (0 : ℝ) ^ 2 + (2 * Real.pi * s) ^ 2 = (2 * Real.pi * s) ^ 2 := by ring
  rw [hsq]
  push_cast
  field_simp [h2pis]
  ring_nf
  simp [Complex.I_sq]

/-- Odd difference quotient of a Schwartz function `g : 𝓢(ℝ, ℂ)` is integrable on `(0, ∞)` and
uniformly controlled by finitely many Schwartz seminorms. -/
private lemma integrableOn_odd_diff_div_Ioi (g : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun s : ℝ ↦ (g s - g (-s)) / (s : ℂ)) (Ioi 0) ∧
      ‖∫ s in Ioi (0 : ℝ), (g s - g (-s)) / (s : ℂ)‖ ≤
        (2 + 2 * (Real.pi / 2)) *
          ({(0, 0), (0, 1), (2, 0)} : Finset (ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ ℝ ℂ) g := by
  set S : ℝ := ({(0, 0), (0, 1), (2, 0)} : Finset (ℕ × ℕ)).sup
    (schwartzSeminormFamily ℂ ℝ ℂ) g
  have hS00 : SchwartzMap.seminorm ℂ 0 0 g ≤ S :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
      (by simp : ((0, 0) : ℕ × ℕ) ∈ _)) g
  have hS01 : SchwartzMap.seminorm ℂ 0 1 g ≤ S :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
      (by simp : ((0, 1) : ℕ × ℕ) ∈ _)) g
  have hS20 : SchwartzMap.seminorm ℂ 2 0 g ≤ S :=
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
      (by simp : ((2, 0) : ℕ × ℕ) ∈ _)) g
  have hS_nn : 0 ≤ S := le_trans (apply_nonneg _ _) hS00
  have hlip : ∀ s : ℝ, 0 < s → ‖(g s - g (-s)) / (s : ℂ)‖ ≤ 2 * S := by
    intro s hs
    have hd : ∀ x : ℝ, ‖fderiv ℝ (g : ℝ → ℂ) x‖ ≤ S := fun x ↦ by
      have h1 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ g 1 x
      rw [norm_iteratedFDeriv_one] at h1
      exact h1.trans hS01
    have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ g.differentiableAt) (fun x _ ↦ hd x) convex_univ (mem_univ (-s)) (mem_univ s)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
    have hnorm : ‖s - -s‖ = 2 * s := by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]
    rw [hnorm] at hdiff
    linarith
  have htail : ∀ s : ℝ, 1 < s → ‖(g s - g (-s)) / (s : ℂ)‖ ≤ 4 * S * (1 + s ^ 2)⁻¹ := by
    intro s hs
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    have hbound (y : ℝ) (hy : ‖y‖ = s) : ‖g y‖ ≤ 2 * S * (1 + s ^ 2)⁻¹ := by
      have h0 := (SchwartzMap.norm_le_seminorm ℂ g y).trans hS00
      have h2 := (SchwartzMap.norm_pow_mul_le_seminorm ℂ g 2 y).trans hS20
      rw [hy] at h2
      have hsum : (1 + s ^ 2) * ‖g y‖ ≤ 2 * S := by
        rw [add_mul, one_mul]
        linarith
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have h1 := hbound s (Real.norm_of_nonneg hs_pos.le)
    have h2 := hbound (-s) (by rw [norm_neg, Real.norm_of_nonneg hs_pos.le])
    have hsub : ‖g s - g (-s)‖ ≤ 4 * S * (1 + s ^ 2)⁻¹ :=
      (norm_sub_le _ _).trans (by linarith)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_le_iff₀ hs_pos]
    calc ‖g s - g (-s)‖ ≤ 4 * S * (1 + s ^ 2)⁻¹ := hsub
      _ ≤ 4 * S * (1 + s ^ 2)⁻¹ * s := le_mul_of_one_le_right (by positivity) hs.le
  let B : ℝ → ℝ := fun s ↦ (Ioc (0 : ℝ) 1).indicator (fun _ ↦ 2 * S) s +
    (Ioi 1).indicator (fun t ↦ 4 * S * (1 + t ^ 2)⁻¹) s
  have h1_int : IntegrableOn ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ 2 * S)) (Ioi 0) :=
    (integrableOn_const (C := 2 * S)
      (hs := (measure_Ioc_lt_top (μ := (volume : Measure ℝ))).ne)).integrable_indicator
      measurableSet_Ioc |>.integrableOn
  have h2_int : IntegrableOn ((Ioi 1).indicator (fun t ↦ 4 * S * (1 + t ^ 2)⁻¹)) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul (4 * S)).indicator measurableSet_Ioi |>.integrableOn
  have hB_int : IntegrableOn B (Ioi 0) := h1_int.add h2_int
  have hcont : ContinuousOn (fun s : ℝ ↦ (g s - g (-s)) / (s : ℂ)) (Ioi 0) :=
    ((g.continuous.sub (g.continuous.comp continuous_neg)).continuousOn).div
      Complex.continuous_ofReal.continuousOn fun _ hs ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  have hint : IntegrableOn (fun s : ℝ ↦ (g s - g (-s)) / (s : ℂ)) (Ioi 0) := by
    refine hB_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    by_cases hs1 : s ≤ 1
    · dsimp only [B]
      rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) 1 from ⟨hs, hs1⟩),
        indicator_of_notMem (not_lt.mpr hs1), add_zero]
      exact hlip s hs
    · push Not at hs1
      dsimp only [B]
      rw [indicator_of_notMem (fun h : s ∈ Ioc (0 : ℝ) 1 ↦ hs1.not_ge h.2),
        indicator_of_mem hs1, zero_add]
      exact htail s hs1
  refine ⟨hint, ?_⟩
  have hB_val : ∫ s in Ioi (0 : ℝ), B s ≤ (2 + 2 * (Real.pi / 2)) * S := by
    rw [integral_add h1_int h2_int]
    have hv1 : ∫ s in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (fun _ ↦ 2 * S) s = 2 * S := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
      simp
    have hv2 : ∫ s in Ioi (0 : ℝ), (Ioi 1).indicator (fun t ↦ 4 * S * (1 + t ^ 2)⁻¹) s =
        4 * S * (Real.pi / 4) := by
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one,
        integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_one]
      ring
    rw [hv1, hv2]
    linarith
  have hnorm_le : ‖∫ s in Ioi (0 : ℝ), (g s - g (-s)) / (s : ℂ)‖ ≤ ∫ s in Ioi (0 : ℝ), B s := by
    calc ‖∫ s in Ioi (0 : ℝ), (g s - g (-s)) / (s : ℂ)‖
      _ ≤ ∫ s in Ioi (0 : ℝ), ‖(g s - g (-s)) / (s : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi (0 : ℝ), B s := by
          refine setIntegral_mono_on hint.norm hB_int measurableSet_Ioi fun s hs ↦ ?_
          by_cases hs1 : s ≤ 1
          · dsimp only [B]
            rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) 1 from ⟨hs, hs1⟩),
              indicator_of_notMem (not_lt.mpr hs1), add_zero]
            exact hlip s hs
          · push Not at hs1
            dsimp only [B]
            rw [indicator_of_notMem (fun h : s ∈ Ioc (0 : ℝ) 1 ↦ hs1.not_ge h.2),
              indicator_of_mem hs1, zero_add]
            exact htail s hs1
  exact hnorm_le.trans hB_val

/-- The Cauchy principal-value tempered distribution $\mathrm{p.v.}\frac{-1}{i 2\pi s}$ on `ℝ`,
acting on `g : 𝓢(ℝ, ℂ)` by `(I / (2π)) * ∫ s in Ioi 0, (g s - g (-s)) / s`. -/
@[expose]
def pvInvTwoPiIDist : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    (SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
      (fun g : 𝓢(ℝ, ℂ) ↦
        (Complex.I / (2 * Real.pi)) * ∫ s in Ioi (0 : ℝ), (g s - g (-s)) / (s : ℂ))
      (fun f g ↦ by
        have hf := (integrableOn_odd_diff_div_Ioi f).1
        have hg := (integrableOn_odd_diff_div_Ioi g).1
        have hadd : (fun s : ℝ ↦ ((f + g) s - (f + g) (-s)) / (s : ℂ)) =
            fun s ↦ (f s - f (-s)) / (s : ℂ) + (g s - g (-s)) / (s : ℂ) := by
          ext s; simp only [add_apply]; ring
        rw [hadd, integral_add hf hg, mul_add])
      (fun a f ↦ by
        have hsmul : (fun s : ℝ ↦ ((a • f) s - (a • f) (-s)) / (s : ℂ)) =
            fun s ↦ a • ((f s - f (-s)) / (s : ℂ)) := by
          ext s; simp only [smul_apply, smul_eq_mul]; ring
        rw [hsmul, integral_smul]
        simp only [RingHom.id_apply, smul_eq_mul]
        ring)
      (by
        have hpi_nn : 0 ≤ (2 * Real.pi)⁻¹ :=
          inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le
        have hC_nn : 0 ≤ (2 * Real.pi)⁻¹ * (2 + 2 * (Real.pi / 2)) :=
          mul_nonneg hpi_nn (by linarith [Real.pi_pos])
        refine ⟨{(0, 0), (0, 1), (2, 0)}, (2 * Real.pi)⁻¹ * (2 + 2 * (Real.pi / 2)),
          hC_nn, fun g ↦ ?_⟩
        have hnorm_c : ‖Complex.I / ((2 * Real.pi : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
          rw [norm_div, Complex.norm_I, Complex.norm_real,
            Real.norm_of_nonneg (mul_pos two_pos Real.pi_pos).le, one_div]
        push_cast at hnorm_c
        rw [norm_mul, hnorm_c, mul_assoc]
        exact mul_le_mul_of_nonneg_left (integrableOn_odd_diff_div_Ioi g).2 hpi_nn))

/-- Definitional evaluation formula for `pvInvTwoPiIDist`. -/
@[simp]
theorem pvInvTwoPiIDist_apply (g : 𝓢(ℝ, ℂ)) :
    pvInvTwoPiIDist g =
      (Complex.I / (2 * Real.pi)) * ∫ s in Ioi (0 : ℝ), (g s - g (-s)) / (s : ℂ) := rfl

/-- `pvInvTwoPiIDist g` equals the symmetric Cauchy principal value limit
`lim_{η → 0⁺} ∫_{|s| ≥ η} (-1 / (I * 2π s)) * g s`. -/
theorem pvInvTwoPiIDist_apply_eq_trunc (g : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun η : ℝ ↦ ∫ s in {s : ℝ | η ≤ |s|}, (-1 / (Complex.I * 2 * Real.pi * s)) * g s)
      (𝓝[>] 0) (𝓝 (pvInvTwoPiIDist g)) := by
  have hint_abs (η : ℝ) (hη : 0 < η) :
      IntegrableOn (fun s : ℝ ↦ (-1 / (Complex.I * 2 * Real.pi * s)) * g s)
        {s : ℝ | η ≤ |s|} := by
    have hcont : ContinuousOn (fun s : ℝ ↦ (-1 / (Complex.I * 2 * Real.pi * s)) * g s)
        {s : ℝ | η ≤ |s|} := by
      refine ContinuousOn.mul ?_ g.continuous.continuousOn
      refine continuousOn_const.div (by fun_prop) fun s (hs : η ≤ |s|) ↦ ?_
      have hs_nz : s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; linarith
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_nz
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero two_ne_zero) hpi) hs'
    have hbound : IntegrableOn (fun s : ℝ ↦ η⁻¹ * ‖g s‖) {s : ℝ | η ≤ |s|} :=
      (g.integrable.norm.const_mul η⁻¹).integrableOn
    refine hbound.mono'
      (hcont.aestronglyMeasurable (isClosed_le continuous_const continuous_abs).measurableSet) ?_
    filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
      with s (hs : η ≤ |s|)
    have hnorm_d : ‖(-1 : ℂ) / (Complex.I * 2 * Real.pi * s)‖ = (2 * Real.pi * |s|)⁻¹ := by
      have heq : Complex.I * 2 * (Real.pi : ℂ) * (s : ℂ) =
          Complex.I * ((2 * Real.pi * s : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_div, norm_neg, norm_one, heq, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_pos two_pos Real.pi_pos).le, one_div]
    rw [norm_mul, hnorm_d]
    have h2pi_abs_pos : 0 < 2 * Real.pi * |s| :=
      mul_pos (mul_pos two_pos Real.pi_pos) (lt_of_lt_of_le hη hs)
    have hle1 : (2 * Real.pi * |s|)⁻¹ ≤ η⁻¹ := by
      rw [inv_le_inv₀ h2pi_abs_pos hη]
      nlinarith [Real.two_le_pi]
    exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
  have hint_pos (η : ℝ) (hη : 0 < η) :
      IntegrableOn (fun s : ℝ ↦ (-1 / (Complex.I * 2 * Real.pi * s)) * g s) (Ioi η) :=
    (hint_abs η hη).mono_set fun s (hs : η < s) ↦ le_trans hs.le (le_abs_self s)
  have hint_neg (η : ℝ) (hη : 0 < η) :
      IntegrableOn (fun s : ℝ ↦ (-1 / (Complex.I * 2 * Real.pi * s)) * g s) (Iio (-η)) :=
    (hint_abs η hη).mono_set fun s (hs : s < -η) ↦ le_trans (by linarith) (neg_le_abs s)
  have hint_pos_neg (η : ℝ) (hη : 0 < η) :
      IntegrableOn (fun s : ℝ ↦ (-1 / (Complex.I * 2 * Real.pi * (-s))) * g (-s)) (Ioi η) := by
    have h := (hint_neg η hη).comp_neg
    rw [Set.neg_Iio, neg_neg] at h
    simpa [Function.comp_def] using h
  have heq_fold : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∫ s in {s : ℝ | η ≤ |s|}, (-1 / (Complex.I * 2 * Real.pi * s)) * g s) =
        (Complex.I / (2 * Real.pi)) * ∫ s in Ioi η, (g s - g (-s)) / (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hae1 : ∀ᵐ s : ℝ, s ≠ η := compl_mem_ae_iff.mpr (measure_singleton η)
    have hae2 : ∀ᵐ s : ℝ, s ≠ -η := compl_mem_ae_iff.mpr (measure_singleton (-η))
    have hset : {s : ℝ | η ≤ |s|} =ᵐ[volume] (Iio (-η) ∪ Ioi η : Set ℝ) := by
      filter_upwards [hae1, hae2] with s hs1 hs2
      simp only [mem_union, mem_Iio, mem_Ioi]
      constructor
      · intro h
        rcases le_abs.mp h with hpos | hneg
        · exact Or.inr (lt_of_le_of_ne hpos hs1.symm)
        · exact Or.inl (lt_of_le_of_ne (by linarith) hs2)
      · intro h
        rcases h with hneg | hpos
        · exact le_trans (by linarith) (neg_le_abs s)
        · exact le_trans hpos.le (le_abs_self s)
    rw [setIntegral_congr_set hset,
      setIntegral_union (Set.Ioi_disjoint_Iio_of_le (by linarith : -η ≤ η)).symm
        measurableSet_Ioi (hint_neg η hη) (hint_pos η hη)]
    have hneg_eq : (∫ s in Iio (-η), (-1 / (Complex.I * 2 * Real.pi * s)) * g s) =
        ∫ s in Ioi η, (-1 / (Complex.I * 2 * Real.pi * (-s))) * g (-s) := by
      have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        measurableEmbedding_neg
        (fun s : ℝ ↦ (-1 / (Complex.I * 2 * Real.pi * (-s))) * g (-s)) (Ioi η)
      have hpre : (Neg.neg ⁻¹' Ioi η) = Iio (-η) := by ext s; simp
      rw [hpre] at hmp
      simpa [neg_neg] using hmp
    rw [hneg_eq, ← integral_add (hint_pos_neg η hη) (hint_pos η hη)]
    have hcomb : (fun s : ℝ ↦
          (-1 / (Complex.I * 2 * Real.pi * (-s))) * g (-s) +
            (-1 / (Complex.I * 2 * Real.pi * s)) * g s) =
        fun s ↦ (Complex.I / (2 * Real.pi)) * ((g s - g (-s)) / (s : ℂ)) := by
      ext s
      by_cases hs : (s : ℂ) = 0
      · simp [hs]
      · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hs, Complex.I_ne_zero, hpi]
        ring_nf
        simp [Complex.I_sq]
        ring
    rw [hcomb, integral_const_mul]
  have hlim_Ioi : Tendsto (fun η : ℝ ↦ ∫ s in Ioi η, (g s - g (-s)) / (s : ℂ))
      (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), (g s - g (-s)) / (s : ℂ))) := by
    let h : ℝ → ℂ := fun s ↦ (g s - g (-s)) / (s : ℂ)
    have hint_norm : Integrable ((Ioi (0 : ℝ)).indicator (fun s ↦ ‖h s‖)) :=
      IntegrableOn.integrable_indicator (integrableOn_odd_diff_div_Ioi g).1.norm measurableSet_Ioi
    have hlim_ind : Tendsto (fun η : ℝ ↦ ∫ s : ℝ, (Ioi η).indicator h s)
        (𝓝[>] 0) (𝓝 (∫ s : ℝ, (Ioi (0 : ℝ)).indicator h s)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ ‖h t‖) s) ?_ ?_ hint_norm ?_
      · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        exact (IntegrableOn.integrable_indicator
          ((integrableOn_odd_diff_div_Ioi g).1.mono_set (Ioi_subset_Ioi hη.le))
          measurableSet_Ioi).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        filter_upwards with s
        by_cases hs : s ∈ Ioi η
        · have hs0 : s ∈ Ioi (0 : ℝ) := lt_trans hη hs
          rw [indicator_of_mem hs, indicator_of_mem hs0]
        · rw [indicator_of_notMem hs, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
      · filter_upwards with s
        by_cases hs0 : 0 < s
        · have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (Ioi η).indicator h s = h s := by
            filter_upwards [Ioo_mem_nhdsGT hs0] with η hη
            exact indicator_of_mem (show s ∈ Ioi η from hη.2) h
          rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0)]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (Ioi η).indicator h s = 0 := by
            filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
            exact indicator_of_notMem (fun (hs : η < s) ↦ hs0 (lt_trans hη hs)) h
          rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0)]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    simpa only [integral_indicator measurableSet_Ioi] using hlim_ind
  have hlim_tot := hlim_Ioi.const_mul (Complex.I / (2 * Real.pi))
  simpa [pvInvTwoPiIDist_apply] using hlim_tot.congr' (heq_fold.mono fun _ h ↦ h.symm)

/-- **Imaginary part distributional limit (`\label{s2}`)**: for `g : 𝓢(ℝ, ℂ)`,
`∫ s, I * (2π s / (ε^2 + (2π s)^2)) * g s → pvInvTwoPiIDist g` as `ε → 0⁺`. -/
theorem tendsto_integral_im_reg_kernel (g : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ s : ℝ,
          (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s)
      (𝓝[>] 0) (𝓝 (pvInvTwoPiIDist g)) := by
  have hint_eps : ∀ ε > 0, Integrable
      (fun s : ℝ ↦
        (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s) := by
    intro ε hε
    have hcont : Continuous
        (fun s : ℝ ↦
          (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s) := by
      refine Continuous.mul ?_ g.continuous
      refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      refine (continuous_const.mul continuous_id).div (by fun_prop) fun s ↦ ?_
      positivity
    refine (g.integrable.norm.const_mul (2 * ε)⁻¹).mono' hcont.aestronglyMeasurable
      (.of_forall fun s ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_div, abs_of_pos (by positivity : 0 < ε ^ 2 + (2 * Real.pi * s) ^ 2),
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (ε - |2 * Real.pi * s|), sq_abs (2 * Real.pi * s)]
  have heq_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ s : ℝ,
          (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s) =
        (Complex.I / (2 * Real.pi)) * ∫ s in Ioi (0 : ℝ),
          ((((2 * Real.pi * s) ^ 2 / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) *
            ((g s - g (-s)) / (s : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hae0 : ∀ᵐ s : ℝ, s ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
    have hset : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
      filter_upwards [hae0] with s hs
      simp only [mem_union, mem_Iio, mem_Ioi, mem_univ, iff_true]
      exact hs.lt_or_gt
    have hi_pos : IntegrableOn
        (fun s : ℝ ↦
          (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s)
        (Ioi 0) := (hint_eps ε hε).integrableOn
    have hi_neg : IntegrableOn
        (fun s : ℝ ↦
          (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s)
        (Iio 0) := (hint_eps ε hε).integrableOn
    rw [← setIntegral_univ, ← setIntegral_congr_set hset,
      setIntegral_union Set.Ioi_disjoint_Iio_same.symm measurableSet_Ioi hi_neg hi_pos]
    have hneg_eq : (∫ s in Iio (0 : ℝ),
          (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s) =
        ∫ s in Ioi (0 : ℝ),
          -(Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) *
            g (-s) := by
      have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        measurableEmbedding_neg
        (fun s : ℝ ↦
          (Complex.I * (((2 * Real.pi * (-s)) / (ε ^ 2 + (2 * Real.pi * (-s)) ^ 2) : ℝ) : ℂ)) *
            g (-s)) (Ioi 0)
      have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext s; simp
      rw [hpre] at hmp
      have hmp' : (∫ s in Iio (0 : ℝ),
            (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) *
              g s) =
          ∫ s in Ioi (0 : ℝ),
            (Complex.I * (((2 * Real.pi * (-s)) / (ε ^ 2 + (2 * Real.pi * (-s)) ^ 2) : ℝ) : ℂ)) *
              g (-s) := by
        simpa [neg_neg] using hmp
      rw [hmp']
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      push_cast
      ring
    have hi_pos_neg : IntegrableOn
        (fun s : ℝ ↦
          -(Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) *
            g (-s)) (Ioi 0) := by
      have h := (hint_eps ε hε).comp_neg.integrableOn (s := Ioi 0)
      refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only [Function.comp_apply]
      push_cast
      ring
    rw [hneg_eq, add_comm, ← integral_add hi_pos hi_pos_neg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hs_ne, hpi]
    ring
  have hlim_dom : Tendsto
      (fun ε : ℝ ↦ ∫ s in Ioi (0 : ℝ),
        ((((2 * Real.pi * s) ^ 2 / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) *
          ((g s - g (-s)) / (s : ℂ)))
      (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), (g s - g (-s)) / (s : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ ‖(g s - g (-s)) / (s : ℂ)‖) ?_ ?_ (integrableOn_odd_diff_div_Ioi g).1.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hcont_w : ContinuousOn
          (fun s : ℝ ↦ (((2 * Real.pi * s) ^ 2 / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ))
          (Ioi 0) := by
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine ((by fun_prop : Continuous fun s : ℝ ↦ (2 * Real.pi * s) ^ 2).continuousOn).div
          (by fun_prop : Continuous fun s : ℝ ↦ ε ^ 2 + (2 * Real.pi * s) ^ 2).continuousOn
          fun s (hs : 0 < s) ↦ ?_
        positivity
      exact (hcont_w.aestronglyMeasurable measurableSet_Ioi).mul
        (integrableOn_odd_diff_div_Ioi g).1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hle : (2 * Real.pi * s) ^ 2 / (ε ^ 2 + (2 * Real.pi * s) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [sq_nonneg ε]
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have h2pis_ne : 2 * Real.pi * s ≠ 0 :=
        mul_ne_zero (mul_pos two_pos Real.pi_pos).ne' hs.ne'
      have hden0 : (0 : ℝ) ^ 2 + (2 * Real.pi * s) ^ 2 ≠ 0 := by
        simpa using pow_ne_zero 2 h2pis_ne
      have hlim_w : Tendsto
          (fun ε : ℝ ↦ (2 * Real.pi * s) ^ 2 / (ε ^ 2 + (2 * Real.pi * s) ^ 2))
          (𝓝[>] 0) (𝓝 1) := by
        have hcont_at : ContinuousAt
            (fun ε : ℝ ↦ (2 * Real.pi * s) ^ 2 / (ε ^ 2 + (2 * Real.pi * s) ^ 2)) 0 :=
          continuousAt_const.div (by fun_prop) hden0
        simpa [div_self (pow_ne_zero 2 h2pis_ne)] using
          hcont_at.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_w).mul_const
        ((g s - g (-s)) / (s : ℂ))
      simpa using hlim_c
  have hlim_tot := hlim_dom.const_mul (Complex.I / (2 * Real.pi))
  simpa [pvInvTwoPiIDist_apply] using hlim_tot.congr' (heq_eps.mono fun _ h ↦ h.symm)

end PrincipalValueLimit

section HeavisideFourier

/-- **Combined Appendix A result (`\label{keyint}` / `\label{appendix_eq}`)**:
`lim_{ε → 0⁺} ∫ s, (ε - I * 2π s)⁻¹ * g s = (pvInvTwoPiIDist + (1 / 2) • δ₀) g`. -/
theorem tendsto_integral_reg_exp_kernel (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ s : ℝ, ((ε : ℂ) - Complex.I * (2 * Real.pi * s))⁻¹ * g s)
      (𝓝[>] 0)
      (𝓝 ((pvInvTwoPiIDist + (1 / 2 : ℂ) • TemperedDistribution.delta (0 : ℝ)) g)) := by
  have hlim := (tendsto_integral_im_reg_kernel g).add (tendsto_integral_re_reg_kernel g)
  have htarget :
      pvInvTwoPiIDist g + (1 / 2 : ℂ) * g 0 =
        (pvInvTwoPiIDist + (1 / 2 : ℂ) • TemperedDistribution.delta (0 : ℝ)) g := by
    simp [TemperedDistribution.delta_apply]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hint_re : Integrable
      (fun s : ℝ ↦ ((ε / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ) * g s) := by
    have hcont : Continuous
        (fun s : ℝ ↦ ((ε / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ) * g s) := by
      refine Continuous.mul (Complex.continuous_ofReal.comp ?_) g.continuous
      exact continuous_const.div (by fun_prop) fun s ↦ by positivity
    refine (g.integrable.norm.const_mul ε⁻¹).mono' hcont.aestronglyMeasurable
      (.of_forall fun s ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← one_div, div_le_div_iff₀ (by positivity) hε]
    nlinarith [sq_nonneg (2 * Real.pi * s)]
  have hint_im : Integrable
      (fun s : ℝ ↦
        (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s) := by
    have hcont : Continuous
        (fun s : ℝ ↦
          (Complex.I * (((2 * Real.pi * s) / (ε ^ 2 + (2 * Real.pi * s) ^ 2) : ℝ) : ℂ)) * g s) := by
      refine Continuous.mul ?_ g.continuous
      refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      exact (continuous_const.mul continuous_id).div (by fun_prop) fun s ↦ by positivity
    refine (g.integrable.norm.const_mul (2 * ε)⁻¹).mono' hcont.aestronglyMeasurable
      (.of_forall fun s ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_div, abs_of_pos (by positivity : 0 < ε ^ 2 + (2 * Real.pi * s) ^ 2),
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (ε - |2 * Real.pi * s|), sq_abs (2 * Real.pi * s)]
  rw [← integral_add hint_im hint_re]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [inv_sub_I_mul_eq_re_add_im hε s]
  ring

/-- **Distributional Fourier transform of the Heaviside function (`\label{keyint}` /
`\label{appendix_eq}`)**:
`𝓕⁻ heavisideReal = pvInvTwoPiIDist + (1 / 2) • δ₀` in `𝓢'(ℝ, ℂ)`. -/
theorem fourierInv_heavisideReal :
    𝓕⁻ TemperedDistribution.heavisideReal =
      pvInvTwoPiIDist + (1 / 2 : ℂ) • TemperedDistribution.delta (0 : ℝ) := by
  ext g
  rw [TemperedDistribution.fourierInv_apply, TemperedDistribution.heavisideReal_apply]
  have hdom : Tendsto
      (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-((ε : ℂ) * (t : ℂ))) * (𝓕⁻ g) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioi (0 : ℝ), (𝓕⁻ g) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ ‖(𝓕⁻ g) t‖) ?_ ?_ (𝓕⁻ g).integrable.integrableOn.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact ((Complex.continuous_exp.comp (by fun_prop)).mul (𝓕⁻ g).continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_exp]
      have hexp : Real.exp (-ε * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      simpa using mul_le_of_le_one_left (norm_nonneg _) hexp
    · filter_upwards with t
      have h0 : Tendsto (fun ε : ℝ ↦ Complex.exp (-((ε : ℂ) * (t : ℂ))) * (𝓕⁻ g) t)
          (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-((0 : ℂ) * (t : ℂ))) * (𝓕⁻ g) t)) := by
        refine (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
        exact ((Complex.continuous_exp.comp (by fun_prop)).mul continuous_const).continuousAt
      simpa using h0
  have hfub : ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      (∫ t in Ioi (0 : ℝ), Complex.exp (-((ε : ℂ) * (t : ℂ))) * (𝓕⁻ g) t) =
        ∫ s : ℝ, ((ε : ℂ) - Complex.I * (2 * Real.pi * s))⁻¹ * g s := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint_prod : Integrable
        (Function.uncurry fun (t s : ℝ) ↦
          (Complex.exp (-((ε : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * s * t))) * g s)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hcont_prod : Continuous fun p : ℝ × ℝ ↦
          (Complex.exp (-((ε : ℂ) * (p.1 : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * p.2 * p.1))) * g p.2 := by
        refine (Continuous.mul (Complex.continuous_exp.comp (by fun_prop))
          (Complex.continuous_exp.comp (by fun_prop))).mul (g.continuous.comp continuous_snd)
      have hi1 : Integrable (fun t : ℝ ↦ Real.exp (-ε * t)) (volume.restrict (Ioi 0)) :=
        exp_neg_integrableOn_Ioi 0 (b := ε) hε
      have hi2 : Integrable (fun s : ℝ ↦ ‖g s‖) volume := g.integrable.norm
      refine (hi1.mul_prod hi2).mono' hcont_prod.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      have hnorm_cexp : ‖Complex.exp (-((ε : ℂ) * (p.1 : ℂ)))‖ = Real.exp (-ε * p.1) := by
        rw [Complex.norm_exp]; simp
      have hnorm_osc : ‖Complex.exp (Complex.I * (2 * Real.pi * p.2 * p.1))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [Function.uncurry_apply_pair, norm_mul, norm_mul, hnorm_cexp, hnorm_osc, mul_one]
    have heq_in : ∀ t : ℝ,
        Complex.exp (-((ε : ℂ) * (t : ℂ))) * (𝓕⁻ g) t =
          ∫ s : ℝ, (Complex.exp (-((ε : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * s * t))) * g s := by
      intro t
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      dsimp only
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [← mul_assoc (Complex.exp (-((ε : ℂ) * (t : ℂ))))]
      refine congrArg (· * g s) (congrArg (Complex.exp (-((ε : ℂ) * (t : ℂ))) * ·) ?_)
      refine congrArg Complex.exp ?_
      push_cast
      ring
    calc ∫ t in Ioi (0 : ℝ), Complex.exp (-((ε : ℂ) * (t : ℂ))) * (𝓕⁻ g) t
      _ = ∫ t in Ioi (0 : ℝ), ∫ s : ℝ,
            (Complex.exp (-((ε : ℂ) * (t : ℂ))) *
              Complex.exp (Complex.I * (2 * Real.pi * s * t))) * g s :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ heq_in t
      _ = ∫ s : ℝ, ∫ t in Ioi (0 : ℝ),
            (Complex.exp (-((ε : ℂ) * (t : ℂ))) *
              Complex.exp (Complex.I * (2 * Real.pi * s * t))) * g s :=
          integral_integral_swap hint_prod
      _ = ∫ s : ℝ, ((ε : ℂ) - Complex.I * (2 * Real.pi * s))⁻¹ * g s := by
          refine integral_congr_ae (.of_forall fun s ↦ ?_)
          dsimp only
          rw [integral_mul_const, integral_cexp_reg_Ioi hε s]
  exact tendsto_nhds_unique (hdom.congr' hfub) (tendsto_integral_reg_exp_kernel g)

/-- Multiplying `𝓕⁻ heavisideReal` by `-i 2π s` cancels the Dirac term and yields the constant
distribution `1` (`volume.toTemperedDistribution`). -/
theorem smulLeftCLM_neg_two_pi_I_mul_fourierInv_heavisideReal :
    -(2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (fun s : ℝ ↦ (s : ℂ))
          (𝓕⁻ TemperedDistribution.heavisideReal) =
      (volume : Measure ℝ).toTemperedDistribution := by
  have hline := TemperedDistribution.fourierInv_lineDerivOp_eq
    (E := ℝ) (F := ℂ) TemperedDistribution.heavisideReal (1 : ℝ)
  rw [TemperedDistribution.lineDerivOp_heavisideReal] at hline
  have hinv_delta : 𝓕⁻ (TemperedDistribution.delta (0 : ℝ)) =
      (volume : Measure ℝ).toTemperedDistribution := by
    ext g
    rw [TemperedDistribution.fourierInv_apply, TemperedDistribution.delta_apply,
      SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
      Measure.toTemperedDistribution_apply (μ := (volume : Measure ℝ)) g]
    simp
  rw [hinv_delta] at hline
  convert hline.symm using 2
  ext s
  simp

end HeavisideFourier

end

end Papers.arxiv_2604_18541
