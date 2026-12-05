module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. I. Hurtado, G. Cortés-Guillén, "Taming
   nonlinear energy diffusion: The case of time-crystal energy condensates", arXiv:2607.07325
   (v1), https://arxiv.org/abs/2607.07325v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hydrodynamic Transport Coefficients and Power-Law Kernels

Formalization of Section III and Section IV.A of
P. I. Hurtado and G. Cortés-Guillén, *Taming nonlinear energy diffusion: The case of
time-crystal energy condensates*, `arXiv:2607.07325v1`.

## Main declarations

- `localEqPdf`: two-site local equilibrium (LE) product measure (`\eqref{LE}`), with
  normalization and first moments on `(0, ∞) × (0, ∞)`.
- `hasDerivAt_localEqPdf_snd`: first-order gradient expansion of `localEqPdf` around uniform
  density `ρ`.
- `integral_antisymm_localEq_zero`, `integral_symmetrize_grad_current`: symmetry cancellation of
  the leading current integral and symmetrization of the gradient current (`\eqref{avecurr4a}`).
- `integral_sin_cos_cos_two_sq`, `integral_sin_cos`: exact angular integrals (`1/6` and `1/2`).
- `diffusivity`, `mobility`, `macroCurrent`: macroscopic diffusivity `D(ρ)` (`\eqref{diff}`),
  mobility `σ(ρ)` (`\eqref{mobi}`), constitutive relation `j = -D(ρ) ∂_x ρ + σ(ρ) E`
  (`\eqref{jcurrent}`), full change-of-variables derivations (`gradCurrentIntegral_eq_diffusivity`,
  `driftCurrentIntegral_eq_mobility`), Einstein-like relation `σ(ρ) = 2 ρ² D(ρ)`, and the
  homogeneous steady-state mobility relation (`\eqref{mobiMC}`).
- `powerLawKernel`: power-law collision kernel `\pi(\nu) = (2 / \Gamma(\beta + 3)) \nu^\beta`
  (`\eqref{pifunc}`), yielding `D(\rho) = ((\beta + 3) / 6) \rho^\beta` and
  `\sigma(\rho) = ((\beta + 3) / 3) \rho^{\beta + 2}` (`\eqref{coeffs}`), together with the
  linear KMP special case `\beta = 0`.

## Source correspondence

- `\label{sec3}` (`controlling-energy-diffusion-subm-v3.tex`, lines 268–310): local equilibrium
  product measure `\eqref{LE}`, gradient expansion, symmetrization `\eqref{avecurr4a}`, angular
  and radial integrals `\eqref{avecurr5a}`–`\eqref{avecurr5b}`, constitutive relation
  `\eqref{jcurrent}`, transport coefficients `\eqref{diff}`–`\eqref{mobi}`, and Einstein-like
  relation `\sigma(\rho) = 2 \rho^2 D(\rho)`.
- `\label{sec4}` (`controlling-energy-diffusion-subm-v3.tex`, lines 318–339): homogeneous
  steady-state mobility `\eqref{mobiMC}`, power-law collision kernel `\eqref{pifunc}`, and
  explicit transport coefficients `\eqref{coeffs}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07325

open Filter MeasureTheory Set Topology
open scoped Interval

noncomputable section

/-! ### Local Equilibrium Product Measure -/

/-- Two-site local equilibrium (LE) product probability density
`P^{(\mathrm{LE})}(\epsilon_1, \epsilon_2) =
(\mathrm{e}^{-\epsilon_1/\rho_1}/\rho_1)(\mathrm{e}^{-\epsilon_2/\rho_2}/\rho_2)`
(`\eqref{LE}`). -/
@[expose] def localEqPdf (ρ₁ ρ₂ ε₁ ε₂ : ℝ) : ℝ :=
  (Real.exp (-ε₁ / ρ₁) / ρ₁) * (Real.exp (-ε₂ / ρ₂) / ρ₂)

/-- Definitional equation for `localEqPdf`. -/
theorem localEqPdf_def :
    localEqPdf = fun ρ₁ ρ₂ ε₁ ε₂ ↦
      (Real.exp (-ε₁ / ρ₁) / ρ₁) * (Real.exp (-ε₂ / ρ₂) / ρ₂) :=
  rfl

/-- Pointwise evaluation formula for `localEqPdf`. -/
@[simp]
theorem localEqPdf_apply (ρ₁ ρ₂ ε₁ ε₂ : ℝ) :
    localEqPdf ρ₁ ρ₂ ε₁ ε₂ = (Real.exp (-ε₁ / ρ₁) / ρ₁) * (Real.exp (-ε₂ / ρ₂) / ρ₂) :=
  rfl

/-- The local equilibrium density is strictly positive for positive local densities. -/
theorem localEqPdf_pos {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ε₁ ε₂ : ℝ) :
    0 < localEqPdf ρ₁ ρ₂ ε₁ ε₂ :=
  mul_pos (div_pos (Real.exp_pos _) hρ₁) (div_pos (Real.exp_pos _) hρ₂)

private lemma integral_exp_neg_div_Ioi {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x / ρ) / ρ = 1 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t ↦ -Real.exp (-t / ρ)) (Real.exp (-x / ρ) / ρ) x := by
    intro x _
    have hd1 : HasDerivAt (fun t ↦ -t / ρ) (-1 / ρ) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).neg).div_const ρ
    convert hd1.exp.neg using 1
    ring
  have hlimTop : Tendsto (fun t ↦ -Real.exp (-t / ρ)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -t / ρ) atTop atBot := by
      have : (fun t : ℝ ↦ -t / ρ) = fun t ↦ -(t * ρ⁻¹) := by
        ext t
        ring
      rw [this]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (inv_pos.mpr hρ))
    simpa using (Real.tendsto_exp_atBot.comp hlin).neg
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-x / ρ) / ρ :=
    fun x _ ↦ (div_pos (Real.exp_pos _) hρ).le
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlimTop
  simp [hint]

private lemma integral_mul_exp_neg_div_Ioi {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x in Ioi (0 : ℝ), x * (Real.exp (-x / ρ) / ρ) = ρ := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t ↦ -(t + ρ) * Real.exp (-t / ρ))
        (x * (Real.exp (-x / ρ) / ρ)) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t + ρ)) (-1) x :=
      ((hasDerivAt_id x).add_const ρ).neg
    have hd2 : HasDerivAt (fun t ↦ -t / ρ) (-1 / ρ) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).neg).div_const ρ
    convert hd1.mul hd2.exp using 1
    have hρne : ρ ≠ 0 := hρ.ne'
    field_simp [hρne]
    ring
  have hlimTop : Tendsto (fun t ↦ -(t + ρ) * Real.exp (-t / ρ)) atTop (𝓝 0) := by
    have hscale : Tendsto (fun t : ℝ ↦ t * ρ⁻¹) atTop atTop :=
      tendsto_id.atTop_mul_const (inv_pos.mpr hρ)
    have ht1 : Tendsto (fun t : ℝ ↦ (t * ρ⁻¹) ^ 1 * Real.exp (-(t * ρ⁻¹))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
    have ht0 : Tendsto (fun t : ℝ ↦ Real.exp (-(t * ρ⁻¹))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscale)
    have hm1 : Tendsto (fun t : ℝ ↦ -ρ * ((t * ρ⁻¹) ^ 1 * Real.exp (-(t * ρ⁻¹)))) atTop (𝓝 0) := by
      simpa using ht1.const_mul (-ρ)
    have hm0 : Tendsto (fun t : ℝ ↦ (-ρ) * Real.exp (-(t * ρ⁻¹))) atTop (𝓝 0) := by
      simpa using ht0.const_mul (-ρ)
    have hcomb := hm1.add hm0
    rw [add_zero] at hcomb
    have heq : (fun t : ℝ ↦
        -ρ * ((t * ρ⁻¹) ^ 1 * Real.exp (-(t * ρ⁻¹))) + (-ρ) * Real.exp (-(t * ρ⁻¹))) =
        fun t ↦ -(t + ρ) * Real.exp (-t / ρ) := by
      ext t
      have hρne : ρ ≠ 0 := hρ.ne'
      have hdiv : -(t * ρ⁻¹) = -t / ρ := by ring
      rw [pow_one, hdiv]
      field_simp [hρne]
      ring
    rwa [heq] at hcomb
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * (Real.exp (-x / ρ) / ρ) := by
    intro x hx
    exact mul_nonneg (mem_Ioi.mp hx).le (div_pos (Real.exp_pos _) hρ).le
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlimTop
  simpa using hint

/-- Normalization `\int_0^\infty d\epsilon_1 \int_0^\infty d\epsilon_2 \,
P^{(\mathrm{LE})}(\epsilon_1, \epsilon_2) = 1` (`\eqref{LE}`). -/
theorem integral_localEqPdf_eq_one {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), localEqPdf ρ₁ ρ₂ p.1 p.2 = 1 := by
  simp only [localEqPdf_apply, Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (L := ℝ) (fun x ↦ Real.exp (-x / ρ₁) / ρ₁)
    (fun y ↦ Real.exp (-y / ρ₂) / ρ₂),
    integral_exp_neg_div_Ioi hρ₁, integral_exp_neg_div_Ioi hρ₂, mul_one]

/-- First-coordinate marginal expectation `\langle \epsilon_1 \rangle_{\mathrm{LE}} = \rho_1`. -/
theorem integral_fst_mul_localEqPdf {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), p.1 * localEqPdf ρ₁ ρ₂ p.1 p.2 = ρ₁ := by
  have hfn : (fun p : ℝ × ℝ ↦ p.1 * localEqPdf ρ₁ ρ₂ p.1 p.2) =
      fun p ↦ (p.1 * (Real.exp (-p.1 / ρ₁) / ρ₁)) * (Real.exp (-p.2 / ρ₂) / ρ₂) := by
    ext p
    simp only [localEqPdf_apply]
    ring
  rw [hfn, Measure.volume_eq_prod,
    setIntegral_prod_mul (L := ℝ) (fun x ↦ x * (Real.exp (-x / ρ₁) / ρ₁))
      (fun y ↦ Real.exp (-y / ρ₂) / ρ₂),
    integral_mul_exp_neg_div_Ioi hρ₁, integral_exp_neg_div_Ioi hρ₂, mul_one]

/-- Second-coordinate marginal expectation `\langle \epsilon_2 \rangle_{\mathrm{LE}} = \rho_2`. -/
theorem integral_snd_mul_localEqPdf {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), p.2 * localEqPdf ρ₁ ρ₂ p.1 p.2 = ρ₂ := by
  have hfn : (fun p : ℝ × ℝ ↦ p.2 * localEqPdf ρ₁ ρ₂ p.1 p.2) =
      fun p ↦ (Real.exp (-p.1 / ρ₁) / ρ₁) * (p.2 * (Real.exp (-p.2 / ρ₂) / ρ₂)) := by
    ext p
    simp only [localEqPdf_apply]
    ring
  rw [hfn, Measure.volume_eq_prod,
    setIntegral_prod_mul (L := ℝ) (fun x ↦ Real.exp (-x / ρ₁) / ρ₁)
      (fun y ↦ y * (Real.exp (-y / ρ₂) / ρ₂)),
    integral_exp_neg_div_Ioi hρ₁, integral_mul_exp_neg_div_Ioi hρ₂, one_mul]

/-! ### Gradient Expansion and Symmetrization -/

/-- First-order gradient derivative of the local equilibrium density with respect to a
perturbation `\rho + \eta g` of the neighboring site density (lines 279–283). -/
theorem hasDerivAt_localEqPdf_snd {ρ : ℝ} (hρ : 0 < ρ) (g ε₁ ε₂ : ℝ) :
    HasDerivAt (fun η ↦ localEqPdf ρ (ρ + η * g) ε₁ ε₂)
      (-(g / ρ) * (1 - ε₂ / ρ) * (Real.exp (-(ε₁ + ε₂) / ρ) / ρ ^ 2)) 0 := by
  simp only [localEqPdf_apply]
  have hρne : ρ ≠ 0 := hρ.ne'
  have hu : HasDerivAt (fun η : ℝ ↦ ρ + η * g) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const g).const_add ρ
  have hu0 : ρ + (0 : ℝ) * g ≠ 0 := by simpa using hρne
  have hinv : HasDerivAt (fun η : ℝ ↦ (ρ + η * g)⁻¹) (-(g / ρ ^ 2)) 0 := by
    convert hu.inv hu0 using 1
    simp [div_eq_mul_inv]
  have harg : HasDerivAt (fun η : ℝ ↦ -ε₂ / (ρ + η * g)) (ε₂ * (g / ρ ^ 2)) 0 := by
    have hmul := hinv.const_mul (-ε₂)
    convert hmul using 1
    · ext η
      ring
    · ring
  have hexp : HasDerivAt (fun η : ℝ ↦ Real.exp (-ε₂ / (ρ + η * g)))
      (Real.exp (-ε₂ / ρ) * (ε₂ * (g / ρ ^ 2))) 0 := by
    simpa using harg.exp
  have hprod : HasDerivAt (fun η : ℝ ↦ Real.exp (-ε₂ / (ρ + η * g)) / (ρ + η * g))
      ((Real.exp (-ε₂ / ρ) * (ε₂ * (g / ρ ^ 2))) * ρ⁻¹ +
        Real.exp (-ε₂ / ρ) * (-(g / ρ ^ 2))) 0 := by
    convert hexp.mul hinv using 1
    · ext η
      simp [div_eq_mul_inv]
    · simp
  have hfull := hprod.const_mul (Real.exp (-ε₁ / ρ) / ρ)
  convert hfull using 1
  have hexp_sum : Real.exp (-ε₁ / ρ) * Real.exp (-ε₂ / ρ) = Real.exp (-(ε₁ + ε₂) / ρ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  symm
  calc
    (Real.exp (-ε₁ / ρ) / ρ) *
        ((Real.exp (-ε₂ / ρ) * (ε₂ * (g / ρ ^ 2))) * ρ⁻¹ +
          Real.exp (-ε₂ / ρ) * (-(g / ρ ^ 2)))
      = (Real.exp (-ε₁ / ρ) * Real.exp (-ε₂ / ρ)) *
          (-(g / ρ) * (1 - ε₂ / ρ) / ρ ^ 2) := by
        field_simp [hρne]
        ring
    _ = -(g / ρ) * (1 - ε₂ / ρ) * (Real.exp (-(ε₁ + ε₂) / ρ) / ρ ^ 2) := by
        rw [hexp_sum]
        ring

private lemma setIntegral_Ioi_prod_swap (f : ℝ × ℝ → ℝ) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f (p.2, p.1) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p := by
  have hpre : Prod.swap ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext p
    simp
  rw [Measure.volume_eq_prod]
  have hmp := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding f (Ioi 0 ×ˢ Ioi 0)
  rw [hpre] at hmp
  exact hmp

/-- Vanishing of the leading `\mathcal{O}(L^0)` current integral by antisymmetry under
`\epsilon_1 \leftrightarrow \epsilon_2` (line 284). -/
theorem integral_antisymm_localEq_zero (π : ℝ → ℝ) (ρ : ℝ) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      (Real.exp (-(p.1 + p.2) / ρ) / ρ ^ 2) * π (p.1 + p.2) * ((1 / 2 : ℝ) * (p.1 - p.2)) = 0 := by
  set I := ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    (Real.exp (-(p.1 + p.2) / ρ) / ρ ^ 2) * π (p.1 + p.2) * ((1 / 2 : ℝ) * (p.1 - p.2))
  have hswap : I = -I := by
    calc
      I = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
            (Real.exp (-(p.2 + p.1) / ρ) / ρ ^ 2) * π (p.2 + p.1) *
              ((1 / 2 : ℝ) * (p.2 - p.1)) :=
          (setIntegral_Ioi_prod_swap fun p : ℝ × ℝ ↦
            (Real.exp (-(p.1 + p.2) / ρ) / ρ ^ 2) * π (p.1 + p.2) *
              ((1 / 2 : ℝ) * (p.1 - p.2))).symm
      _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
            -((Real.exp (-(p.1 + p.2) / ρ) / ρ ^ 2) * π (p.1 + p.2) *
              ((1 / 2 : ℝ) * (p.1 - p.2))) := by
          refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
          rw [add_comm p.2 p.1]
          ring
      _ = -I := integral_neg _
  linarith

/-- Symmetrization of the gradient current integral under `\epsilon_1 \leftrightarrow \epsilon_2`
(`\eqref{avecurr4a}`). -/
theorem integral_symmetrize_grad_current {π : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ π (p.1 + p.2) * (1 - p.2 / ρ) * (p.1 - p.2) * Real.exp (-(p.1 + p.2) / ρ))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :
    -(g / (2 * ρ ^ 3)) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        π (p.1 + p.2) * (1 - p.2 / ρ) * (p.1 - p.2) * Real.exp (-(p.1 + p.2) / ρ) =
      -(g / (4 * ρ ^ 4)) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        π (p.1 + p.2) * (p.1 - p.2) ^ 2 * Real.exp (-(p.1 + p.2) / ρ) := by
  let f : ℝ × ℝ → ℝ := fun p ↦
    π (p.1 + p.2) * (1 - p.2 / ρ) * (p.1 - p.2) * Real.exp (-(p.1 + p.2) / ρ)
  let fSwap : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1)
  have hpre : Prod.swap ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext p
    simp
  have hintSwap : IntegrableOn fSwap (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod] at hint ⊢
    have hcomp := (Measure.measurePreserving_swap (μ := volume)
      (ν := volume)).integrableOn_comp_preimage (f := f)
      MeasurableEquiv.prodComm.measurableEmbedding (s := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    rw [hpre] at hcomp
    exact hcomp.mpr hint
  have hsum : ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (f p + fSwap p) =
      (1 / ρ) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        π (p.1 + p.2) * (p.1 - p.2) ^ 2 * Real.exp (-(p.1 + p.2) / ρ) := by
    have hpt : ∀ p : ℝ × ℝ, f p + fSwap p =
        (1 / ρ) * (π (p.1 + p.2) * (p.1 - p.2) ^ 2 * Real.exp (-(p.1 + p.2) / ρ)) := by
      intro p
      dsimp [f, fSwap]
      rw [add_comm p.2 p.1]
      have hρne : ρ ≠ 0 := hρ.ne'
      field_simp [hρne]
      ring
    simp_rw [hpt, integral_const_mul]
  have hadd : ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), (f p + fSwap p) =
      2 * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p := by
    rw [integral_add hint hintSwap, show ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), fSwap p =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p from setIntegral_Ioi_prod_swap f, two_mul]
  have h2 : 2 * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p =
      (1 / ρ) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        π (p.1 + p.2) * (p.1 - p.2) ^ 2 * Real.exp (-(p.1 + p.2) / ρ) :=
    hadd.symm.trans hsum
  have hρne : ρ ≠ 0 := hρ.ne'
  calc
    -(g / (2 * ρ ^ 3)) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p
      = -(g / (4 * ρ ^ 3)) * (2 * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p) := by ring
    _ = -(g / (4 * ρ ^ 3)) * ((1 / ρ) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          π (p.1 + p.2) * (p.1 - p.2) ^ 2 * Real.exp (-(p.1 + p.2) / ρ)) := by rw [h2]
    _ = -(g / (4 * ρ ^ 4)) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          π (p.1 + p.2) * (p.1 - p.2) ^ 2 * Real.exp (-(p.1 + p.2) / ρ) := by
        field_simp [hρne]

/-! ### Angular Integrals, Radial Change of Variables, and Transport Coefficients -/

/-- Angular integral `\int_0^{\pi/2} \sin\phi \cos\phi \cos^2(2\phi)\, d\phi = 1/6`
(`\eqref{avecurr5a}`). -/
theorem integral_sin_cos_cos_two_sq :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * Real.cos φ * (Real.cos (2 * φ)) ^ 2 = 1 / 6 := by
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun θ ↦ -(1 / 12 : ℝ) * (Real.cos (2 * θ)) ^ 3)
        (Real.sin φ * Real.cos φ * (Real.cos (2 * φ)) ^ 2) φ := by
    intro φ _
    have hd1 : HasDerivAt (fun θ : ℝ ↦ 2 * θ) 2 φ := by
      simpa using (hasDerivAt_id φ).const_mul 2
    have hd2 : HasDerivAt (fun θ : ℝ ↦ Real.cos (2 * θ)) (-Real.sin (2 * φ) * 2) φ :=
      (Real.hasDerivAt_cos (2 * φ)).comp φ hd1
    have hd3 : HasDerivAt (fun θ : ℝ ↦ (Real.cos (2 * θ)) ^ 3)
        ((3 : ℝ) * (Real.cos (2 * φ)) ^ (3 - 1) * (-Real.sin (2 * φ) * 2)) φ :=
      hd2.pow 3
    convert hd3.const_mul (-(1 / 12 : ℝ)) using 1
    have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
    rw [hsin2]
    norm_num
    ring
  have hcont : Continuous fun φ ↦ Real.sin φ * Real.cos φ * (Real.cos (2 * φ)) ^ 2 := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 (Real.pi / 2))]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi, Real.cos_pi, mul_zero, Real.cos_zero]
  norm_num

/-- Angular integral `\int_0^{\pi/2} \sin\phi \cos\phi\, d\phi = 1/2` (`\eqref{avecurr5b}`). -/
theorem integral_sin_cos :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * Real.cos φ = 1 / 2 := by
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun θ ↦ (1 / 2 : ℝ) * (Real.sin θ) ^ 2) (Real.sin φ * Real.cos φ) φ := by
    intro φ _
    have hd1 : HasDerivAt (fun θ : ℝ ↦ (Real.sin θ) ^ 2)
        ((2 : ℝ) * (Real.sin φ) ^ (2 - 1) * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).pow 2
    convert hd1.const_mul (1 / 2 : ℝ) using 1
    norm_num
    ring
  have hcont : Continuous fun φ ↦ Real.sin φ * Real.cos φ := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 (Real.pi / 2))]
  rw [Real.sin_pi_div_two, Real.sin_zero]
  norm_num

/-- Macroscopic diffusivity transport coefficient
`D(\rho) = \frac{1}{6} \int_0^\infty dr \, r^7 \pi(\rho r^2) \mathrm{e}^{-r^2}` (`\eqref{diff}`). -/
@[expose] def diffusivity (π : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2)

/-- Definitional equation for `diffusivity`. -/
theorem diffusivity_def :
    diffusivity = fun π ρ ↦
      (1 / 6 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `diffusivity`. -/
@[simp]
theorem diffusivity_apply (π : ℝ → ℝ) (ρ : ℝ) :
    diffusivity π ρ =
      (1 / 6 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2) :=
  rfl

/-- Macroscopic mobility transport coefficient
`\sigma(\rho) = \frac{\rho^2}{3} \int_0^\infty dr \, r^7 \pi(\rho r^2) \mathrm{e}^{-r^2}`
(`\eqref{mobi}`). -/
@[expose] def mobility (π : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (ρ ^ 2 / 3 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2)

/-- Definitional equation for `mobility`. -/
theorem mobility_def :
    mobility = fun π ρ ↦
      (ρ ^ 2 / 3 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `mobility`. -/
@[simp]
theorem mobility_apply (π : ℝ → ℝ) (ρ : ℝ) :
    mobility π ρ =
      (ρ ^ 2 / 3 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2) :=
  rfl

/-- Macroscopic constitutive relation `j = -D(\rho)\partial_x \rho + \sigma(\rho) E`
(`\eqref{jcurrent}`). -/
@[expose] def macroCurrent (π : ℝ → ℝ) (E ρ dxρ : ℝ) : ℝ :=
  -diffusivity π ρ * dxρ + mobility π ρ * E

/-- Definitional equation for `macroCurrent`. -/
theorem macroCurrent_def :
    macroCurrent = fun π E ρ dxρ ↦ -diffusivity π ρ * dxρ + mobility π ρ * E :=
  rfl

/-- Pointwise evaluation formula for `macroCurrent`. -/
@[simp]
theorem macroCurrent_apply (π : ℝ → ℝ) (E ρ dxρ : ℝ) :
    macroCurrent π E ρ dxρ = -diffusivity π ρ * dxρ + mobility π ρ * E :=
  rfl

private lemma integral_u_cube_mul_exp_eq_radial {π : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ u in Ioi (0 : ℝ), π u * u ^ 3 * Real.exp (-u / ρ) =
      (2 * ρ ^ 4) * ∫ r in Ioi (0 : ℝ), r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2) := by
  let φ : ℝ → ℝ := fun r ↦ ρ * r ^ 2
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact mul_pos hρ (sq_pos_of_pos hr)
    · intro hu
      refine ⟨Real.sqrt (u / ρ), Real.sqrt_pos.mpr (div_pos hu hρ), ?_⟩
      rw [Real.sq_sqrt (div_pos hu hρ).le, mul_div_cancel₀ _ hρ.ne']
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    dsimp [φ] at h
    have hsq : r₁ ^ 2 = r₂ ^ 2 := mul_left_cancel₀ hρ.ne' h
    exact (sq_eq_sq₀ (mem_Ioi.mp hr₁).le (mem_Ioi.mp hr₂).le).mp hsq
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * ρ * r) (Ioi (0 : ℝ)) r := by
    intro r _
    have hd : HasDerivAt φ (2 * ρ * r) r := by
      convert ((hasDerivAt_pow 2 r).const_mul ρ) using 1
      ring
    exact hd.hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
    (fun u ↦ π u * u ^ 3 * Real.exp (-u / ρ))
  rw [hφ_img] at hcov
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hrpos : 0 < r := mem_Ioi.mp hr
  have habs : |2 * ρ * r| = 2 * ρ * r := abs_of_pos (by positivity)
  have hρne : ρ ≠ 0 := hρ.ne'
  simp only [smul_eq_mul, habs, φ]
  have hexp : -(ρ * r ^ 2) / ρ = -r ^ 2 := by
    field_simp [hρne]
  rw [hexp]
  ring

private lemma integrableOn_u_cube_mul_exp {π : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hInt : IntegrableOn (fun r ↦ r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2)) (Ioi (0 : ℝ))) :
    IntegrableOn (fun u ↦ π u * u ^ 3 * Real.exp (-u / ρ)) (Ioi (0 : ℝ)) := by
  let φ : ℝ → ℝ := fun r ↦ ρ * r ^ 2
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact mul_pos hρ (sq_pos_of_pos hr)
    · intro hu
      refine ⟨Real.sqrt (u / ρ), Real.sqrt_pos.mpr (div_pos hu hρ), ?_⟩
      rw [Real.sq_sqrt (div_pos hu hρ).le, mul_div_cancel₀ _ hρ.ne']
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    dsimp [φ] at h
    exact (sq_eq_sq₀ (mem_Ioi.mp hr₁).le (mem_Ioi.mp hr₂).le).mp (mul_left_cancel₀ hρ.ne' h)
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * ρ * r) (Ioi (0 : ℝ)) r := by
    intro r _
    convert ((hasDerivAt_pow 2 r).const_mul ρ).hasDerivWithinAt using 1
    ring
  rw [← hφ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj]
  have hcongr : EqOn (fun r ↦ |2 * ρ * r| • (π (φ r) * (φ r) ^ 3 * Real.exp (-(φ r) / ρ)))
      (fun r ↦ (2 * ρ ^ 4) * (r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2))) (Ioi (0 : ℝ)) := by
    intro r hr
    have hrpos : 0 < r := mem_Ioi.mp hr
    have habs : |2 * ρ * r| = 2 * ρ * r := abs_of_pos (by positivity)
    have hρne : ρ ≠ 0 := hρ.ne'
    simp only [smul_eq_mul, habs, φ]
    have hexp : -(ρ * r ^ 2) / ρ = -r ^ 2 := by field_simp [hρne]
    rw [hexp]
    ring
  have hmul : IntegrableOn (fun r ↦ (2 * ρ ^ 4) * (r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2)))
      (Ioi (0 : ℝ)) := hInt.const_mul (2 * ρ ^ 4)
  exact hmul.congr_fun hcongr.symm measurableSet_Ioi

private lemma integral_Ioo_linear_sq {u : ℝ} (hu : 0 < u) :
    ∫ x in Ioo (0 : ℝ) u, (2 * x - u) ^ 2 = (1 / 3 : ℝ) * u ^ 3 := by
  have hae : (Ioo (0 : ℝ) u : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) u := Ioo_ae_eq_Ioc
  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hu.le]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun t : ℝ ↦ (1 / 6 : ℝ) * (2 * t - u) ^ 3) ((2 * x - u) ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t - u) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const u
    have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * t - u) ^ 3)
        ((3 : ℝ) * (2 * x - u) ^ (3 - 1) * 2) x := hd1.pow 3
    convert hd2.const_mul (1 / 6 : ℝ) using 1
    norm_num
    ring
  have hcont : Continuous fun x : ℝ ↦ (2 * x - u) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)]
  ring

private lemma integral_prod_two_variables {π : ℝ → ℝ} (hπ : Measurable π) {ρ : ℝ} (hρ : 0 < ρ)
    (hInt : IntegrableOn (fun r ↦ r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2)) (Ioi (0 : ℝ)))
    (m : ℕ) (hm : m ≤ 2) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        π (p.1 + p.2) * (p.1 - p.2) ^ m * (p.1 + p.2) ^ (2 - m) * Real.exp (-(p.1 + p.2) / ρ) =
      ∫ u in Ioi (0 : ℝ),
        (π u * u ^ (2 - m) * Real.exp (-u / ρ)) * ∫ x in Ioo (0 : ℝ) u, (2 * x - u) ^ m := by
  let f₂ : ℝ × ℝ → ℝ := fun p ↦
    π (p.1 + p.2) * (p.1 - p.2) ^ m * (p.1 + p.2) ^ (2 - m) * Real.exp (-(p.1 + p.2) / ρ)
  let k : ℝ × ℝ → ℝ := fun q ↦
    π q.2 * (2 * q.1 - q.2) ^ m * q.2 ^ (2 - m) * Real.exp (-q.2 / ρ)
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
  have hT_meas : MeasurableSet T :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hf₂_meas : Measurable f₂ := by
    unfold f₂
    fun_prop
  have hk_meas : Measurable k := by
    unfold k
    fun_prop
  have hInt_h : IntegrableOn (fun u ↦ π u * u ^ 3 * Real.exp (-u / ρ)) (Ioi (0 : ℝ)) :=
    integrableOn_u_cube_mul_exp hρ hInt
  have hk_bound : ∀ {x u : ℝ}, 0 < x → x < u →
      ‖k (x, u)‖ ≤ |π u| * u ^ 2 * Real.exp (-u / ρ) := by
    intro x u hx0 hxu
    have hu : 0 < u := hx0.trans hxu
    have habs : |2 * x - u| ≤ u := by
      rw [abs_le]
      constructor <;> linarith
    have hm_sub : m + (2 - m) = 2 := Nat.add_sub_of_le hm
    calc
      ‖k (x, u)‖ = |π u| * |2 * x - u| ^ m * u ^ (2 - m) * Real.exp (-u / ρ) := by
        simp [k, Real.norm_eq_abs, abs_of_pos hu, abs_of_pos (Real.exp_pos (-u / ρ))]
      _ ≤ |π u| * u ^ m * u ^ (2 - m) * Real.exp (-u / ρ) := by
        gcongr
      _ = |π u| * u ^ 2 * Real.exp (-u / ρ) := by
        rw [mul_assoc (|π u|), ← pow_add, hm_sub]
  have hk_slice_u : ∀ {u : ℝ}, 0 < u → IntegrableOn (fun x ↦ k (x, u)) (Ioo (0 : ℝ) u) := by
    intro u hu
    have hdom : IntegrableOn (fun _ : ℝ ↦ |π u| * u ^ 2 * Real.exp (-u / ρ)) (Ioo (0 : ℝ) u) :=
      integrableOn_const (by simp)
    refine hdom.mono' (hk_meas.comp measurable_prodMk_right).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hk_bound (mem_Ioo.mp hx).1 (mem_Ioo.mp hx).2
  have hk_int_ind : Integrable (T.indicator k) (volume.prod volume) := by
    have hInd_meas : AEStronglyMeasurable (T.indicator k) (volume.prod volume) :=
      (hk_meas.indicator hT_meas).aestronglyMeasurable
    rw [integrable_prod_iff' hInd_meas]
    refine ⟨?_, ?_⟩
    · refine Eventually.of_forall fun u ↦ ?_
      by_cases hu : 0 < u
      · have hslice : (fun x ↦ T.indicator k (x, u)) =
            (Ioo (0 : ℝ) u).indicator (fun x ↦ k (x, u)) := by
          ext x
          simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioo]
        rw [hslice]
        exact (integrable_indicator_iff measurableSet_Ioo).mpr (hk_slice_u hu)
      · have hzero : (fun x ↦ T.indicator k (x, u)) = 0 := by
          ext x
          simp only [T, indicator_apply, mem_ofPred_eq, Pi.zero_apply, ite_eq_right_iff]
          intro hxu
          exact False.elim (hu (hxu.1.trans hxu.2))
        rw [hzero]
        exact integrable_zero _ _ _
    · have hdom_u : IntegrableOn (fun u ↦ |π u| * u ^ 3 * Real.exp (-u / ρ)) (Ioi (0 : ℝ)) := by
        refine IntegrableOn.congr_fun hInt_h.norm (fun u hu ↦ ?_) measurableSet_Ioi
        have hupos : 0 < u := mem_Ioi.mp hu
        simp [Real.norm_eq_abs, abs_of_pos hupos, abs_of_pos (Real.exp_pos (-u / ρ))]
      have hsupp : Function.support (fun u ↦ ∫ x, ‖T.indicator k (x, u)‖) ⊆ Ioi (0 : ℝ) := by
        intro u hu
        rw [Function.mem_support] at hu
        by_contra hle
        rw [mem_Ioi, not_lt] at hle
        apply hu
        have hzero : (fun x ↦ ‖T.indicator k (x, u)‖) = 0 := by
          ext x
          simp only [T, indicator_apply, mem_ofPred_eq, Pi.zero_apply, norm_eq_zero,
            ite_eq_right_iff]
          intro hxu
          exact False.elim (not_lt_of_ge hle (hxu.1.trans hxu.2))
        simp only [Real.norm_eq_abs] at hzero ⊢
        rw [hzero]
        simp
      rw [← integrableOn_iff_integrable_of_support_subset hsupp]
      have haesm_u : AEStronglyMeasurable (fun u ↦ ∫ x, ‖T.indicator k (x, u)‖) volume := by
        have h1 := (((hk_meas.norm.indicator hT_meas).comp
          measurable_swap).aestronglyMeasurable (μ := volume.prod volume)).integral_prod_right'
        simpa [Function.comp_apply, norm_indicator_eq_indicator_norm] using h1
      refine hdom_u.mono' haesm_u.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hupos : 0 < u := mem_Ioi.mp hu
      have hslice : (fun x ↦ ‖T.indicator k (x, u)‖) =
          (Ioo (0 : ℝ) u).indicator (fun x ↦ ‖k (x, u)‖) := by
        ext x
        simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioo]
        split_ifs <;> simp
      rw [hslice, integral_indicator measurableSet_Ioo]
      have hle : ∫ x in Ioo (0 : ℝ) u, ‖k (x, u)‖ ≤
          ∫ _ in Ioo (0 : ℝ) u, |π u| * u ^ 2 * Real.exp (-u / ρ) := by
        refine setIntegral_mono_on (hk_slice_u hupos).norm
          (integrableOn_const (by simp)) measurableSet_Ioo fun x hx ↦ ?_
        exact hk_bound (mem_Ioo.mp hx).1 (mem_Ioo.mp hx).2
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hupos.le), sub_zero, smul_eq_mul] at hle
      have hnorm_pos : 0 ≤ ∫ x in Ioo (0 : ℝ) u, ‖k (x, u)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnorm_pos]
      linarith [show u * (|π u| * u ^ 2 * Real.exp (-u / ρ)) =
        |π u| * u ^ 3 * Real.exp (-u / ρ) by ring]
  have htrans : ∀ {x : ℝ}, 0 < x →
      (IntegrableOn (fun y ↦ f₂ (x, y)) (Ioi (0 : ℝ)) ↔
        IntegrableOn (fun u ↦ k (x, u)) (Ioi x)) ∧
      (∫ y in Ioi (0 : ℝ), f₂ (x, y) = ∫ u in Ioi x, k (x, u)) ∧
      (∫ y in Ioi (0 : ℝ), ‖f₂ (x, y)‖ = ∫ u in Ioi x, ‖k (x, u)‖) := by
    intro x _
    let ψ : ℝ → ℝ := fun y ↦ x + y
    have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi x := by
      ext u
      simp only [mem_image, mem_Ioi, ψ]
      constructor
      · rintro ⟨y, hy, rfl⟩
        linarith
      · intro hu
        exact ⟨u - x, sub_pos.mpr hu, add_sub_cancel x u⟩
    have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ add_left_cancel h
    have hψ_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ 1 (Ioi (0 : ℝ)) y :=
      fun y _ ↦ ((hasDerivAt_id y).const_add x).hasDerivWithinAt
    have hpt_eq : ∀ y : ℝ, (|1| : ℝ) • k (x, ψ y) = f₂ (x, y) := by
      intro y
      simp only [abs_one, one_smul, ψ, k, f₂]
      ring_nf
    refine ⟨?_, ?_, ?_⟩
    · rw [← hψ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hψ_deriv hψ_inj]
      simp_rw [hpt_eq]
    · rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hψ_deriv hψ_inj]
      simp_rw [hpt_eq]
    · rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hψ_deriv hψ_inj]
      have hpt_norm : ∀ y : ℝ, (|1| : ℝ) • ‖k (x, ψ y)‖ = ‖f₂ (x, y)‖ := by
        intro y
        rw [← hpt_eq y]
        simp
      simp_rw [hpt_norm]
  have hk_slice_x : ∀ {x : ℝ}, 0 < x → IntegrableOn (fun u ↦ k (x, u)) (Ioi x) := by
    intro x hx
    have hdom_u : IntegrableOn (fun u ↦ (1 / x) * (|π u| * u ^ 3 * Real.exp (-u / ρ)))
        (Ioi x) := by
      have hsub : IntegrableOn (fun u ↦ (1 / x) * ‖π u * u ^ 3 * Real.exp (-u / ρ)‖) (Ioi x) :=
        IntegrableOn.mono_set (hInt_h.norm.const_mul (1 / x)) (Ioi_subset_Ioi hx.le)
      refine hsub.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hupos : 0 < u := hx.trans (mem_Ioi.mp hu)
      simp [Real.norm_eq_abs, abs_of_pos hupos, abs_of_pos (Real.exp_pos (-u / ρ))]
    refine hdom_u.mono' (hk_meas.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hxu : x < u := mem_Ioi.mp hu
    have hupos : 0 < u := hx.trans hxu
    have hbd := hk_bound hx hxu
    have hux : u ^ 2 ≤ (1 / x) * u ^ 3 := by
      have h1 : x * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hxu.le (sq_nonneg u)
      calc
        u ^ 2 = (1 / x) * (x * u ^ 2) := by field_simp [hx.ne']
        _ ≤ (1 / x) * (u * u ^ 2) := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hx.le)
        _ = (1 / x) * u ^ 3 := by ring
    calc
      ‖k (x, u)‖ ≤ |π u| * u ^ 2 * Real.exp (-u / ρ) := hbd
      _ ≤ |π u| * ((1 / x) * u ^ 3) * Real.exp (-u / ρ) := by gcongr
      _ = (1 / x) * (|π u| * u ^ 3 * Real.exp (-u / ρ)) := by ring
  have hf₂_int : IntegrableOn f₂ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
    change IntegrableOn f₂ S
    rw [Measure.volume_eq_prod, ← integrable_indicator_iff hS_meas]
    rw [integrable_prod_iff (hf₂_meas.indicator hS_meas).aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : 0 < x
      · have hslice : (fun y ↦ S.indicator f₂ (x, y)) =
            (Ioi (0 : ℝ)).indicator (fun y ↦ f₂ (x, y)) := by
          ext y
          simp only [S, indicator_apply, mem_prod, mem_Ioi, hx, true_and]
        rw [hslice]
        exact (integrable_indicator_iff measurableSet_Ioi).mpr ((htrans hx).1.mpr (hk_slice_x hx))
      · have hzero : (fun y ↦ S.indicator f₂ (x, y)) = 0 := by
          ext y
          simp only [S, indicator_apply, mem_prod, mem_Ioi, hx, false_and, ↓reduceIte,
            Pi.zero_apply]
        rw [hzero]
        exact integrable_zero _ _ _
    · have hnorm_int := ((integrable_prod_iff hk_int_ind.norm.aestronglyMeasurable).mp
        hk_int_ind.norm).2
      have heq : (fun x ↦ ∫ y, ‖S.indicator f₂ (x, y)‖) =
          fun x ↦ ∫ u, ‖T.indicator k (x, u)‖ := by
        ext x
        by_cases hx : 0 < x
        · have hs1 : (fun y ↦ ‖S.indicator f₂ (x, y)‖) =
              (Ioi (0 : ℝ)).indicator (fun y ↦ ‖f₂ (x, y)‖) := by
            ext y
            simp only [S, indicator_apply, mem_prod, mem_Ioi, hx, true_and]
            split_ifs <;> simp
          have hs2 : (fun u ↦ ‖T.indicator k (x, u)‖) =
              (Ioi x).indicator (fun u ↦ ‖k (x, u)‖) := by
            ext u
            simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioi, hx, true_and]
            split_ifs <;> simp
          rw [hs1, hs2, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
            (htrans hx).2.2]
        · have hs1 : (fun y ↦ ‖S.indicator f₂ (x, y)‖) = 0 := by
            ext y
            simp [S, hx]
          have hs2 : (fun u ↦ ‖T.indicator k (x, u)‖) = 0 := by
            ext u
            simp [T, hx]
          simp only [Real.norm_eq_abs] at hs1 hs2 ⊢
          rw [hs1, hs2]
      rw [heq]
      simpa using hnorm_int
  have hT_eq : ∫ q in T, k q ∂(volume.prod volume) =
      ∫ q, T.indicator k q ∂(volume.prod volume) :=
    (integral_indicator hT_meas).symm
  have hfub1 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f₂ p = ∫ q in T, k q := by
    rw [Measure.volume_eq_prod, setIntegral_prod f₂ (by rwa [← Measure.volume_eq_prod]),
      hT_eq, integral_prod _ hk_int_ind]
    have hsupp_x : Function.support (fun x ↦ ∫ u, T.indicator k (x, u)) ⊆ Ioi (0 : ℝ) := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hle
      rw [mem_Ioi, not_lt] at hle
      apply hx
      have hzero : (fun u ↦ T.indicator k (x, u)) = 0 := by
        ext u
        simp only [T, indicator_apply, mem_ofPred_eq, Pi.zero_apply, ite_eq_right_iff]
        intro hxu
        exact False.elim (not_lt_of_ge hle hxu.1)
      simp [hzero]
    have hrestrict_x : ∫ x, ∫ u, T.indicator k (x, u) =
        ∫ x in Ioi (0 : ℝ), ∫ u, T.indicator k (x, u) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        by_contra hne
        exact hx (hsupp_x (Function.mem_support.mpr hne))).symm
    rw [hrestrict_x]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hslice : (fun u ↦ T.indicator k (x, u)) = (Ioi x).indicator (fun u ↦ k (x, u)) := by
      ext u
      simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioi, mem_Ioi.mp hx, true_and]
    rw [hslice, integral_indicator measurableSet_Ioi, (htrans (mem_Ioi.mp hx)).2.1]
  have hfub2 : ∫ q in T, k q = ∫ u in Ioi (0 : ℝ),
      (π u * u ^ (2 - m) * Real.exp (-u / ρ)) * ∫ x in Ioo (0 : ℝ) u, (2 * x - u) ^ m := by
    rw [Measure.volume_eq_prod, hT_eq, integral_prod_symm _ hk_int_ind]
    have hsupp : Function.support (fun u ↦ ∫ x, T.indicator k (x, u)) ⊆ Ioi (0 : ℝ) := by
      intro u hu
      rw [Function.mem_support] at hu
      by_contra hle
      rw [mem_Ioi, not_lt] at hle
      apply hu
      have hzero : (fun x ↦ T.indicator k (x, u)) = 0 := by
        ext x
        simp only [T, indicator_apply, mem_ofPred_eq, Pi.zero_apply, ite_eq_right_iff]
        intro hxu
        exact False.elim (not_lt_of_ge hle (hxu.1.trans hxu.2))
      simp [hzero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
      by_contra hne
      exact hu (hsupp (Function.mem_support.mpr hne))]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hslice : (fun x ↦ T.indicator k (x, u)) =
        (Ioo (0 : ℝ) u).indicator (fun x ↦ k (x, u)) := by
      ext x
      simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioo]
    rw [hslice, integral_indicator measurableSet_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    dsimp [k]
    ring
  exact hfub1.trans hfub2

/-- Full change-of-variables derivation of the diffusive gradient current integral
(`\eqref{avecurr4a}` = `\eqref{avecurr5a}` = `-D(\rho) g`). -/
theorem gradCurrentIntegral_eq_diffusivity {π : ℝ → ℝ} (hπ : Measurable π) {ρ : ℝ} (hρ : 0 < ρ)
    (hInt : IntegrableOn (fun r ↦ r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2)) (Ioi (0 : ℝ)))
    (g : ℝ) :
    -(g / (4 * ρ ^ 4)) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        π (p.1 + p.2) * (p.1 - p.2) ^ 2 * Real.exp (-(p.1 + p.2) / ρ) =
      -diffusivity π ρ * g := by
  have h2d := integral_prod_two_variables hπ hρ hInt 2 le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at h2d
  rw [h2d]
  have hinner : ∫ u in Ioi (0 : ℝ),
      (π u * Real.exp (-u / ρ)) * ∫ x in Ioo (0 : ℝ) u, (2 * x - u) ^ 2 =
      (1 / 3 : ℝ) * ∫ u in Ioi (0 : ℝ), π u * u ^ 3 * Real.exp (-u / ρ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [integral_Ioo_linear_sq (mem_Ioi.mp hu)]
    ring
  rw [hinner, integral_u_cube_mul_exp_eq_radial hρ]
  have hρne : ρ ≠ 0 := hρ.ne'
  simp only [diffusivity_apply]
  field_simp [hρne]
  ring

/-- Full change-of-variables derivation of the bulk drift current integral
(`\eqref{avecurr4b}` = `\eqref{avecurr5b}` = `\sigma(\rho) E`). -/
theorem driftCurrentIntegral_eq_mobility {π : ℝ → ℝ} (hπ : Measurable π) {ρ : ℝ} (hρ : 0 < ρ)
    (hInt : IntegrableOn (fun r ↦ r ^ 7 * π (ρ * r ^ 2) * Real.exp (-r ^ 2)) (Ioi (0 : ℝ)))
    (E : ℝ) :
    (E / (6 * ρ ^ 2)) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        π (p.1 + p.2) * (p.1 + p.2) ^ 2 * Real.exp (-(p.1 + p.2) / ρ) =
      mobility π ρ * E := by
  have h2d := integral_prod_two_variables hπ hρ hInt 0 (Nat.zero_le 2)
  simp only [pow_zero, mul_one, Nat.sub_zero] at h2d
  rw [h2d]
  have hinner : ∫ u in Ioi (0 : ℝ),
      (π u * u ^ 2 * Real.exp (-u / ρ)) * ∫ _ in Ioo (0 : ℝ) u, (1 : ℝ) =
      ∫ u in Ioi (0 : ℝ), π u * u ^ 3 * Real.exp (-u / ρ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hupos : 0 < u := mem_Ioi.mp hu
    simp [max_eq_left hupos.le]
    ring
  rw [hinner, integral_u_cube_mul_exp_eq_radial hρ]
  have hρne : ρ ≠ 0 := hρ.ne'
  simp only [mobility_apply]
  field_simp [hρne]
  ring

/-- Einstein-like relation `\sigma(\rho) = 2\rho^2 D(\rho)` relating mobility and diffusivity
(line 309). -/
theorem mobility_eq_two_mul_sq_mul_diffusivity (π : ℝ → ℝ) (ρ : ℝ) :
    mobility π ρ = 2 * ρ ^ 2 * diffusivity π ρ := by
  simp only [mobility_apply, diffusivity_apply]
  ring

/-- In a spatially homogeneous profile (`\partial_x \rho = 0`), the macroscopic current equals
`j = \sigma(\rho) E` (`\eqref{mobiMC}`, line 320). -/
theorem macroCurrent_homogeneous (π : ℝ → ℝ) (E ρ : ℝ) :
    macroCurrent π E ρ 0 = mobility π ρ * E := by
  simp [macroCurrent_apply]

/-- Homogeneous steady-state mobility formula `\sigma(\rho_0) = \langle j \rangle_{\mathrm{st}} / E`
for `E \neq 0` (`\eqref{mobiMC}`, line 322). -/
theorem macroCurrent_homogeneous_div_field (π : ℝ → ℝ) {E : ℝ} (hE : E ≠ 0) (ρ : ℝ) :
    macroCurrent π E ρ 0 / E = mobility π ρ := by
  rw [macroCurrent_homogeneous, mul_div_cancel_right₀ _ hE]

/-! ### Power-Law Collision Kernel and Explicit Transport Coefficients -/

/-- Power-law microscopic collision rate kernel
`\pi(\nu) = \frac{2}{\Gamma(\beta + 3)} \nu^\beta` (`\eqref{pifunc}`). -/
@[expose] def powerLawKernel (β ν : ℝ) : ℝ :=
  (2 / Real.Gamma (β + 3)) * ν ^ β

/-- Definitional equation for `powerLawKernel`. -/
theorem powerLawKernel_def :
    powerLawKernel = fun β ν ↦ (2 / Real.Gamma (β + 3)) * ν ^ β :=
  rfl

/-- Pointwise evaluation formula for `powerLawKernel`. -/
@[simp]
theorem powerLawKernel_apply (β ν : ℝ) :
    powerLawKernel β ν = (2 / Real.Gamma (β + 3)) * ν ^ β :=
  rfl

/-- At `\beta = 0`, the power-law kernel reduces to the unit constant rate of the linear KMP
model (line 331). -/
theorem powerLawKernel_zero (ν : ℝ) :
    powerLawKernel 0 ν = 1 := by
  have hg : Real.Gamma ((0 : ℝ) + 3) = 2 := by
    have h3 : (0 : ℝ) + 3 = ((2 : ℕ) + 1 : ℝ) := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [powerLawKernel_apply, hg]
  simp

/-- Positivity of the power-law kernel for `\beta > -3` and `\nu > 0`. -/
theorem powerLawKernel_pos {β ν : ℝ} (hβ : -3 < β) (hν : 0 < ν) :
    0 < powerLawKernel β ν := by
  have hβ3 : 0 < β + 3 := by linarith
  exact mul_pos (div_pos two_pos (Real.Gamma_pos_of_pos hβ3)) (Real.rpow_pos_of_pos hν β)

private lemma integral_rpow_seven_add_two_mul_exp_neg_sq {β : ℝ} (hβ : -3 < β) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * β + 7) * Real.exp (-r ^ 2) =
      (1 / 2 : ℝ) * Real.Gamma (β + 4) := by
  let ψ : ℝ → ℝ := fun r ↦ r ^ 2
  have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, ψ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact sq_pos_of_pos hr
    · intro hu
      exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
  have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    exact (sq_eq_sq₀ (mem_Ioi.mp hr₁).le (mem_Ioi.mp hr₂).le).mp h
  have hψ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (2 * r) (Ioi (0 : ℝ)) r := by
    intro r _
    convert (hasDerivAt_pow 2 r).hasDerivWithinAt using 1
    ring
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj
    (fun u ↦ u ^ ((β + 4) - 1) * Real.exp (-(1 * u)))
  rw [hψ_img, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < β + 4) zero_lt_one] at hcov
  have hlhs : ∫ r in Ioi (0 : ℝ), |2 * r| • ((ψ r) ^ ((β + 4) - 1) * Real.exp (-(1 * ψ r))) =
      2 * ∫ r in Ioi (0 : ℝ), r ^ (2 * β + 7) * Real.exp (-r ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    have habs : |2 * r| = 2 * r := abs_of_pos (by positivity)
    simp only [smul_eq_mul, habs, one_mul, ψ]
    have hp1 : (r ^ 2) ^ ((β + 4) - 1) = r ^ (2 * ((β + 4) - 1)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le]
      norm_num
    rw [hp1]
    have hexp_eq : 2 * ((β + 4) - 1) + 1 = 2 * β + 7 := by ring
    calc
      2 * r * (r ^ (2 * ((β + 4) - 1)) * Real.exp (-r ^ 2))
        = 2 * ((r ^ (1 : ℝ) * r ^ (2 * ((β + 4) - 1))) * Real.exp (-r ^ 2)) := by
          rw [Real.rpow_one]
          ring
      _ = 2 * (r ^ (2 * β + 7) * Real.exp (-r ^ 2)) := by
          rw [← Real.rpow_add hrpos, add_comm (1 : ℝ), hexp_eq]
  rw [hlhs] at hcov
  linarith [show ((1 / 1 : ℝ) ^ (β + 4)) * Real.Gamma (β + 4) = Real.Gamma (β + 4) by simp]

/-- Explicit diffusivity `D(\rho) = \frac{\beta + 3}{6} \rho^\beta` for the power-law collision
kernel (`\eqref{coeffs}`). -/
theorem diffusivity_powerLawKernel {β ρ : ℝ} (hβ : -3 < β) (hρ : 0 < ρ) :
    diffusivity (powerLawKernel β) ρ = ((β + 3) / 6) * ρ ^ β := by
  have hfn : EqOn (fun r ↦ r ^ 7 * powerLawKernel β (ρ * r ^ 2) * Real.exp (-r ^ 2))
      (fun r ↦ ((2 / Real.Gamma (β + 3)) * ρ ^ β) * (r ^ (2 * β + 7) * Real.exp (-r ^ 2)))
      (Ioi (0 : ℝ)) := by
    intro r hr
    have hrpos : 0 < r := mem_Ioi.mp hr
    simp only [powerLawKernel_apply]
    rw [Real.mul_rpow hρ.le (sq_nonneg r)]
    have hp : (r ^ 2) ^ β = r ^ (2 * β) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le]
      norm_num
    rw [hp]
    have h7 : r ^ (7 : ℕ) * r ^ (2 * β) = r ^ (2 * β + 7) := by
      rw [← Real.rpow_natCast r 7, ← Real.rpow_add hrpos]
      congr 1
      norm_num
      ring
    calc
      r ^ 7 * ((2 / Real.Gamma (β + 3)) * (ρ ^ β * r ^ (2 * β))) * Real.exp (-r ^ 2)
        = ((2 / Real.Gamma (β + 3)) * ρ ^ β) *
            ((r ^ (7 : ℕ) * r ^ (2 * β)) * Real.exp (-r ^ 2)) := by
          ring
      _ = ((2 / Real.Gamma (β + 3)) * ρ ^ β) * (r ^ (2 * β + 7) * Real.exp (-r ^ 2)) := by
          rw [h7]
  rw [diffusivity_apply, setIntegral_congr_fun measurableSet_Ioi hfn, integral_const_mul,
    integral_rpow_seven_add_two_mul_exp_neg_sq hβ]
  have hβ3 : β + 3 ≠ 0 := by linarith
  have hγ : Real.Gamma (β + 4) = (β + 3) * Real.Gamma (β + 3) := by
    have h4 : β + 4 = (β + 3) + 1 := by ring
    rw [h4, Real.Gamma_add_one hβ3]
  have hγne : Real.Gamma (β + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hγ]
  field_simp [hγne]

/-- Explicit mobility `\sigma(\rho) = \frac{\beta + 3}{3} \rho^{\beta + 2}` for the power-law
collision kernel (`\eqref{coeffs}`). -/
theorem mobility_powerLawKernel {β ρ : ℝ} (hβ : -3 < β) (hρ : 0 < ρ) :
    mobility (powerLawKernel β) ρ = ((β + 3) / 3) * ρ ^ (β + 2) := by
  rw [mobility_eq_two_mul_sq_mul_diffusivity, diffusivity_powerLawKernel hβ hρ,
    Real.rpow_add hρ]
  have h2 : ρ ^ (2 : ℝ) = ρ ^ 2 := Real.rpow_two ρ
  rw [h2]
  ring

/-- Special case `\beta = 0` (linear KMP model): `D(\rho) = 1/2` (line 331). -/
theorem diffusivity_powerLawKernel_zero {ρ : ℝ} (hρ : 0 < ρ) :
    diffusivity (powerLawKernel 0) ρ = 1 / 2 := by
  rw [diffusivity_powerLawKernel (by norm_num) hρ]
  norm_num

/-- Special case `\beta = 0` (linear KMP model): `\sigma(\rho) = \rho^2` (line 331). -/
theorem mobility_powerLawKernel_zero {ρ : ℝ} (hρ : 0 < ρ) :
    mobility (powerLawKernel 0) ρ = ρ ^ 2 := by
  rw [mobility_powerLawKernel (by norm_num) hρ]
  have h2 : ρ ^ ((0 : ℝ) + 2) = ρ ^ 2 := by
    simp
  rw [h2]
  norm_num

end

end Papers.arxiv_2607_07325
