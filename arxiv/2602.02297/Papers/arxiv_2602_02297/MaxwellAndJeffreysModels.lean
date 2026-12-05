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

public import Papers.arxiv_2602_02297.CorrespondencePrinciple
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Maxwell and Jeffreys Rheological Models for Brownian Motion

Formalizes the relaxation kernels, third-order constitutive differential equations, Fourier-domain
constitutive derivations, complex dynamic moduli, complex dynamic fluidities, closed-form power
spectral densities, and asymptotic/specialization limits for Brownian motion in Maxwell and
Jeffreys viscoelastic fluids connected in parallel with an inerter (equations (35)–(51) and
Figures 1, 5, 6, and 7 of Nicos Makris, *Spectral Analysis of Brownian Motion with its
Rheological Analogues*, `arXiv:2602.02297v1`):

1. **Maxwell fluid + parallel inerter** (Eqs. (20), (35)–(42), Figs. 1 & 5): relaxation modulus
   and kernel, Fourier-integral derivation of `𝒢_{ve}(ω)` and Stokes impedance `𝒵(ω)`, third-order
   constitutive ODE with genuine `HasDerivAt` differentiation, Fourier-transform derivation of
   `𝒢(ω)`, correspondence equivalence, full complex fluidity `φ(ω)` (with repaired imaginary part),
   closed-form PSD, and high-stiffness Newtonian limit `G → ∞`.
2. **Jeffreys fluid + parallel inerter** (Eqs. (43)–(51), Figs. 6 & 7): Eq. (43) viscous-plus-
   Maxwell modulus decomposition and Fourier representation of `𝒢_{ve}(ω)`, three-branch
   constitutive ODE with genuine `HasDerivAt` differentiation, Fourier-transform derivation of
   `G(ω)`, correspondence equivalence, complex fluidity `φ(ω)`, closed-form PSD, and `ξ = 0`
   Maxwell fluid specialization.

## Main declarations

* `Papers.arxiv_2602_02297.maxwellRelaxationModulus`,
  `Papers.arxiv_2602_02297.causalMaxwellRelaxationKernel`,
  `Papers.arxiv_2602_02297.maxwellMaterialModulus_eq_fourier`,
  `Papers.arxiv_2602_02297.maxwellImpedance_eq_fourier`,
  `Papers.arxiv_2602_02297.maxwellImpedance_eq_two_pi_mul_fromKernel`,
  `Papers.arxiv_2602_02297.maxwellInerter_constitutive_ode`,
  `Papers.arxiv_2602_02297.twoSidedFourier_maxwellInerter_ode`,
  `Papers.arxiv_2602_02297.maxwellInerterModulus_eq_parallel`,
  `Papers.arxiv_2602_02297.maxwellInerterFluidity_eq`,
  `Papers.arxiv_2602_02297.maxwellInerterFluidity_re`,
  `Papers.arxiv_2602_02297.maxwellInerterPSD_eq`,
  `Papers.arxiv_2602_02297.tendsto_maxwellInerterPSD_atTop`.
* `Papers.arxiv_2602_02297.jeffreysMaterialModulus_eq_viscous_add_maxwell`,
  `Papers.arxiv_2602_02297.jeffreysMaterialModulus_eq_fourier`,
  `Papers.arxiv_2602_02297.jeffreysInerter_constitutive_ode`,
  `Papers.arxiv_2602_02297.twoSidedFourier_jeffreysInerter_ode`,
  `Papers.arxiv_2602_02297.jeffreysInerterModulus_eq_parallel`,
  `Papers.arxiv_2602_02297.jeffreysInerterFluidity_eq`,
  `Papers.arxiv_2602_02297.jeffreysInerterPSD_eq`,
  `Papers.arxiv_2602_02297.jeffreysInerterPSD_zero_solvent`.

## Source correspondence

* Eq. (20) & Eq. (35): `maxwellRelaxationModulus`, `maxwellRelaxationKernel`,
  `causalMaxwellRelaxationKernel`, `maxwellMaterialModulus`,
  `maxwellMaterialModulus_eq_fourier`, `maxwellImpedance_eq_fourier`,
  `maxwellImpedance_eq_two_pi_mul_fromKernel`.
* Eqs. (36)–(39): `maxwellInerter_constitutive_ode`.
* Eq. (40): `maxwellInerterModulus`, `twoSidedFourier_maxwellInerter_ode`,
  `maxwellInerterModulus_eq_parallel`.
* Eq. (41): `maxwellInerterFluidity_eq`, `maxwellInerterFluidity_re`.
* Eq. (42) & Fig. 1: `maxwellInerterPSD_eq`, `tendsto_maxwellInerterPSD_atTop`.
* Eq. (43): `jeffreysMaterialModulus`, `jeffreysMaterialModulus_eq_viscous_add_maxwell`,
  `jeffreysMaterialModulus_eq_fourier`.
* Eqs. (44)–(48): `jeffreysInerter_constitutive_ode`.
* Eq. (49): `jeffreysInerterModulus`, `twoSidedFourier_jeffreysInerter_ode`,
  `jeffreysInerterModulus_eq_parallel`.
* Eq. (50): `jeffreysInerterFluidity_eq`.
* Eq. (51) & Fig. 7: `jeffreysInerterPSD_eq`, `jeffreysInerterPSD_zero_solvent`.

## Formalization notes

* In Eq. (20) (line 276), `networkImpedanceFromKernel` carries the printed `1 / (2π)` normalization
  `(1 / 2π) ∫_{-∞}^{∞} ζ(t) exp(-iωt) dt`, whereas `networkImpedance` (`6πR 𝒢_{ve}(ω) / (iω)`)
  matches the unnormalized Fourier evaluation in Eq. (20) + Eq. (35)
  (`maxwellImpedance_eq_fourier`, related by `2π` in `maxwellImpedance_eq_two_pi_mul_fromKernel`).
* In Eq. (41), line 715 of the source writes the numerator of `φ(ω)` as
  `τω_R⁴ + iω(ω_R² - ω²)`, omitting the term `-ω(ω_R τ)² ω_R²` in the imaginary part;
  `maxwellInerterFluidity_eq` establishes both the unsimplified ratio and the exact expanded form,
  and the real part `τω_R⁴` used to derive the power spectral density Eq. (42) is exact
  (`maxwellInerterFluidity_re`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Papers.arxiv_2602_02297

private lemma complex_div_linear_re (a b c d : ℝ) :
    (((a : ℂ) + Complex.I * b) / ((c : ℂ) + Complex.I * d)).re =
      (a * c + b * d) / (c ^ 2 + d ^ 2) := by
  rw [Complex.div_re]
  simp [Complex.normSq_apply]
  ring

private lemma one_add_I_mul_ofReal_ne_zero (x : ℝ) :
    (1 : ℂ) + Complex.I * (x : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre

private lemma twoSidedFourier_firstOrder_lhs (c : ℝ) {σ σ' : ℝ → ℝ} (ω : ℝ)
    (hσ : ∀ t, HasDerivAt σ (σ' t) t)
    (hσ_top : Tendsto σ atTop (𝓝 0)) (hσ_bot : Tendsto σ atBot (𝓝 0))
    (hσ_int : Integrable σ) (hσ'_int : Integrable σ') :
    twoSidedFourier (fun t ↦ σ t + c * σ' t) ω =
      (1 + Complex.I * ω * c) * twoSidedFourier σ ω := by
  rw [twoSidedFourier_add hσ_int (hσ'_int.const_mul c), twoSidedFourier_const_mul,
    twoSidedFourier_deriv ω hσ hσ_top hσ_bot hσ_int hσ'_int]
  ring

private lemma twoSidedFourier_thirdOrder_rhs (a b c : ℝ) {γ γ' γ'' γ''' : ℝ → ℝ} (ω : ℝ)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hγ'' : ∀ t, HasDerivAt γ'' (γ''' t) t)
    (htop : Tendsto γ atTop (𝓝 0)) (hbot : Tendsto γ atBot (𝓝 0))
    (htop' : Tendsto γ' atTop (𝓝 0)) (hbot' : Tendsto γ' atBot (𝓝 0))
    (htop'' : Tendsto γ'' atTop (𝓝 0)) (hbot'' : Tendsto γ'' atBot (𝓝 0))
    (hγ_int : Integrable γ) (hγ'_int : Integrable γ')
    (hγ''_int : Integrable γ'') (hγ'''_int : Integrable γ''') :
    twoSidedFourier (fun t ↦ a * γ' t + b * γ'' t + c * γ''' t) ω =
      Complex.I * ω * ((a : ℂ) + Complex.I * ω * b - c * (ω : ℂ) ^ 2) *
        twoSidedFourier γ ω := by
  have h1 : Integrable (fun t ↦ a * γ' t) := hγ'_int.const_mul a
  have h2 : Integrable (fun t ↦ b * γ'' t) := hγ''_int.const_mul b
  have h3 : Integrable (fun t ↦ c * γ''' t) := hγ'''_int.const_mul c
  have h12 : Integrable (fun t ↦ a * γ' t + b * γ'' t) := h1.add h2
  rw [twoSidedFourier_add h12 h3, twoSidedFourier_add h1 h2,
    twoSidedFourier_const_mul, twoSidedFourier_const_mul, twoSidedFourier_const_mul,
    twoSidedFourier_deriv ω hγ htop hbot hγ_int hγ'_int,
    twoSidedFourier_second_deriv ω hγ hγ' htop hbot htop' hbot' hγ_int hγ'_int hγ''_int,
    twoSidedFourier_third_deriv ω hγ hγ' hγ'' htop hbot htop' hbot' htop'' hbot''
      hγ_int hγ'_int hγ''_int hγ'''_int]
  rw [show Complex.I * ω * ((a : ℂ) + Complex.I * ω * b - c * (ω : ℂ) ^ 2) =
      Complex.I * ω * a + Complex.I ^ 2 * (ω : ℂ) ^ 2 * b -
        Complex.I * (ω : ℂ) ^ 3 * c by ring, Complex.I_sq]
  ring

/-! ### 1. Maxwell Fluid + Parallel Inerter (Eqs. (35)–(42), Figs. 1 & 5) -/

/-- Relaxation modulus `G_{ve}(t) = G exp(-(G / η) t)` of a Maxwell viscoelastic fluid with
shear modulus `G` and shear viscosity `η` (Eq. (35)). -/
@[expose] def maxwellRelaxationModulus (G η t : ℝ) : ℝ :=
  G * Real.exp (-(G / η) * t)

/-- Memory friction kernel `ζ(t) = 6πR G_{ve}(t)` for a sphere of radius `R` in a Maxwell
fluid (Eq. (35)). -/
@[expose] def maxwellRelaxationKernel (R G η t : ℝ) : ℝ :=
  6 * Real.pi * R * maxwellRelaxationModulus G η t

/-- Causal Maxwell memory friction kernel `ζ(t) = 6πR G_{ve}(t) 1_{t > 0}`, vanishing for
`t ≤ 0` (Eqs. (20) and (35)). -/
@[expose] def causalMaxwellRelaxationKernel (R G η t : ℝ) : ℝ :=
  if 0 < t then maxwellRelaxationKernel R G η t else 0

/-- Complex dynamic modulus `𝒢_{ve}(ω) = iωη / (1 + iω(η/G))` of a Maxwell fluid. -/
@[expose] def maxwellMaterialModulus (G η ω : ℝ) : ℂ :=
  (Complex.I * ω * η) / (1 + Complex.I * ω * (η / G))

theorem maxwellRelaxationModulus_def (G η t : ℝ) :
    maxwellRelaxationModulus G η t = G * Real.exp (-(G / η) * t) := rfl

theorem maxwellRelaxationKernel_def (R G η t : ℝ) :
    maxwellRelaxationKernel R G η t = 6 * Real.pi * R * maxwellRelaxationModulus G η t := rfl

theorem causalMaxwellRelaxationKernel_def (R G η t : ℝ) :
    causalMaxwellRelaxationKernel R G η t =
      if 0 < t then maxwellRelaxationKernel R G η t else 0 := rfl

theorem maxwellMaterialModulus_def (G η ω : ℝ) :
    maxwellMaterialModulus G η ω = (Complex.I * ω * η) / (1 + Complex.I * ω * (η / G)) := rfl

/-- Fourier-integral derivation of the Maxwell complex dynamic modulus
`𝒢_{ve}(ω) = iω ∫_{0}^{∞} G_{ve}(t) exp(-iωt) dt` from the relaxation modulus
`G_{ve}(t) = G exp(-(G/η)t)` (Eq. (35)). -/
theorem maxwellMaterialModulus_eq_fourier {G η : ℝ} (hG : 0 < G) (hη : 0 < η) (ω : ℝ) :
    maxwellMaterialModulus G η ω =
      (Complex.I * ω) * unnormalizedOneSidedFourier (maxwellRelaxationModulus G η) ω := by
  rw [maxwellMaterialModulus_def, unnormalizedOneSidedFourier_def]
  have h_integrand : ∀ t : ℝ,
      (maxwellRelaxationModulus G η t : ℂ) * Complex.exp (-Complex.I * ω * t) =
        (G : ℂ) * Complex.exp ((-(G / η : ℂ) - Complex.I * ω) * t) := fun t ↦ by
    rw [maxwellRelaxationModulus_def]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ h_integrand t, integral_const_mul]
  have hre_eq : (-(G / η : ℂ) - Complex.I * ω).re = -(G / η) := by
    rw [← Complex.ofReal_div]
    simp [Complex.sub_re, Complex.mul_re]
  have hre : (-(G / η : ℂ) - Complex.I * ω).re < 0 := by
    rw [hre_eq]
    linarith [div_pos hG hη]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hG_c : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG.ne'
  have hη_c : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hden1 : (1 : ℂ) + Complex.I * ω * ((η : ℂ) / G) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * ω * ((η : ℂ) / G) =
        1 + Complex.I * ((ω * (η / G) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  have hden2 : -(G / η : ℂ) - Complex.I * ω ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.re h0
    rw [hre_eq, Complex.zero_re] at him
    linarith [div_pos hG hη]
  field_simp
  rw [show (-(G : ℂ) - Complex.I * ω * η : ℂ) = -(G + Complex.I * ω * η) by ring,
    div_neg, neg_neg]

/-- Frequency-domain generalized Stokes impedance of a Maxwell fluid expressed as the one-sided
Fourier transform of its relaxation kernel `ζ(t) = 6πR G_{ve}(t)` for `ω ≠ 0` (Eq. (20) and
Eq. (35)). -/
theorem maxwellImpedance_eq_fourier {R G η ω : ℝ} (hG : 0 < G) (hη : 0 < η) (hω : ω ≠ 0) :
    networkImpedance R (maxwellMaterialModulus G η) ω =
      unnormalizedOneSidedFourier (maxwellRelaxationKernel R G η) ω := by
  rw [networkImpedance_def, complexDynamicViscosity_def,
    maxwellMaterialModulus_eq_fourier hG hη ω, unnormalizedOneSidedFourier_def,
    unnormalizedOneSidedFourier_def]
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  rw [mul_div_cancel_left₀ _ hIω]
  have hpt : ∀ t : ℝ,
      (maxwellRelaxationKernel R G η t : ℂ) * Complex.exp (-Complex.I * ω * t) =
        (6 * Real.pi * R : ℂ) *
          ((maxwellRelaxationModulus G η t : ℂ) * Complex.exp (-Complex.I * ω * t)) := fun t ↦ by
    rw [maxwellRelaxationKernel_def]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpt t, integral_const_mul]

/-- Relation between the generalized Stokes impedance `networkImpedance` and the
`(1 / 2π)`-normalized kernel-integral impedance `networkImpedanceFromKernel` for the causal
Maxwell relaxation kernel (Eq. (20) and Eq. (35)). -/
theorem maxwellImpedance_eq_two_pi_mul_fromKernel {R G η ω : ℝ}
    (hG : 0 < G) (hη : 0 < η) (hω : ω ≠ 0) :
    networkImpedance R (maxwellMaterialModulus G η) ω =
      (2 * Real.pi : ℂ) * networkImpedanceFromKernel (causalMaxwellRelaxationKernel R G η) ω := by
  have hcausal : ∀ t ≤ (0 : ℝ), causalMaxwellRelaxationKernel R G η t = 0 := fun t ht ↦ by
    rw [causalMaxwellRelaxationKernel_def, ite_eq_right_iff]
    exact fun hlt ↦ absurd hlt (not_lt.mpr ht)
  have ha : -(G / η) < 0 := neg_neg_of_pos (div_pos hG hη)
  have hζ : IntegrableOn (causalMaxwellRelaxationKernel R G η) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi ha 0).const_mul (6 * Real.pi * R * G))
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [causalMaxwellRelaxationKernel_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp ht) h,
      maxwellRelaxationKernel_def, maxwellRelaxationModulus_def]
    ring
  have hunnorm :
      unnormalizedOneSidedFourier (causalMaxwellRelaxationKernel R G η) ω =
        unnormalizedOneSidedFourier (maxwellRelaxationKernel R G η) ω := by
    rw [unnormalizedOneSidedFourier_def, unnormalizedOneSidedFourier_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [causalMaxwellRelaxationKernel_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp ht) h]
  exact networkImpedance_eq_two_pi_mul_fromKernel_of_causal hcausal hζ
    ((maxwellImpedance_eq_fourier hG hη hω).trans hunnorm.symm)

/-- Elimination of the internal Maxwell stress `τ₁` from the parallel connection of a Maxwell
element (`τ₁ + (η/G) dτ₁/dt = η γ'`, Eq. (36)) and an inerter (`τ₂ = m_R γ''`, Eq. (37))
yields the third-order constitutive differential equation (Eqs. (38)–(39)). -/
theorem maxwellInerter_constitutive_ode {G η mR : ℝ}
    (hG : G ≠ 0) (hη : η ≠ 0) (hmR : mR ≠ 0)
    {τ₁ τ₂ γ' γ'' γ''' : ℝ → ℝ} (t : ℝ)
    (hτ₁ : DifferentiableAt ℝ τ₁ t)
    (hγ'' : HasDerivAt γ'' (γ''' t) t)
    (hmaxwell : τ₁ t + (η / G) * deriv τ₁ t = η * γ' t)
    (hinerter : ∀ s, τ₂ s = mR * γ'' s) :
    HasDerivAt (fun s ↦ τ₁ s + τ₂ s) (deriv τ₁ t + mR * γ''' t) t ∧
    (τ₁ t + τ₂ t) + (η / G) * deriv (fun s ↦ τ₁ s + τ₂ s) t =
      η * γ' t + mR * γ'' t + (η * mR / G) * γ''' t ∧
    (τ₁ t + τ₂ t) + (1 / ((mR / η) * (G / mR))) * deriv (fun s ↦ τ₁ s + τ₂ s) t =
      mR * ((1 / (mR / η)) * γ' t + γ'' t + (1 / ((mR / η) * (G / mR))) * γ''' t) := by
  have hτ₂ : HasDerivAt τ₂ (mR * γ''' t) t := by
    rw [show τ₂ = fun s ↦ mR * γ'' s from funext hinerter]
    exact hγ''.const_mul mR
  have hτ : HasDerivAt (fun s ↦ τ₁ s + τ₂ s) (deriv τ₁ t + mR * γ''' t) t :=
    hτ₁.hasDerivAt.add hτ₂
  have hderiv_sum : deriv (fun s ↦ τ₁ s + τ₂ s) t = deriv τ₁ t + mR * γ''' t := hτ.deriv
  have heq38 : (τ₁ t + τ₂ t) + (η / G) * deriv (fun s ↦ τ₁ s + τ₂ s) t =
      η * γ' t + mR * γ'' t + (η * mR / G) * γ''' t := by
    rw [hderiv_sum, hinerter t]
    linear_combination hmaxwell
  have hmRη : mR / η ≠ 0 := div_ne_zero hmR hη
  have hGmR : G / mR ≠ 0 := div_ne_zero hG hmR
  refine ⟨hτ, heq38, ?_⟩
  have h1 : 1 / ((mR / η) * (G / mR)) = η / G := by field_simp
  rw [h1, heq38]
  field_simp

/-- Complex dynamic modulus of the parallel Maxwell–inerter network (Eq. (40)):
`𝒢(ω) = m_R iω (1/τ + iω - ω² / (τ ω_R²)) / (1 + iω / (τ ω_R²))`. -/
@[expose] def maxwellInerterModulus (mR τ ωRSq ω : ℝ) : ℂ :=
  (mR : ℂ) *
    (Complex.I * ω * ((1 / (τ : ℂ)) + Complex.I * ω - (ω : ℂ) ^ 2 / (τ * ωRSq))) /
    (1 + Complex.I * ω / (τ * ωRSq))

theorem maxwellInerterModulus_def (mR τ ωRSq ω : ℝ) :
    maxwellInerterModulus mR τ ωRSq ω =
      (mR : ℂ) *
        (Complex.I * ω * ((1 / (τ : ℂ)) + Complex.I * ω - (ω : ℂ) ^ 2 / (τ * ωRSq))) /
        (1 + Complex.I * ω / (τ * ωRSq)) := rfl

/-- Frequency-domain constitutive relation `ℱ{τ}(ω) = 𝒢(ω) ℱ{γ}(ω)` derived by taking the
two-sided Fourier transform of the third-order Maxwell–inerter ODE Eq. (39) (Eq. (40)). -/
theorem twoSidedFourier_maxwellInerter_ode {mR τ ωRSq : ℝ} (hτ : 0 < τ) (hωR : 0 < ωRSq)
    {σ σ' γ γ' γ'' γ''' : ℝ → ℝ} (ω : ℝ)
    (hσ : ∀ t, HasDerivAt σ (σ' t) t)
    (hσ_top : Tendsto σ atTop (𝓝 0)) (hσ_bot : Tendsto σ atBot (𝓝 0))
    (hσ_int : Integrable σ) (hσ'_int : Integrable σ')
    (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hγ'' : ∀ t, HasDerivAt γ'' (γ''' t) t)
    (hγ_top : Tendsto γ atTop (𝓝 0)) (hγ_bot : Tendsto γ atBot (𝓝 0))
    (hγ'_top : Tendsto γ' atTop (𝓝 0)) (hγ'_bot : Tendsto γ' atBot (𝓝 0))
    (hγ''_top : Tendsto γ'' atTop (𝓝 0)) (hγ''_bot : Tendsto γ'' atBot (𝓝 0))
    (hγ_int : Integrable γ) (hγ'_int : Integrable γ')
    (hγ''_int : Integrable γ'') (hγ'''_int : Integrable γ''')
    (hode : ∀ t, σ t + (1 / (τ * ωRSq)) * σ' t =
      mR * ((1 / τ) * γ' t + γ'' t + (1 / (τ * ωRSq)) * γ''' t)) :
    twoSidedFourier σ ω = maxwellInerterModulus mR τ ωRSq ω * twoSidedFourier γ ω := by
  have hode' : ∀ t, σ t + (1 / (τ * ωRSq)) * σ' t =
      mR * ((1 / τ) * γ' t + 1 * γ'' t + (1 / (τ * ωRSq)) * γ''' t) := fun t ↦ by
    simpa [one_mul] using hode t
  have hfour := congrArg (fun f : ℝ → ℝ ↦ twoSidedFourier f ω) (funext hode')
  rw [twoSidedFourier_firstOrder_lhs (1 / (τ * ωRSq)) ω hσ hσ_top hσ_bot hσ_int hσ'_int,
    twoSidedFourier_const_mul,
    twoSidedFourier_thirdOrder_rhs (1 / τ) 1 (1 / (τ * ωRSq)) ω hγ hγ' hγ''
      hγ_top hγ_bot hγ'_top hγ'_bot hγ''_top hγ''_bot hγ_int hγ'_int hγ''_int hγ'''_int] at hfour
  have hD : (1 : ℂ) + Complex.I * ω / (τ * ωRSq) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * ω / (τ * ωRSq) =
        1 + Complex.I * ((ω / (τ * ωRSq) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hωR_ne : (ωRSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωR.ne'
  rw [maxwellInerterModulus_def, div_mul_eq_mul_div, eq_div_iff hD]
  push_cast at hfour ⊢
  linear_combination hfour

/-- Equivalence between the third-order network modulus (Eq. (40)) and the viscous–viscoelastic
correspondence modulus `𝒢_{ve}(ω) - m_R ω²` for `τ = m_R / η` and `ω_R² = G / m_R`. -/
theorem maxwellInerterModulus_eq_parallel {G η mR : ℝ}
    (hG : 0 < G) (hη : 0 < η) (hmR : 0 < mR) (ω : ℝ) :
    maxwellInerterModulus mR (mR / η) (G / mR) ω =
      parallelInerterModulus (maxwellMaterialModulus G η) mR ω := by
  rw [maxwellInerterModulus_def, parallelInerterModulus_def, maxwellMaterialModulus_def]
  have hmR_ne : mR ≠ 0 := hmR.ne'
  have hη_ne : η ≠ 0 := hη.ne'
  have hG_ne : G ≠ 0 := hG.ne'
  have hden_lhs : (1 : ℂ) + Complex.I * (ω : ℂ) /
      (((mR / η : ℝ) : ℂ) * ((G / mR : ℝ) : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * (ω : ℂ) / (((mR / η : ℝ) : ℂ) * ((G / mR : ℝ) : ℂ)) =
        1 + Complex.I * ((ω / ((mR / η) * (G / mR)) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  have hden_rhs : (1 : ℂ) + Complex.I * (ω : ℂ) * ((η : ℂ) / (G : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * (ω : ℂ) * ((η : ℂ) / (G : ℂ)) =
        1 + Complex.I * ((ω * (η / G) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  rw [div_sub' hden_rhs, div_eq_div_iff hden_lhs hden_rhs]
  have hmR_c : (mR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR_ne
  have hη_c : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_ne
  have hG_c : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG_ne
  push_cast
  field_simp
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  apply Complex.ext <;> simp [-Complex.ofReal_pow, -Complex.ofReal_mul] <;> ring

/-- Complex dynamic fluidity `φ(ω) = iω / 𝒢(ω)` of the parallel Maxwell–inerter network for
`ω ≠ 0` (Eq. (41), giving both the unsimplified ratio and the exact real-and-imaginary expansion
including `-ω (ω_R τ)² ω_R²` in the imaginary part). -/
theorem maxwellInerterFluidity_eq {mR τ ωRSq ω : ℝ}
    (hmR : 0 < mR) (hτ : 0 < τ) (hωR : 0 < ωRSq) (hω : ω ≠ 0) :
    complexDynamicFluidity (maxwellInerterModulus mR τ ωRSq) ω =
      (1 / (mR : ℂ)) *
        ((1 + Complex.I * ω / (τ * ωRSq)) /
          ((1 / (τ : ℂ)) + Complex.I * ω - (ω : ℂ) ^ 2 / (τ * ωRSq))) ∧
    complexDynamicFluidity (maxwellInerterModulus mR τ ωRSq) ω =
      (1 / (mR : ℂ)) *
        ((((τ * ωRSq ^ 2 : ℝ) : ℂ) +
            Complex.I * ((ω * (ωRSq - ω ^ 2 - (ωRSq * τ) ^ 2) : ℝ) : ℂ)) /
          (((ωRSq - ω ^ 2) ^ 2 + (ω * τ) ^ 2 * ωRSq ^ 2 : ℝ) : ℂ)) := by
  rw [complexDynamicFluidity_def, maxwellInerterModulus_def]
  have hmR_ne : mR ≠ 0 := hmR.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hωR_ne : ωRSq ≠ 0 := hωR.ne'
  have hmR_c : (mR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR_ne
  have hτ_c : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_ne
  have hωR_c : (ωRSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωR_ne
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hden1 : (1 / (τ : ℂ)) + Complex.I * (ω : ℂ) -
      (ω : ℂ) ^ 2 / ((τ : ℂ) * (ωRSq : ℂ)) ≠ 0 := by
    intro h0
    rw [show (1 / (τ : ℂ)) + Complex.I * (ω : ℂ) - (ω : ℂ) ^ 2 / ((τ : ℂ) * (ωRSq : ℂ)) =
        (((1 / τ - ω ^ 2 / (τ * ωRSq) : ℝ) : ℂ) + Complex.I * (ω : ℂ)) by push_cast; ring] at h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im,
      zero_mul, one_mul, zero_add] at him
    exact hω him
  have hden2 : 1 + Complex.I * (ω : ℂ) / ((τ : ℂ) * (ωRSq : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * (ω : ℂ) / ((τ : ℂ) * (ωRSq : ℂ)) =
        1 + Complex.I * ((ω / (τ * ωRSq) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  have hfirst : (Complex.I * (ω : ℂ)) /
      ((mR : ℂ) *
        (Complex.I * (ω : ℂ) * ((1 / (τ : ℂ)) + Complex.I * (ω : ℂ) -
          (ω : ℂ) ^ 2 / ((τ : ℂ) * (ωRSq : ℂ)))) /
        (1 + Complex.I * (ω : ℂ) / ((τ : ℂ) * (ωRSq : ℂ)))) =
      (1 / (mR : ℂ)) *
        ((1 + Complex.I * (ω : ℂ) / ((τ : ℂ) * (ωRSq : ℂ))) /
          ((1 / (τ : ℂ)) + Complex.I * (ω : ℂ) -
            (ω : ℂ) ^ 2 / ((τ : ℂ) * (ωRSq : ℂ)))) := by
    field_simp
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  congr 1
  have hden_rhs : (((ωRSq - ω ^ 2) ^ 2 + (ω * τ) ^ 2 * ωRSq ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < (ω * τ) ^ 2 * ωRSq ^ 2 :=
      mul_pos (sq_pos_of_ne_zero (mul_ne_zero hω hτ_ne)) (sq_pos_of_pos hωR)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos))
  rw [div_eq_div_iff hden1 hden_rhs]
  field_simp
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  apply Complex.ext <;>
    simp [-Complex.ofReal_pow, -Complex.ofReal_mul] <;>
    ring

/-- Real part of the complex dynamic fluidity `φ(ω) = iω / 𝒢(ω)` of the parallel Maxwell–inerter
network for `ω ≠ 0` (Eq. (41)):
`Re{φ(ω)} = (1 / m_R) (τ ω_R⁴) / ((ω_R² - ω²)² + (ωτ)² ω_R⁴)`. -/
theorem maxwellInerterFluidity_re {mR τ ωRSq ω : ℝ}
    (hmR : 0 < mR) (hτ : 0 < τ) (hωR : 0 < ωRSq) (hω : ω ≠ 0) :
    (complexDynamicFluidity (maxwellInerterModulus mR τ ωRSq) ω).re =
      (1 / mR) * ((τ * ωRSq ^ 2) / ((ωRSq - ω ^ 2) ^ 2 + (ω * τ) ^ 2 * ωRSq ^ 2)) := by
  rw [(maxwellInerterFluidity_eq hmR hτ hωR hω).2]
  have h1 : (1 / (mR : ℂ)) = (((1 / mR : ℝ)) : ℂ) := by push_cast; rfl
  have h2 : ((((τ * ωRSq ^ 2 : ℝ) : ℂ) +
        Complex.I * ((ω * (ωRSq - ω ^ 2 - (ωRSq * τ) ^ 2) : ℝ) : ℂ)) /
      (((ωRSq - ω ^ 2) ^ 2 + (ω * τ) ^ 2 * ωRSq ^ 2 : ℝ) : ℂ)).re =
      (τ * ωRSq ^ 2) / ((ωRSq - ω ^ 2) ^ 2 + (ω * τ) ^ 2 * ωRSq ^ 2) := by
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  rw [h1, Complex.re_ofReal_mul, h2]

/-- Closed-form power spectral density of Brownian motion in a Maxwell fluid for `ω ≠ 0`
(Eq. (42)). -/
theorem maxwellInerterPSD_eq (N : ℕ) (kB T : ℝ) {G η m R ω : ℝ}
    (hG : 0 < G) (hη : 0 < η) (hm : 0 < m) (hR : 0 < R) (hω : ω ≠ 0) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity
          (maxwellInerterModulus (distributedInertance m R) (dissipationTime m R η)
            (G / distributedInertance m R))) ω =
      ((N * kB * T) / (3 * Real.pi * R * η)) *
        (((G / distributedInertance m R) * (dissipationTime m R η) ^ 2) ^ 2 /
          (((G / distributedInertance m R) * (dissipationTime m R η) ^ 2 -
              (ω * dissipationTime m R η) ^ 2) ^ 2 +
            (ω * dissipationTime m R η) ^ 2 *
              ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2) ^ 2)) := by
  have hmR : 0 < distributedInertance m R := by
    rw [distributedInertance_def]; positivity
  have hτ : 0 < dissipationTime m R η := by
    rw [dissipationTime_def]; positivity
  have hωR : 0 < G / distributedInertance m R := div_pos hG hmR
  rw [brownianPSDFromFluidity_def, maxwellInerterFluidity_re hmR hτ hωR hω]
  rw [distributedInertance_def, dissipationTime_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR_ne : R ≠ 0 := hR.ne'
  have hη_ne : η ≠ 0 := hη.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hG_ne : G ≠ 0 := hG.ne'
  have hden1 : (G / (m / (6 * Real.pi * R)) - ω ^ 2) ^ 2 +
      (ω * (m / (6 * Real.pi * R * η))) ^ 2 * (G / (m / (6 * Real.pi * R))) ^ 2 ≠ 0 := by
    have hpos : 0 < (ω * (m / (6 * Real.pi * R * η))) ^ 2 *
        (G / (m / (6 * Real.pi * R))) ^ 2 := by
      have h1 : 0 < (ω * (m / (6 * Real.pi * R * η))) ^ 2 := sq_pos_of_ne_zero (by positivity)
      positivity
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos)
  have hden2 : (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2 -
      (ω * (m / (6 * Real.pi * R * η))) ^ 2) ^ 2 +
      (ω * (m / (6 * Real.pi * R * η))) ^ 2 *
        (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2) ^ 2 ≠ 0 := by
    have hpos : 0 < (ω * (m / (6 * Real.pi * R * η))) ^ 2 *
        (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2) ^ 2 := by
      have h1 : 0 < (ω * (m / (6 * Real.pi * R * η))) ^ 2 := sq_pos_of_ne_zero (by positivity)
      positivity
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos)
  field_simp

/-- High-stiffness limit (`G → ∞`, hence `ω_R τ → ∞`): the power spectral density of Brownian
motion in a Maxwell fluid converges to the memoryless Newtonian viscous fluid PSD Eq. (15)
for `ω ≠ 0` (Fig. 1 caption and lines 744–746). -/
theorem tendsto_maxwellInerterPSD_atTop (N : ℕ) (kB T : ℝ) {η m R ω : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hR : 0 < R) (hω : ω ≠ 0) :
    Tendsto
      (fun G : ℝ ↦
        brownianPSDFromFluidity N kB T R
          (complexDynamicFluidity
            (maxwellInerterModulus (distributedInertance m R) (dissipationTime m R η)
              (G / distributedInertance m R))) ω)
      atTop
      (𝓝 (viscousFluidPSD N kB T R η (dissipationTime m R η) ω)) := by
  let mR := distributedInertance m R
  let τ := dissipationTime m R η
  let u := (ω * τ) ^ 2
  have hmR : 0 < mR := by dsimp [mR]; rw [distributedInertance_def]; positivity
  have hτ : 0 < τ := by dsimp [τ]; rw [dissipationTime_def]; positivity
  have hc : 0 < τ ^ 2 / mR := div_pos (sq_pos_of_pos hτ) hmR
  let a : ℝ → ℝ := fun G ↦ (G / mR) * τ ^ 2
  have ha_tendsto : Tendsto a atTop atTop := by
    have heq : a = fun G ↦ (τ ^ 2 / mR) * G := by ext G; dsimp [a]; ring
    rw [heq]
    exact Tendsto.const_mul_atTop hc tendsto_id
  have h_ev :
      (fun G : ℝ ↦
        brownianPSDFromFluidity N kB T R
          (complexDynamicFluidity (maxwellInerterModulus mR τ (G / mR))) ω) =ᶠ[atTop]
      fun G : ℝ ↦
        ((N * kB * T) / (3 * Real.pi * R * η)) *
          (1 / ((1 - u / a G) ^ 2 + u)) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with G hG
    have hG_pos : 0 < G := Set.mem_Ioi.mp hG
    rw [maxwellInerterPSD_eq N kB T hG_pos hη hm hR hω]
    have ha_pos : 0 < a G := by dsimp [a]; exact mul_pos (div_pos hG_pos hmR) (sq_pos_of_pos hτ)
    have ha_ne : a G ≠ 0 := ha_pos.ne'
    have hden : (a G - u) ^ 2 + u * (a G) ^ 2 ≠ 0 := by
      have : 0 < (a G) ^ 2 := sq_pos_of_pos ha_pos
      by_cases hu : u = 0
      · simp [hu, ha_ne]
      · have hu_pos : 0 < u := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu)
        positivity
    have hden2 : (1 - u / a G) ^ 2 + u ≠ 0 := by
      by_cases hu : u = 0
      · simp [hu]
      · have hu_pos : 0 < u := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu)
        positivity
    have hG_ne : G ≠ 0 := hG_pos.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    have hR_ne : R ≠ 0 := hR.ne'
    have hη_ne : η ≠ 0 := hη.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp [a, u, mR, τ]
    rw [distributedInertance_def, dissipationTime_def]
    field_simp
  refine Tendsto.congr' h_ev.symm ?_
  rw [viscousFluidPSD_def]
  have h_quot : Tendsto (fun G : ℝ ↦ u / a G) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha_tendsto
  have h_denom : Tendsto (fun G : ℝ ↦ (1 - u / a G) ^ 2 + u) atTop (𝓝 (1 + u)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h_quot).pow 2
    have h2 := h1.add (tendsto_const_nhds (x := u))
    simpa using h2
  have h_frac : Tendsto (fun G : ℝ ↦ 1 / ((1 - u / a G) ^ 2 + u)) atTop (𝓝 (1 / (1 + u))) := by
    refine tendsto_const_nhds.div h_denom ?_
    have : 0 ≤ u := sq_nonneg _
    linarith
  exact h_frac.const_mul ((N * kB * T) / (3 * Real.pi * R * η))

/-! ### 2. Jeffreys Fluid + Parallel Inerter (Eqs. (43)–(51), Figs. 6 & 7) -/

/-- Elimination of the internal Maxwell stress `τ₁` from the three-branch parallel connection
of a Maxwell element (`τ₁ + (η/G) dτ₁/dt = η γ'`, Eq. (44)), a solvent dashpot (`τ₂ = η_∞ γ'`,
Eq. (45)), and an inerter (`τ₃ = m_R γ''`, Eq. (46)) yields the third-order constitutive
differential equation (Eqs. (47)–(48)) with viscosity ratio `ξ = η_∞ / η`. -/
theorem jeffreysInerter_constitutive_ode {G η ηInf mR : ℝ}
    (hG : G ≠ 0) (hη : η ≠ 0) (hmR : mR ≠ 0)
    {τ₁ τ₂ τ₃ γ' γ'' γ''' : ℝ → ℝ} (t : ℝ)
    (hτ₁ : DifferentiableAt ℝ τ₁ t)
    (hγ' : HasDerivAt γ' (γ'' t) t)
    (hγ'' : HasDerivAt γ'' (γ''' t) t)
    (hmaxwell : τ₁ t + (η / G) * deriv τ₁ t = η * γ' t)
    (hdashpot : ∀ s, τ₂ s = ηInf * γ' s)
    (hinerter : ∀ s, τ₃ s = mR * γ'' s) :
    HasDerivAt (fun s ↦ τ₁ s + τ₂ s + τ₃ s) (deriv τ₁ t + ηInf * γ'' t + mR * γ''' t) t ∧
    (τ₁ t + τ₂ t + τ₃ t) + (η / G) * deriv (fun s ↦ τ₁ s + τ₂ s + τ₃ s) t =
      mR * ((η / mR) * (1 + ηInf / η) * γ' t +
        (1 + (η * ηInf) / (mR * G)) * γ'' t + (η / G) * γ''' t) ∧
    (τ₁ t + τ₂ t + τ₃ t) + (1 / ((mR / η) * (G / mR))) * deriv (fun s ↦ τ₁ s + τ₂ s + τ₃ s) t =
      mR * ((1 / (mR / η)) * (1 + ηInf / η) * γ' t +
        (1 + (ηInf / η) / ((G / mR) * (mR / η) ^ 2)) * γ'' t +
        (1 / ((mR / η) * (G / mR))) * γ''' t) := by
  have hτ₂ : HasDerivAt τ₂ (ηInf * γ'' t) t := by
    rw [show τ₂ = fun s ↦ ηInf * γ' s from funext hdashpot]
    exact hγ'.const_mul ηInf
  have hτ₃ : HasDerivAt τ₃ (mR * γ''' t) t := by
    rw [show τ₃ = fun s ↦ mR * γ'' s from funext hinerter]
    exact hγ''.const_mul mR
  have hτ : HasDerivAt (fun s ↦ τ₁ s + τ₂ s + τ₃ s)
      (deriv τ₁ t + ηInf * γ'' t + mR * γ''' t) t :=
    (hτ₁.hasDerivAt.add hτ₂).add hτ₃
  have hderiv_sum : deriv (fun s ↦ τ₁ s + τ₂ s + τ₃ s) t =
      deriv τ₁ t + ηInf * γ'' t + mR * γ''' t := hτ.deriv
  have hsum : (τ₁ t + τ₂ t + τ₃ t) + (η / G) * deriv (fun s ↦ τ₁ s + τ₂ s + τ₃ s) t =
      (η + ηInf) * γ' t + (mR + (η * ηInf) / G) * γ'' t + (η * mR / G) * γ''' t := by
    rw [hderiv_sum, hdashpot t, hinerter t]
    linear_combination hmaxwell
  have hGmR : G / mR ≠ 0 := div_ne_zero hG hmR
  have hmRη : mR / η ≠ 0 := div_ne_zero hmR hη
  refine ⟨hτ, ?_, ?_⟩
  · rw [hsum]
    field_simp
  · have h1 : 1 / ((mR / η) * (G / mR)) = η / G := by field_simp
    rw [h1, hsum]
    field_simp

/-- Complex dynamic modulus `𝒢_{ve}(ω) = iωη_∞ + iωη / (1 + iω(η/G))` of a Jeffreys fluid. -/
@[expose] def jeffreysMaterialModulus (G η ηInf ω : ℝ) : ℂ :=
  Complex.I * ω * ηInf + (Complex.I * ω * η) / (1 + Complex.I * ω * (η / G))

/-- Complex dynamic modulus of the parallel Jeffreys–inerter network (Eq. (49)). -/
@[expose] def jeffreysInerterModulus (mR τ ωRSq ξ ω : ℝ) : ℂ :=
  (mR : ℂ) * Complex.I * ω *
    (((1 + ξ : ℝ) / (τ : ℂ)) + Complex.I * ω * (1 + (ξ : ℂ) / (ωRSq * τ ^ 2)) -
      (ω : ℂ) ^ 2 / (τ * ωRSq)) /
    (1 + Complex.I * ω / (τ * ωRSq))

theorem jeffreysMaterialModulus_def (G η ηInf ω : ℝ) :
    jeffreysMaterialModulus G η ηInf ω =
      Complex.I * ω * ηInf + (Complex.I * ω * η) / (1 + Complex.I * ω * (η / G)) := rfl

theorem jeffreysInerterModulus_def (mR τ ωRSq ξ ω : ℝ) :
    jeffreysInerterModulus mR τ ωRSq ξ ω =
      (mR : ℂ) * Complex.I * ω *
        (((1 + ξ : ℝ) / (τ : ℂ)) + Complex.I * ω * (1 + (ξ : ℂ) / (ωRSq * τ ^ 2)) -
          (ω : ℂ) ^ 2 / (τ * ωRSq)) /
        (1 + Complex.I * ω / (τ * ωRSq)) := rfl

/-- Additive decomposition of the Jeffreys fluid complex dynamic modulus `𝒢_{ve}(ω)` into the
parallel solvent dashpot term `iω η_∞` (from the `η_∞ δ(t)` singular part of Eq. (43)) and the
Maxwell viscoelastic modulus `iωη / (1 + iω(η/G))`. -/
theorem jeffreysMaterialModulus_eq_viscous_add_maxwell (G η ηInf ω : ℝ) :
    jeffreysMaterialModulus G η ηInf ω =
      Complex.I * ω * ηInf + maxwellMaterialModulus G η ω := rfl

/-- Complex dynamic modulus `𝒢_{ve}(ω)` of the Jeffreys fluid from the Eq. (43) relaxation kernel
`G_{ve}(t) = η_∞ δ(t) + G exp(-(G/η)t)`: the singular delta term contributes `iω η_∞` and the
Maxwell exponential tail contributes `iω ∫_{0}^{∞} G exp(-(G/η)t) exp(-iωt) dt`. -/
theorem jeffreysMaterialModulus_eq_fourier {G η : ℝ} (hG : 0 < G) (hη : 0 < η) (ηInf ω : ℝ) :
    jeffreysMaterialModulus G η ηInf ω =
      Complex.I * ω * ηInf +
        (Complex.I * ω) * unnormalizedOneSidedFourier (maxwellRelaxationModulus G η) ω := by
  rw [jeffreysMaterialModulus_eq_viscous_add_maxwell, maxwellMaterialModulus_eq_fourier hG hη ω]

/-- Frequency-domain constitutive relation `ℱ{τ}(ω) = G(ω) ℱ{γ}(ω)` derived by taking the
two-sided Fourier transform of the third-order Jeffreys–inerter ODE Eq. (48) (Eq. (49)). -/
theorem twoSidedFourier_jeffreysInerter_ode {mR τ ωRSq : ℝ} (hτ : 0 < τ) (hωR : 0 < ωRSq)
    (ξ : ℝ) {σ σ' γ γ' γ'' γ''' : ℝ → ℝ} (ω : ℝ)
    (hσ : ∀ t, HasDerivAt σ (σ' t) t)
    (hσ_top : Tendsto σ atTop (𝓝 0)) (hσ_bot : Tendsto σ atBot (𝓝 0))
    (hσ_int : Integrable σ) (hσ'_int : Integrable σ')
    (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hγ'' : ∀ t, HasDerivAt γ'' (γ''' t) t)
    (hγ_top : Tendsto γ atTop (𝓝 0)) (hγ_bot : Tendsto γ atBot (𝓝 0))
    (hγ'_top : Tendsto γ' atTop (𝓝 0)) (hγ'_bot : Tendsto γ' atBot (𝓝 0))
    (hγ''_top : Tendsto γ'' atTop (𝓝 0)) (hγ''_bot : Tendsto γ'' atBot (𝓝 0))
    (hγ_int : Integrable γ) (hγ'_int : Integrable γ')
    (hγ''_int : Integrable γ'') (hγ'''_int : Integrable γ''')
    (hode : ∀ t, σ t + (1 / (τ * ωRSq)) * σ' t =
      mR * ((1 / τ) * (1 + ξ) * γ' t +
        (1 + ξ / (ωRSq * τ ^ 2)) * γ'' t + (1 / (τ * ωRSq)) * γ''' t)) :
    twoSidedFourier σ ω = jeffreysInerterModulus mR τ ωRSq ξ ω * twoSidedFourier γ ω := by
  have hfour := congrArg (fun f : ℝ → ℝ ↦ twoSidedFourier f ω) (funext hode)
  rw [twoSidedFourier_firstOrder_lhs (1 / (τ * ωRSq)) ω hσ hσ_top hσ_bot hσ_int hσ'_int,
    twoSidedFourier_const_mul,
    twoSidedFourier_thirdOrder_rhs ((1 / τ) * (1 + ξ)) (1 + ξ / (ωRSq * τ ^ 2))
      (1 / (τ * ωRSq)) ω hγ hγ' hγ'' hγ_top hγ_bot hγ'_top hγ'_bot hγ''_top hγ''_bot
      hγ_int hγ'_int hγ''_int hγ'''_int] at hfour
  have hD : (1 : ℂ) + Complex.I * ω / (τ * ωRSq) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * ω / (τ * ωRSq) =
        1 + Complex.I * ((ω / (τ * ωRSq) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hωR_ne : (ωRSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωR.ne'
  rw [jeffreysInerterModulus_def, div_mul_eq_mul_div, eq_div_iff hD]
  push_cast at hfour ⊢
  linear_combination hfour

/-- Equivalence between the third-order Jeffreys network modulus (Eq. (49)) and the
viscous–viscoelastic correspondence modulus `𝒢_{ve}(ω) - m_R ω²`. -/
theorem jeffreysInerterModulus_eq_parallel {G η ηInf mR : ℝ}
    (hG : 0 < G) (hη : 0 < η) (hmR : 0 < mR) (ω : ℝ) :
    jeffreysInerterModulus mR (mR / η) (G / mR) (ηInf / η) ω =
      parallelInerterModulus (jeffreysMaterialModulus G η ηInf) mR ω := by
  rw [jeffreysInerterModulus_def, parallelInerterModulus_def, jeffreysMaterialModulus_def]
  have hmR_ne : mR ≠ 0 := hmR.ne'
  have hη_ne : η ≠ 0 := hη.ne'
  have hG_ne : G ≠ 0 := hG.ne'
  have hden_lhs : (1 : ℂ) + Complex.I * (ω : ℂ) /
      (((mR / η : ℝ) : ℂ) * ((G / mR : ℝ) : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * (ω : ℂ) / (((mR / η : ℝ) : ℂ) * ((G / mR : ℝ) : ℂ)) =
        1 + Complex.I * ((ω / ((mR / η) * (G / mR)) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  have hden_rhs : (1 : ℂ) + Complex.I * (ω : ℂ) * ((η : ℂ) / (G : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * (ω : ℂ) * ((η : ℂ) / (G : ℂ)) =
        1 + Complex.I * ((ω * (η / G) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  rw [add_comm (Complex.I * (ω : ℂ) * (ηInf : ℂ)), add_sub_assoc]
  rw [div_add' _ _ _ hden_rhs, div_sub' hden_rhs, div_eq_div_iff hden_lhs hden_rhs]
  have hmR_c : (mR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR_ne
  have hη_c : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_ne
  have hG_c : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG_ne
  push_cast
  field_simp
  simp only [← Complex.ofReal_mul]
  apply Complex.ext <;> simp [-Complex.ofReal_mul] <;> ring

/-- Complex dynamic fluidity `φ(ω) = iω / G(ω)` of the parallel Jeffreys–inerter network
for `ω ≠ 0` (Eq. (50)). -/
theorem jeffreysInerterFluidity_eq {mR τ ωRSq ξ ω : ℝ}
    (hmR : 0 < mR) (hτ : 0 < τ) (hωR : 0 < ωRSq) (hξ : 0 ≤ ξ) (hω : ω ≠ 0) :
    complexDynamicFluidity (jeffreysInerterModulus mR τ ωRSq ξ) ω =
      (1 / (mR : ℂ)) *
        (((τ * ωRSq : ℝ) + Complex.I * ω) /
          (((1 + ξ) * ωRSq - ω ^ 2 : ℝ) +
            Complex.I * (ω * (1 + ξ / (ωRSq * τ ^ 2)) * (τ * ωRSq)))) := by
  rw [complexDynamicFluidity_def, jeffreysInerterModulus_def]
  have hmR_ne : mR ≠ 0 := hmR.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hωR_ne : ωRSq ≠ 0 := hωR.ne'
  have hmR_c : (mR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR_ne
  have hτ_c : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_ne
  have hωR_c : (ωRSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωR_ne
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hden2 : 1 + Complex.I * (ω : ℂ) / ((τ : ℂ) * (ωRSq : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) + Complex.I * (ω : ℂ) / ((τ : ℂ) * (ωRSq : ℂ)) =
        1 + Complex.I * ((ω / (τ * ωRSq) : ℝ) : ℂ) by push_cast; ring]
    exact one_add_I_mul_ofReal_ne_zero _
  have hden2' : (ωRSq : ℂ) * (τ : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at hre
    ring_nf at hre
    exact mul_ne_zero hωR_ne hτ_ne hre
  have hnum : ((1 + ξ : ℝ) / (τ : ℂ)) +
      Complex.I * (ω : ℂ) * (1 + (ξ : ℂ) / ((ωRSq : ℂ) * (τ : ℂ) ^ 2)) -
      (ω : ℂ) ^ 2 / ((τ : ℂ) * (ωRSq : ℂ)) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.zero_im,
      one_mul, mul_zero, add_zero, sub_zero, zero_add] at him
    have hpos_coeff : 0 < 1 + ξ / (ωRSq * τ ^ 2) := by positivity
    exact mul_ne_zero hω hpos_coeff.ne' him
  have hden_lhs : (mR : ℂ) * Complex.I * (ω : ℂ) *
      (((1 + ξ : ℝ) / (τ : ℂ)) + Complex.I * (ω : ℂ) * (1 + (ξ : ℂ) / ((ωRSq : ℂ) * (τ : ℂ) ^ 2)) -
        (ω : ℂ) ^ 2 / ((τ : ℂ) * (ωRSq : ℂ))) /
      (1 + Complex.I * (ω : ℂ) / ((τ : ℂ) * (ωRSq : ℂ))) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hmR_c Complex.I_ne_zero) hω_c) hnum)
      hden2
  have hden3 : (((1 + ξ) * ωRSq - ω ^ 2 : ℝ) : ℂ) +
      Complex.I * ((ω : ℂ) * (1 + (ξ : ℂ) / ((ωRSq : ℂ) * (τ : ℂ) ^ 2)) *
        ((τ : ℂ) * (ωRSq : ℂ))) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_add,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im,
      one_mul, mul_zero, zero_add] at him
    have hpos_coeff : 0 < 1 + ξ / (ωRSq * τ ^ 2) := by positivity
    exact mul_ne_zero (mul_ne_zero hω hpos_coeff.ne') (mul_ne_zero hτ_ne hωR_ne) him
  rw [← mul_div_assoc, div_eq_div_iff hden_lhs hden3]
  field_simp
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply Complex.ext <;>
    simp [-Complex.ofReal_pow, -Complex.ofReal_mul, -Complex.ofReal_add] <;>
    ring

/-- Closed-form power spectral density of Brownian motion in a Jeffreys fluid for `ω ≠ 0`
(Eq. (51)). -/
theorem jeffreysInerterPSD_eq (N : ℕ) (kB T : ℝ) {G η ηInf m R ω : ℝ}
    (hG : 0 < G) (hη : 0 < η) (hηInf : 0 ≤ ηInf) (hm : 0 < m) (hR : 0 < R) (hω : ω ≠ 0) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity
          (jeffreysInerterModulus (distributedInertance m R) (dissipationTime m R η)
            (G / distributedInertance m R) (ηInf / η))) ω =
      ((N * kB * T) / (3 * Real.pi * R * η)) *
        (((G / distributedInertance m R) * (dissipationTime m R η) ^ 2 *
          ((1 + ηInf / η) * ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2) +
            ((ηInf / η) / ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2)) *
              (ω * dissipationTime m R η) ^ 2)) /
          (((1 + ηInf / η) * ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2) -
              (ω * dissipationTime m R η) ^ 2) ^ 2 +
            (ω * dissipationTime m R η *
              (1 + (ηInf / η) / ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2)) *
              ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2)) ^ 2)) := by
  let mR := distributedInertance m R
  let τ := dissipationTime m R η
  let ωRSq := G / mR
  let ξ := ηInf / η
  have hmR : 0 < mR := by dsimp [mR]; rw [distributedInertance_def]; positivity
  have hτ : 0 < τ := by dsimp [τ]; rw [dissipationTime_def]; positivity
  have hωR : 0 < ωRSq := div_pos hG hmR
  have hξ : 0 ≤ ξ := div_nonneg hηInf hη.le
  rw [brownianPSDFromFluidity_def, jeffreysInerterFluidity_eq hmR hτ hωR hξ hω]
  have hc_im : (ω : ℂ) * (1 + (ξ : ℂ) / ((ωRSq : ℂ) * (τ : ℂ) ^ 2)) * ((τ : ℂ) * (ωRSq : ℂ)) =
      ((ω * (1 + ξ / (ωRSq * τ ^ 2)) * (τ * ωRSq) : ℝ) : ℂ) := by push_cast; rfl
  have hpref : (1 / (mR : ℂ)) = (((1 / mR : ℝ)) : ℂ) := by push_cast; rfl
  rw [hc_im, hpref, Complex.re_ofReal_mul, complex_div_linear_re]
  dsimp [ξ, ωRSq, τ, mR]
  rw [distributedInertance_def, dissipationTime_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR_ne : R ≠ 0 := hR.ne'
  have hη_ne : η ≠ 0 := hη.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hG_ne : G ≠ 0 := hG.ne'
  have hden1 : ((1 + ηInf / η) * (G / (m / (6 * Real.pi * R))) - ω ^ 2) ^ 2 +
      (ω * (1 + ηInf / η / (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2)) *
        (m / (6 * Real.pi * R * η) * (G / (m / (6 * Real.pi * R))))) ^ 2 ≠ 0 := by
    have hpos2 : 0 < (ω *
          (1 + ηInf / η / (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2)) *
          (m / (6 * Real.pi * R * η) * (G / (m / (6 * Real.pi * R))))) ^ 2 :=
      sq_pos_of_ne_zero (by positivity)
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos2)
  have hden2 : ((1 + ηInf / η) *
        (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2) -
        (ω * (m / (6 * Real.pi * R * η))) ^ 2) ^ 2 +
      (ω * (m / (6 * Real.pi * R * η)) *
        (1 + ηInf / η / (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2)) *
        (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2)) ^ 2 ≠ 0 := by
    have hpos2 : 0 < (ω * (m / (6 * Real.pi * R * η)) *
          (1 + ηInf / η / (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2)) *
          (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2)) ^ 2 :=
      sq_pos_of_ne_zero (by positivity)
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos2)
  field_simp
  ring

/-- When the parallel solvent viscosity vanishes (`η_∞ = 0`, hence `ξ = 0`), the Jeffreys fluid
power spectral density Eq. (51) specializes identically to the Maxwell fluid PSD Eq. (42)
(lines 910–911). -/
theorem jeffreysInerterPSD_zero_solvent (N : ℕ) (kB T : ℝ) {G η m R ω : ℝ}
    (hG : 0 < G) (hη : 0 < η) (hm : 0 < m) (hR : 0 < R) (hω : ω ≠ 0) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity
          (jeffreysInerterModulus (distributedInertance m R) (dissipationTime m R η)
            (G / distributedInertance m R) (0 / η))) ω =
      brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity
          (maxwellInerterModulus (distributedInertance m R) (dissipationTime m R η)
            (G / distributedInertance m R))) ω := by
  rw [jeffreysInerterPSD_eq N kB T hG hη le_rfl hm hR hω,
    maxwellInerterPSD_eq N kB T hG hη hm hR hω]
  simp only [zero_div, add_zero, zero_mul, one_mul, mul_one]
  congr 1
  have hsq : (ω * dissipationTime m R η *
      ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2)) ^ 2 =
      (ω * dissipationTime m R η) ^ 2 *
        ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2) ^ 2 := by ring
  rw [hsq, ← sq ((G / distributedInertance m R) * (dissipationTime m R η) ^ 2)]

end Papers.arxiv_2602_02297
