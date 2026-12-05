module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicos Makris, "Spectral Analysis of
   Brownian Motion with its Rheological Analogues", arXiv:2602.02297 (v1),
   https://arxiv.org/abs/2602.02297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/abs/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02297.SpectralKinematics

/-!
# Viscous–Viscoelastic Correspondence Principle for Brownian Motion

Formalizes the generalized Langevin equation, fluctuation–dissipation correlation, kernel-integral
Stokes impedance, viscous–viscoelastic correspondence principle in the frequency and time domains,
and derives the general power spectral density formula `S(ω) = (N k_B T / (3πR)) Re{φ(ω)}` in
terms of the complex dynamic fluidity `φ(ω) = iω / 𝒢(ω)` of the parallel viscoelastic–inerter
network (equations (18)–(24) of Nicos Makris, *Spectral Analysis of Brownian Motion with its
Rheological Analogues*, `arXiv:2602.02297v1`).

## Main declarations

* `Papers.arxiv_2602_02297.generalizedLangevinLHS`,
  `generalizedLangevinLHS_zero_kernel`, `generalizedLangevinLHS_add_kernel`: left-hand side
  `m dv/dt + ∫_{0}^{t} ζ(t - ξ) v(ξ) dξ` of the generalized Langevin equation and its
  zero-kernel and kernel-additivity identities (Eq. (18)).
* `Papers.arxiv_2602_02297.fluctuationDissipationCorrelation`,
  `fluctuationDissipationCorrelation_nonneg`: random-force autocorrelation
  `⟨f_R(t) f_R(0)⟩ = k_B T ζ(t)` and nonnegativity in a linear viscoelastic medium (Eq. (19)).
* `Papers.arxiv_2602_02297.networkImpedanceFromKernel`,
  `networkImpedanceFromKernel_eq_of_causal`, `networkImpedance_eq_two_pi_mul_fromKernel_of_causal`:
  generalized Stokes impedance `𝒵(ω)` as the two-sided Fourier transform of the memory kernel `ζ`,
  its reduction to the one-sided integral for causal kernels (`ζ t = 0` for `t ≤ 0`), and its
  `2π` scaling relation to `networkImpedance` (Eq. (20)).
* `Papers.arxiv_2602_02297.parallelInerterModulus`: complex dynamic modulus
  `𝒢(ω) = 𝒢_{ve}(ω) - m_R ω²` of the parallel connection of a linear viscoelastic material
  with modulus `𝒢_{ve}(ω)` and an inerter with distributed inertance `m_R = m / (6πR)`.
* `Papers.arxiv_2602_02297.complexDynamicFluidity`: complex dynamic fluidity (mobility)
  `φ(ω) = iω / 𝒢(ω)`.
* `Papers.arxiv_2602_02297.masonWeitzMSDSpectrum_eq_creep`,
  `timeDomain_correspondence_principle`, `timeDomain_correspondence_principle_of_fourier`:
  frequency-domain and time-domain correspondence between the mean-square displacement and the
  network creep compliance via Fourier inversion (Eqs. (21)–(22)).
* `Papers.arxiv_2602_02297.vacfSpectrum_eq_fluidity`: frequency-domain velocity
  autocorrelation spectrum `VAC(ω) = (N k_B T / (6πR)) φ(ω)` (Eq. (23)).
* `Papers.arxiv_2602_02297.brownianPSD_correspondence_principle`: main spectral theorem
  `S(ω) = 2 Re{VAC(ω)} = (N k_B T / (3πR)) Re{φ(ω)}` (Eq. (24)).

## Source correspondence

* Eq. (18): `generalizedLangevinLHS`, `generalizedLangevinLHS_zero_kernel`,
  `generalizedLangevinLHS_add_kernel`.
* Eq. (19): `fluctuationDissipationCorrelation`, `fluctuationDissipationCorrelation_nonneg`.
* Eq. (20): `networkImpedanceFromKernel`, `networkImpedanceFromKernel_eq_of_causal`,
  `complexDynamicViscosity`, `networkImpedance`, `networkImpedance_div_eq_viscosity`,
  `networkImpedance_eq_two_pi_mul_fromKernel_of_causal`, `parallelInerter_impedance_relation`.
* Eqs. (21)–(22): `parallelInerterModulus`, `complexCompliance`, `complexCreepFunction`,
  `masonWeitzMSDSpectrum_eq_creep`, `timeDomain_correspondence_principle`,
  `timeDomain_correspondence_principle_of_fourier`.
* Eqs. (23)–(24): `complexDynamicFluidity`, `vacfSpectrum_eq_fluidity`,
  `brownianPSD_correspondence_principle`.

## Formalization notes

* In Eq. (20) (`name.tex:276`), `networkImpedanceFromKernel` carries the printed `1 / (2π)`
  normalization `(1 / 2π) ∫_{-∞}^{∞} ζ(t) exp(-iωt) dt`, whereas `networkImpedance`
  (`6πR 𝒢_{ve}(ω) / (iω)`) matches the unnormalized forward Fourier evaluation; the exact `2π`
  scaling relation is proved in `networkImpedance_eq_two_pi_mul_fromKernel_of_causal` (see also
  item 2 of `## Formalization Notes` in `Papers/arxiv_2602_02297/README.md`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Papers.arxiv_2602_02297

/-! ### Generalized Langevin Equation and Rheological Response Functions (Eqs. (18)–(24)) -/

/-- Left-hand side `m dv/dt + ∫_{0}^{t} ζ(t - ξ) v(ξ) dξ` of the generalized Langevin equation
for a Brownian particle of mass `m` with velocity `v` and memory friction kernel `ζ` (Eq. (18)). -/
@[expose] def generalizedLangevinLHS (m : ℝ) (ζ v : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * deriv v t + ∫ ξ in Set.Ioo (0 : ℝ) t, ζ (t - ξ) * v ξ

/-- Random-force temporal autocorrelation `⟨f_R(t) f_R(0)⟩ = k_B T ζ(t)` given by the
fluctuation–dissipation relation for the generalized Langevin memory kernel `ζ` (Eq. (19)). -/
@[expose] def fluctuationDissipationCorrelation (kB T : ℝ) (ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  kB * T * ζ t

/-- Generalized Stokes impedance `𝒵(ω) = (1 / 2π) ∫_{-∞}^{∞} ζ(t) exp(-iωt) dt` defined as the
two-sided Fourier transform of the memory friction kernel `ζ` (Eq. (20)). -/
@[expose] def networkImpedanceFromKernel (ζ : ℝ → ℝ) (ω : ℝ) : ℂ :=
  twoSidedFourier ζ ω

/-- Complex dynamic modulus `𝒢(ω) = 𝒢_{ve}(ω) - m_R ω²` of the parallel network combining a
linear viscoelastic material with complex modulus `𝒢_{ve}(ω)` and an inerter with distributed
inertance `m_R = m / (6πR)` (Eq. (21)). -/
@[expose] def parallelInerterModulus (Gve : ℝ → ℂ) (mR ω : ℝ) : ℂ :=
  Gve ω - (mR : ℂ) * (ω : ℂ) ^ 2

/-- Complex dynamic viscosity `η_{ve}(ω) = 𝒢_{ve}(ω) / (iω)` of a viscoelastic material
(Eq. (20)). -/
@[expose] def complexDynamicViscosity (Gve : ℝ → ℂ) (ω : ℝ) : ℂ :=
  Gve ω / (Complex.I * ω)

/-- Generalized Stokes impedance `𝒵(ω) = 6πR η_{ve}(ω)` of a sphere of radius `R` in a
viscoelastic medium (Eq. (20)). -/
@[expose] def networkImpedance (R : ℝ) (Gve : ℝ → ℂ) (ω : ℝ) : ℂ :=
  (6 * Real.pi * R : ℂ) * complexDynamicViscosity Gve ω

/-- Complex dynamic compliance `𝒥(ω) = 1 / 𝒢(ω)` (inverse of complex dynamic modulus). -/
@[expose] def complexCompliance (G : ℝ → ℂ) (ω : ℝ) : ℂ :=
  1 / G ω

/-- Complex creep function `𝒞(ω) = 𝒥(ω) / (iω) = 1 / (iω 𝒢(ω))` (Fourier transform of the
network creep compliance `J(t)`). -/
@[expose] def complexCreepFunction (G : ℝ → ℂ) (ω : ℝ) : ℂ :=
  complexCompliance G ω / (Complex.I * ω)

/-- Complex dynamic fluidity (complex mobility / admittance) `φ(ω) = iω / 𝒢(ω)` relating
strain-rate output to stress input (Eqs. (23)–(24)). -/
@[expose] def complexDynamicFluidity (G : ℝ → ℂ) (ω : ℝ) : ℂ :=
  (Complex.I * ω) / G ω

/-- Mason–Weitz frequency-domain mean-square displacement spectrum `⟨Δr²(ω)⟩` (Eq. (21)). -/
@[expose] def masonWeitzMSDSpectrum (N : ℕ) (kB T R : ℝ) (Gve : ℝ → ℂ) (m ω : ℝ) : ℂ :=
  (((N * kB * T) / (3 * Real.pi * R) : ℝ) : ℂ) *
    (1 / (Complex.I * ω * parallelInerterModulus Gve (distributedInertance m R) ω))

/-- Frequency-domain velocity autocorrelation spectrum `VAC(ω) = -(ω² / 2) ⟨Δr²(ω)⟩`
obtained by substituting `s = iω` into the Laplace-domain relation `⟨v(0)v(s)⟩ = (s²/2)⟨Δr²(s)⟩`
(Eq. (23)). -/
@[expose] def vacfSpectrumFromMSD (msdSpec : ℝ → ℂ) (ω : ℝ) : ℂ :=
  -((ω : ℂ) ^ 2 / 2) * msdSpec ω

/-- Power spectral density `𝒮(ω) = (N k_B T / (3πR)) Re{φ(ω)}` determined from the complex
dynamic fluidity `φ(ω)` of the parallel viscoelastic–inerter network (Eq. (24)). -/
@[expose] def brownianPSDFromFluidity (N : ℕ) (kB T R : ℝ) (φ : ℝ → ℂ) (ω : ℝ) : ℝ :=
  ((N * kB * T) / (3 * Real.pi * R)) * (φ ω).re

theorem generalizedLangevinLHS_def (m : ℝ) (ζ v : ℝ → ℝ) (t : ℝ) :
    generalizedLangevinLHS m ζ v t =
      m * deriv v t + ∫ ξ in Set.Ioo (0 : ℝ) t, ζ (t - ξ) * v ξ := rfl

theorem fluctuationDissipationCorrelation_def (kB T : ℝ) (ζ : ℝ → ℝ) (t : ℝ) :
    fluctuationDissipationCorrelation kB T ζ t = kB * T * ζ t := rfl

theorem networkImpedanceFromKernel_def (ζ : ℝ → ℝ) (ω : ℝ) :
    networkImpedanceFromKernel ζ ω = twoSidedFourier ζ ω := rfl

theorem parallelInerterModulus_def (Gve : ℝ → ℂ) (mR ω : ℝ) :
    parallelInerterModulus Gve mR ω = Gve ω - (mR : ℂ) * (ω : ℂ) ^ 2 := rfl

theorem complexDynamicViscosity_def (Gve : ℝ → ℂ) (ω : ℝ) :
    complexDynamicViscosity Gve ω = Gve ω / (Complex.I * ω) := rfl

theorem networkImpedance_def (R : ℝ) (Gve : ℝ → ℂ) (ω : ℝ) :
    networkImpedance R Gve ω = (6 * Real.pi * R : ℂ) * complexDynamicViscosity Gve ω := rfl

theorem complexCompliance_def (G : ℝ → ℂ) (ω : ℝ) :
    complexCompliance G ω = 1 / G ω := rfl

theorem complexCreepFunction_def (G : ℝ → ℂ) (ω : ℝ) :
    complexCreepFunction G ω = complexCompliance G ω / (Complex.I * ω) := rfl

theorem complexDynamicFluidity_def (G : ℝ → ℂ) (ω : ℝ) :
    complexDynamicFluidity G ω = (Complex.I * ω) / G ω := rfl

theorem masonWeitzMSDSpectrum_def (N : ℕ) (kB T R : ℝ) (Gve : ℝ → ℂ) (m ω : ℝ) :
    masonWeitzMSDSpectrum N kB T R Gve m ω =
      (((N * kB * T) / (3 * Real.pi * R) : ℝ) : ℂ) *
        (1 / (Complex.I * ω * parallelInerterModulus Gve (distributedInertance m R) ω)) := rfl

theorem vacfSpectrumFromMSD_def (msdSpec : ℝ → ℂ) (ω : ℝ) :
    vacfSpectrumFromMSD msdSpec ω = -((ω : ℂ) ^ 2 / 2) * msdSpec ω := rfl

theorem brownianPSDFromFluidity_def (N : ℕ) (kB T R : ℝ) (φ : ℝ → ℂ) (ω : ℝ) :
    brownianPSDFromFluidity N kB T R φ ω =
      ((N * kB * T) / (3 * Real.pi * R)) * (φ ω).re := rfl

/-- When the memory friction kernel vanishes identically, the generalized Langevin left-hand
side reduces to the inertial acceleration term `m dv/dt` (Eq. (18)). -/
@[simp]
theorem generalizedLangevinLHS_zero_kernel (m : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    generalizedLangevinLHS m 0 v t = m * deriv v t := by
  simp [generalizedLangevinLHS_def]

/-- Additivity of the generalized Langevin left-hand side with respect to decomposing the
memory friction kernel into `ζ₁ + ζ₂` (Eq. (18)). -/
theorem generalizedLangevinLHS_add_kernel (m : ℝ) {ζ₁ ζ₂ v : ℝ → ℝ} {t : ℝ}
    (h₁ : IntegrableOn (fun ξ ↦ ζ₁ (t - ξ) * v ξ) (Ioo 0 t))
    (h₂ : IntegrableOn (fun ξ ↦ ζ₂ (t - ξ) * v ξ) (Ioo 0 t)) :
    generalizedLangevinLHS m (fun s ↦ ζ₁ s + ζ₂ s) v t =
      generalizedLangevinLHS m ζ₁ v t + ∫ ξ in Set.Ioo (0 : ℝ) t, ζ₂ (t - ξ) * v ξ := by
  rw [generalizedLangevinLHS_def, generalizedLangevinLHS_def]
  have hpt : (fun ξ : ℝ ↦ (ζ₁ (t - ξ) + ζ₂ (t - ξ)) * v ξ) =
      fun ξ ↦ ζ₁ (t - ξ) * v ξ + ζ₂ (t - ξ) * v ξ := funext fun ξ ↦ add_mul _ _ _
  rw [hpt, integral_add h₁ h₂]
  ring

/-- Nonnegativity of the fluctuation–dissipation correlation `k_B T ζ(t)` for nonnegative
`k_B`, `T`, and `ζ(t)` (Eq. (19)). -/
theorem fluctuationDissipationCorrelation_nonneg {kB T : ℝ} {ζ : ℝ → ℝ} {t : ℝ}
    (hkB : 0 ≤ kB) (hT : 0 ≤ T) (hζ : 0 ≤ ζ t) :
    0 ≤ fluctuationDissipationCorrelation kB T ζ t := by
  rw [fluctuationDissipationCorrelation_def]
  exact mul_nonneg (mul_nonneg hkB hT) hζ

/-! ### Correspondence Principle Identities (Eqs. (20)–(24)) -/

/-- For a causal memory friction kernel (`ζ t = 0` for `t ≤ 0`) that is integrable on `(0, ∞)`,
the kernel-integral Stokes impedance reduces to `(1 / 2π) ∫_{0}^{∞} ζ(t) exp(-iωt) dt`
(Eq. (20)). -/
theorem networkImpedanceFromKernel_eq_of_causal {ζ : ℝ → ℝ}
    (hcausal : ∀ t ≤ (0 : ℝ), ζ t = 0) (hζ : IntegrableOn ζ (Ioi 0)) (ω : ℝ) :
    networkImpedanceFromKernel ζ ω =
      (1 / (2 * Real.pi : ℂ)) * unnormalizedOneSidedFourier ζ ω := by
  let g : ℝ → ℂ := fun t ↦ (ζ t : ℂ) * Complex.exp (-Complex.I * ω * t)
  have hg_Ioi : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' hζ.norm
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        hζ.aestronglyMeasurable).mul (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hnorm : ‖Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
      have hre : (-Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [norm_mul, Complex.norm_real, hnorm, mul_one]
  have hg_compl : IntegrableOn g (Ioi (0 : ℝ))ᶜ := by
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi.compl
    dsimp [g]
    rw [hcausal t (not_lt.mp ht), Complex.ofReal_zero, zero_mul]
  have hg_all : Integrable g := by
    rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ))]
    exact hg_Ioi.union hg_compl
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hg_all
  have hzero : ∫ t in (Ioi (0 : ℝ))ᶜ, g t = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    dsimp [g]
    rw [hcausal t (not_lt.mp ht), Complex.ofReal_zero, zero_mul]
  rw [hzero, add_zero] at hsplit
  rw [networkImpedanceFromKernel_def, twoSidedFourier_def, unnormalizedOneSidedFourier_def]
  exact congrArg ((1 / (2 * Real.pi : ℂ)) * ·) hsplit.symm

/-- When the generalized Stokes impedance `𝒵(ω)` equals the unnormalized one-sided Fourier
transform `∫_{0}^{∞} ζ(t) exp(-iωt) dt` of an integrable causal memory kernel `ζ`, it equals
`2π` times the kernel-integral impedance `networkImpedanceFromKernel ζ ω` (Eq. (20)). -/
theorem networkImpedance_eq_two_pi_mul_fromKernel_of_causal {R : ℝ} {Gve : ℝ → ℂ}
    {ζ : ℝ → ℝ} {ω : ℝ} (hcausal : ∀ t ≤ (0 : ℝ), ζ t = 0) (hζ : IntegrableOn ζ (Ioi 0))
    (hunnorm : networkImpedance R Gve ω = unnormalizedOneSidedFourier ζ ω) :
    networkImpedance R Gve ω = (2 * Real.pi : ℂ) * networkImpedanceFromKernel ζ ω := by
  rw [hunnorm, networkImpedanceFromKernel_eq_of_causal hcausal hζ ω]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [← mul_assoc, mul_one_div_cancel hpi, one_mul]

/-- Generalized Stokes impedance divided by `6πR` recovers the complex dynamic viscosity
`η_{ve}(ω) = 𝒵(ω) / (6πR)` (Eq. (20)). -/
theorem networkImpedance_div_eq_viscosity {R : ℝ} (hR : R ≠ 0) (Gve : ℝ → ℂ) (ω : ℝ) :
    networkImpedance R Gve ω / (6 * Real.pi * R : ℂ) = complexDynamicViscosity Gve ω := by
  rw [networkImpedance_def]
  have hden : (6 * Real.pi * R : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hR
  exact mul_div_cancel_left₀ (complexDynamicViscosity Gve ω) hden

/-- Adding particle inertia `iωm` to the generalized Stokes impedance
`𝒵(ω) = 6πR 𝒢_{ve}(ω)/(iω)` corresponds to subtracting the distributed inertance term `m_R ω²`
from `𝒢_{ve}(ω)` (Eqs. (20)–(21)). -/
theorem parallelInerter_impedance_relation {R : ℝ} (hR : R ≠ 0) (m : ℝ) (Gve : ℝ → ℂ) {ω : ℝ}
    (hω : ω ≠ 0) :
    networkImpedance R Gve ω + Complex.I * ω * m =
      (6 * Real.pi * R : ℂ) *
        (parallelInerterModulus Gve (distributedInertance m R) ω / (Complex.I * ω)) := by
  rw [networkImpedance_def, complexDynamicViscosity_def, parallelInerterModulus_def,
    distributedInertance_def]
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp
  apply Complex.ext <;> simp <;> ring

/-- Mason–Weitz mean-square displacement spectrum expressed via the complex creep function
`𝒞(ω) = 1 / (iω 𝒢(ω))` of the parallel viscoelastic–inerter network (Eq. (21)). -/
theorem masonWeitzMSDSpectrum_eq_creep (N : ℕ) (kB T R : ℝ) (Gve : ℝ → ℂ) (m ω : ℝ) :
    masonWeitzMSDSpectrum N kB T R Gve m ω =
      (((N * kB * T) / (3 * Real.pi * R) : ℝ) : ℂ) *
        complexCreepFunction (parallelInerterModulus Gve (distributedInertance m R)) ω := by
  rw [masonWeitzMSDSpectrum_def, complexCreepFunction_def, complexCompliance_def]
  congr 1
  ring

/-- Time-domain viscous–viscoelastic correspondence principle (Eq. (22)):
the inverse Fourier integral of `⟨Δr²(ω)⟩` equals `(N k_B T / (3πR)) J(t)`, where `J(t)` is the
creep compliance (strain response to a unit step stress) of the parallel viscoelastic–inerter
network. -/
theorem timeDomain_correspondence_principle (N : ℕ) (kB T R : ℝ) (Gve : ℝ → ℂ) (m t : ℝ) :
    (∫ ω : ℝ, masonWeitzMSDSpectrum N kB T R Gve m ω * Complex.exp (Complex.I * ω * t)) =
      (((N * kB * T) / (3 * Real.pi * R) : ℝ) : ℂ) *
        ∫ ω : ℝ,
          complexCreepFunction (parallelInerterModulus Gve (distributedInertance m R)) ω *
            Complex.exp (Complex.I * ω * t) := by
  have h_pt : ∀ ω : ℝ,
      masonWeitzMSDSpectrum N kB T R Gve m ω * Complex.exp (Complex.I * ω * t) =
      (((N * kB * T) / (3 * Real.pi * R) : ℝ) : ℂ) *
        (complexCreepFunction (parallelInerterModulus Gve (distributedInertance m R)) ω *
          Complex.exp (Complex.I * ω * t)) := by
    intro ω
    rw [masonWeitzMSDSpectrum_eq_creep, mul_assoc]
  simp_rw [h_pt, integral_const_mul]

/-- Time-domain viscous–viscoelastic correspondence principle (Eq. (22)) evaluated via Fourier
inversion: when the complex creep function `𝒞(ω)` of the parallel viscoelastic–inerter network is
the normalized two-sided Fourier transform `ℱ{J}(ω)` of an integrable creep compliance `J`
continuous at `t`, the inverse Fourier integral of `⟨Δr²(ω)⟩` equals
`(N k_B T / (3πR)) J(t)`. -/
theorem timeDomain_correspondence_principle_of_fourier
    (N : ℕ) (kB T R : ℝ) (Gve : ℝ → ℂ) (m : ℝ) {J : ℝ → ℝ} {t : ℝ}
    (hC : ∀ ω : ℝ,
      complexCreepFunction (parallelInerterModulus Gve (distributedInertance m R)) ω =
        twoSidedFourier J ω)
    (hJ_int : Integrable J) (hJ_hat : Integrable (twoSidedFourier J))
    (hJ_cont : ContinuousAt J t) :
    (∫ ω : ℝ, masonWeitzMSDSpectrum N kB T R Gve m ω * Complex.exp (Complex.I * ω * t)) =
      ((((N * kB * T) / (3 * Real.pi * R)) * J t : ℝ) : ℂ) := by
  rw [timeDomain_correspondence_principle]
  simp_rw [hC]
  rw [twoSidedFourier_inversion hJ_int hJ_hat hJ_cont, ← Complex.ofReal_mul]

/-- Frequency-domain velocity autocorrelation spectrum `VAC(ω) = -(ω²/2) ⟨Δr²(ω)⟩` in terms of
the complex dynamic fluidity `φ(ω) = iω / 𝒢(ω)` (Eq. (23)). -/
theorem vacfSpectrum_eq_fluidity (N : ℕ) (kB T R : ℝ) (Gve : ℝ → ℂ) (m : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (hG : parallelInerterModulus Gve (distributedInertance m R) ω ≠ 0) :
    vacfSpectrumFromMSD (masonWeitzMSDSpectrum N kB T R Gve m) ω =
      (((N * kB * T) / (6 * Real.pi * R) : ℝ) : ℂ) *
        complexDynamicFluidity (parallelInerterModulus Gve (distributedInertance m R)) ω := by
  rw [vacfSpectrumFromMSD_def, masonWeitzMSDSpectrum_def, complexDynamicFluidity_def]
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp
  apply Complex.ext <;> simp ; ring

/-- Main Spectral Theorem (Eq. (24)): the power spectral density `𝒮(ω) = 2 Re{VAC(ω)}` of
Brownian motion in any linear, isotropic viscoelastic material is proportional to the real part
of the complex dynamic fluidity `φ(ω) = iω / 𝒢(ω)` of the parallel viscoelastic–inerter
network:
`𝒮(ω) = (N k_B T / (3πR)) Re{φ(ω)}`. -/
theorem brownianPSD_correspondence_principle (N : ℕ) (kB T R : ℝ) (Gve : ℝ → ℂ) (m : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (hG : parallelInerterModulus Gve (distributedInertance m R) ω ≠ 0) :
    2 * (vacfSpectrumFromMSD (masonWeitzMSDSpectrum N kB T R Gve m) ω).re =
      brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity (parallelInerterModulus Gve (distributedInertance m R))) ω ∧
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity (parallelInerterModulus Gve (distributedInertance m R))) ω =
      ((N * kB * T) / (3 * Real.pi * R)) *
        ((Complex.I * ω) / (Gve ω - (distributedInertance m R : ℂ) * (ω : ℂ) ^ 2)).re := by
  rw [vacfSpectrum_eq_fluidity N kB T R Gve m hω hG, brownianPSDFromFluidity_def,
    Complex.re_ofReal_mul]
  refine ⟨?_, ?_⟩
  · ring
  · rw [complexDynamicFluidity_def, parallelInerterModulus_def]

end Papers.arxiv_2602_02297
