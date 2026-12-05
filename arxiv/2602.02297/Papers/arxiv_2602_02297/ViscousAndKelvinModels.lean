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

/-!
# Inertoviscous Fluid and Harmonic-Trap Kelvin Solid Models for Brownian Motion

Formalizes the constitutive differential equations, Fourier-domain complex dynamic moduli, complex
dynamic fluidities, damping regime classification, and closed-form power spectral densities for
Brownian motion in a memoryless inertoviscous fluid (equations (25)–(28), Figure 2) and in an
inertoviscoelastic Kelvin solid / harmonic trap (equations (29)–(34), Figures 3–4) of Nicos
Makris, *Spectral Analysis of Brownian Motion with its Rheological Analogues*,
`arXiv:2602.02297v1`.

## Main declarations

* `Papers.arxiv_2602_02297.inertoviscousStress`, `inertoviscousModulus`,
  `twoSidedFourier_inertoviscousStress`, `inertoviscousFluidity_eq`,
  `inertoviscousPSD_eq_viscous`: time-domain constitutive law, Fourier transform derivation,
  complex dynamic fluidity, and power spectral density of the inertoviscous fluid (Eqs. (25)–(28)).
* `Papers.arxiv_2602_02297.harmonicTrap_div_mass_iff`, `harmonicTrap_ode_div_mass_iff`,
  `HarmonicTrapDampingRegime`, `classifyHarmonicTrap`, `harmonicTrapDamping_trichotomy`,
  `naturalFreq_mul_dissipationTime`, `kelvinNaturalFreq_eq_harmonicTrap`: mass-normalized
  harmonic trap equation (algebraic and `deriv` ODE forms), underdamped/critically
  damped/overdamped trichotomy, natural frequency equivalence
  `ω_R = √(G / m_R) = √(6πRG / m) = √(k / m)`, and dimensionless parameter identity
  `ω_R τ = (1/η) √(Gm / (6πR))` (Eqs. (29)–(30), (33)).
* `Papers.arxiv_2602_02297.kelvinSolidStress`, `kelvinSolidModulus`,
  `twoSidedFourier_kelvinSolidStress`, `kelvinSolidFluidity_eq`, `kelvinSolidPSD_eq`,
  `kelvinSolidPSD_zero_freq`, `kelvinSolidPSD_zero_stiffness`: time-domain constitutive law,
  Fourier transform derivation, complex dynamic fluidity, closed-form PSD for `G ≠ 0 ∨ ω ≠ 0`,
  zero-frequency trapped limit, and `G = 0` viscous specialization (Eqs. (31)–(34)).

## Source correspondence

* Eqs. (25)–(28): `inertoviscousStress`, `viscousMaterialModulus`, `inertoviscousModulus`,
  `inertoviscousModulus_eq_parallel`, `twoSidedFourier_inertoviscousStress`,
  `inertoviscousFluidity_eq`, `inertoviscousPSD_eq_viscous`.
* Eqs. (29)–(34): `harmonicTrap_div_mass_iff`, `harmonicTrap_ode_div_mass_iff`,
  `HarmonicTrapDampingRegime`, `classifyHarmonicTrap`, `harmonicTrapDamping_trichotomy`,
  `naturalFreq_mul_dissipationTime`, `kelvinSolidStress`, `kelvinMaterialModulus`,
  `kelvinSolidModulus`, `kelvinSolidModulus_eq_parallel`, `twoSidedFourier_kelvinSolidStress`,
  `kelvinSolidFluidity_eq`, `kelvinNaturalFreq_eq_harmonicTrap`, `kelvinSolidPSD_eq`,
  `kelvinSolidPSD_zero_freq`, `kelvinSolidPSD_zero_stiffness`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Real Topology

namespace Papers.arxiv_2602_02297

/-! ### 1. Inertoviscous Fluid (Memoryless Newtonian Fluid, Eqs. (25)–(28)) -/

/-- Constitutive stress `τ(t) = η γ'(t) + m_R γ''(t)` of the inertoviscous fluid (parallel
connection of a dashpot `η` and an inerter `m_R`, Eq. (25)). -/
@[expose] def inertoviscousStress (η mR : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  η * deriv γ t + mR * deriv (deriv γ) t

/-- Complex dynamic modulus `𝒢_{ve}(ω) = iωη` of a memoryless Newtonian viscous fluid. -/
@[expose] def viscousMaterialModulus (η ω : ℝ) : ℂ :=
  Complex.I * ω * η

/-- Complex dynamic modulus `𝒢(ω) = iωη - ω² m_R` of the inertoviscous fluid (Eq. (26)). -/
@[expose] def inertoviscousModulus (η mR ω : ℝ) : ℂ :=
  Complex.I * ω * η - (mR : ℂ) * (ω : ℂ) ^ 2

theorem inertoviscousStress_def (η mR : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    inertoviscousStress η mR γ t = η * deriv γ t + mR * deriv (deriv γ) t := rfl

theorem viscousMaterialModulus_def (η ω : ℝ) :
    viscousMaterialModulus η ω = Complex.I * ω * η := rfl

theorem inertoviscousModulus_def (η mR ω : ℝ) :
    inertoviscousModulus η mR ω = Complex.I * ω * η - (mR : ℂ) * (ω : ℂ) ^ 2 := rfl

/-- Equivalence between the inertoviscous complex dynamic modulus (Eq. (26)) and the parallel
viscoelastic–inerter correspondence modulus `𝒢_{ve}(ω) - m_R ω²`. -/
theorem inertoviscousModulus_eq_parallel (η mR ω : ℝ) :
    inertoviscousModulus η mR ω = parallelInerterModulus (viscousMaterialModulus η) mR ω := rfl

/-- Frequency-domain constitutive relation `ℱ{τ}(ω) = (iωη - ω² m_R) ℱ{γ}(ω)` obtained by
applying the two-sided Fourier transform to Eq. (25) (Eq. (26)). -/
theorem twoSidedFourier_inertoviscousStress {η mR : ℝ} {γ γ' γ'' : ℝ → ℝ} (ω : ℝ)
    (h1 : ∀ t, HasDerivAt γ (γ' t) t) (h2 : ∀ t, HasDerivAt γ' (γ'' t) t)
    (htop : Tendsto γ atTop (𝓝 0)) (hbot : Tendsto γ atBot (𝓝 0))
    (htop' : Tendsto γ' atTop (𝓝 0)) (hbot' : Tendsto γ' atBot (𝓝 0))
    (hγ : Integrable γ) (hγ' : Integrable γ') (hγ'' : Integrable γ'') :
    twoSidedFourier (inertoviscousStress η mR γ) ω =
      inertoviscousModulus η mR ω * twoSidedFourier γ ω := by
  have hderiv1 : deriv γ = γ' := funext fun t ↦ (h1 t).deriv
  have hderiv2 : deriv γ' = γ'' := funext fun t ↦ (h2 t).deriv
  have hstress : inertoviscousStress η mR γ = fun t ↦ η * γ' t + mR * γ'' t := by
    ext t
    rw [inertoviscousStress_def, hderiv1, hderiv2]
  rw [hstress, twoSidedFourier_add (hγ'.const_mul η) (hγ''.const_mul mR),
    twoSidedFourier_const_mul, twoSidedFourier_const_mul,
    twoSidedFourier_deriv ω h1 htop hbot hγ hγ',
    twoSidedFourier_second_deriv ω h1 h2 htop hbot htop' hbot' hγ hγ' hγ'',
    inertoviscousModulus_def]
  ring

/-- Complex dynamic fluidity `φ(ω) = iω / (iωη - ω² m_R) = 1 / (η + iω m_R) = (1/η) / (1 + iωτ)`
of the inertoviscous fluid (Eq. (27)). -/
theorem inertoviscousFluidity_eq {η m R ω : ℝ} (hω : ω ≠ 0) (hη : η ≠ 0) (hR : R ≠ 0) :
    complexDynamicFluidity (inertoviscousModulus η (distributedInertance m R)) ω =
      1 / ((η : ℂ) + Complex.I * ω * distributedInertance m R) ∧
    complexDynamicFluidity (inertoviscousModulus η (distributedInertance m R)) ω =
      (1 / (η : ℂ)) * (1 / (1 + Complex.I * ω * dissipationTime m R η)) := by
  rw [complexDynamicFluidity_def, inertoviscousModulus_def, distributedInertance_def,
    dissipationTime_def]
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hη_c : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hden2 : (η : ℂ) + Complex.I * (ω : ℂ) * ((m / (6 * Real.pi * R) : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul] at hre
    ring_nf at hre
    exact hη hre
  have hden3 : 1 + Complex.I * (ω : ℂ) * ((m / (6 * Real.pi * R * η) : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.zero_re, zero_mul] at hre
    ring_nf at hre
    exact one_ne_zero hre
  have hfac : Complex.I * (ω : ℂ) * (η : ℂ) -
      ((m / (6 * Real.pi * R) : ℝ) : ℂ) * (ω : ℂ) ^ 2 =
      (Complex.I * (ω : ℂ)) *
        ((η : ℂ) + Complex.I * (ω : ℂ) * ((m / (6 * Real.pi * R) : ℝ) : ℂ)) := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    apply Complex.ext <;> simp [-Complex.ofReal_pow, -Complex.ofReal_mul] ; ring
  have h1 : (Complex.I * (ω : ℂ)) /
      (Complex.I * (ω : ℂ) * (η : ℂ) -
        ((m / (6 * Real.pi * R) : ℝ) : ℂ) * (ω : ℂ) ^ 2) =
      1 / ((η : ℂ) + Complex.I * (ω : ℂ) * ((m / (6 * Real.pi * R) : ℝ) : ℂ)) := by
    rw [hfac]
    conv_lhs => arg 1; rw [← mul_one (Complex.I * (ω : ℂ))]
    exact mul_div_mul_left _ _ (mul_ne_zero hI hω_c)
  refine ⟨h1, ?_⟩
  rw [h1, div_mul_div_comm, one_mul, div_eq_div_iff hden2 (mul_ne_zero hη_c hden3)]
  field_simp
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_self, sub_zero]
  · exact mul_one η
  · rw [show 6 * Real.pi * R * η = (6 * Real.pi * R) * η by ring, ← div_div, mul_comm η _,
      mul_assoc, div_mul_cancel₀ _ hη]

/-- Power spectral density of Brownian motion in a memoryless Newtonian viscous fluid derived
via the inertoviscous rheological network (Eq. (28)), matching Eq. (15). -/
theorem inertoviscousPSD_eq_viscous (N : ℕ) (kB T : ℝ) {η m R ω : ℝ}
    (hω : ω ≠ 0) (hη : η ≠ 0) (hR : R ≠ 0) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity (inertoviscousModulus η (distributedInertance m R))) ω =
      viscousFluidPSD N kB T R η (dissipationTime m R η) ω := by
  rw [brownianPSDFromFluidity_def, (inertoviscousFluidity_eq hω hη hR).2, viscousFluidPSD_def]
  let τ := dissipationTime m R η
  have hre : ((1 / (η : ℂ)) * (1 / (1 + Complex.I * (ω : ℂ) * (τ : ℂ)))).re =
      (1 / η) * (1 / (1 + (ω * τ) ^ 2)) := by
    have hpref : (1 / (η : ℂ)) = (((1 / η : ℝ)) : ℂ) := by push_cast; rfl
    rw [hpref, Complex.re_ofReal_mul]
    congr 1
    rw [Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  rw [hre]
  ring

/-! ### 2. Harmonic Trap / Inertoviscoelastic Kelvin Solid (Eqs. (29)–(34)) -/

/-- Equivalence between the harmonic-trap equation of motion
`m r'' + ζ r' + k r = f_R` (Eq. (29)) and its mass-normalized form
`r'' + (1/τ) r' + ω₀² r = f_R / m` with `τ = m / (6πRη)` and `ω₀ = √(k / m)` (Eq. (30)). -/
theorem harmonicTrap_div_mass_iff {m R η k : ℝ} (hm : 0 < m) (hR : R ≠ 0) (hη : η ≠ 0)
    (hk : 0 ≤ k) (r r' r'' fR : ℝ) :
    m * r'' + stokesDrag R η * r' + k * r = fR ↔
      r'' + (1 / dissipationTime m R η) * r' + (Real.sqrt (k / m)) ^ 2 * r = fR / m := by
  let τ := dissipationTime m R η
  have hm_ne : m ≠ 0 := hm.ne'
  have hmul : τ * stokesDrag R η = m := dissipationTime_mul_stokesDrag m hR hη
  have hτ : τ ≠ 0 := fun h0 ↦ hm_ne (by simpa [h0] using hmul.symm)
  have hcancel_damp : m * ((1 / τ) * r') = stokesDrag R η * r' := by
    calc m * ((1 / τ) * r')
        = (τ * stokesDrag R η) * ((1 / τ) * r') := by rw [hmul]
      _ = (τ * (1 / τ)) * (stokesDrag R η * r') := by ring
      _ = stokesDrag R η * r' := by rw [mul_one_div_cancel hτ, one_mul]
  have hcancel_stiff : m * ((Real.sqrt (k / m)) ^ 2 * r) = k * r := by
    rw [Real.sq_sqrt (div_nonneg hk hm.le)]
    calc m * ((k / m) * r)
        = (m * (k / m)) * r := by ring
      _ = k * r := by rw [mul_div_cancel₀ k hm_ne]
  constructor <;> intro h
  · have h1 : m * (r'' + (1 / τ) * r' + (Real.sqrt (k / m)) ^ 2 * r) = fR := by
      rw [mul_add, mul_add, hcancel_damp, hcancel_stiff]
      exact h
    rw [← h1, mul_div_cancel_left₀ _ hm_ne]
  · have h1 := congrArg (m * ·) h
    rw [mul_div_cancel₀ fR hm_ne, mul_add, mul_add, hcancel_damp, hcancel_stiff] at h1
    exact h1

/-- Time-domain ODE equivalence between the harmonic-trap equation of motion
`m r''(t) + ζ r'(t) + k r(t) = f_R(t)` (Eq. (29)) and its mass-normalized form
`r''(t) + (1/τ) r'(t) + ω₀² r(t) = f_R(t) / m` with `τ = m / (6πRη)` and
`ω₀ = √(k / m)` (Eq. (30)). -/
theorem harmonicTrap_ode_div_mass_iff {m R η k : ℝ} (hm : 0 < m) (hR : R ≠ 0) (hη : η ≠ 0)
    (hk : 0 ≤ k) (r fR : ℝ → ℝ) (t : ℝ) :
    m * deriv (deriv r) t + stokesDrag R η * deriv r t + k * r t = fR t ↔
      deriv (deriv r) t + (1 / dissipationTime m R η) * deriv r t +
        (Real.sqrt (k / m)) ^ 2 * r t = fR t / m :=
  harmonicTrap_div_mass_iff hm hR hη hk (r t) (deriv r t) (deriv (deriv r) t) (fR t)

/-- Damping regimes of a harmonically trapped Brownian microsphere governed by
`r''(t) + (1/τ) r'(t) + ω₀² r(t) = f_R(t) / m` (Eq. (30)). -/
inductive HarmonicTrapDampingRegime
  | underdamped
  | criticallyDamped
  | overdamped
  deriving DecidableEq, Repr

/-- Classification of the harmonic trap oscillator into underdamped (`ω₀ τ > 1/2`), critically
damped (`ω₀ τ = 1/2`), or overdamped (`ω₀ τ < 1/2`). -/
@[expose] def classifyHarmonicTrap (ω₀ τ : ℝ) : HarmonicTrapDampingRegime :=
  if 1 / 2 < ω₀ * τ then .underdamped
  else if ω₀ * τ = 1 / 2 then .criticallyDamped
  else .overdamped

theorem classifyHarmonicTrap_def (ω₀ τ : ℝ) :
    classifyHarmonicTrap ω₀ τ =
      if 1 / 2 < ω₀ * τ then .underdamped
      else if ω₀ * τ = 1 / 2 then .criticallyDamped
      else .overdamped := rfl

/-- Trichotomy relating `ω₀ τ ⋛ 1/2` to the characteristic discriminant `(1/τ)² - 4 ω₀²` for
positive natural frequency `ω₀ > 0` and dissipation time `τ > 0` (Eq. (30)). -/
theorem harmonicTrapDamping_trichotomy {ω₀ τ : ℝ} (hω₀ : 0 < ω₀) (hτ : 0 < τ) :
    (classifyHarmonicTrap ω₀ τ = .underdamped ↔ (1 / τ) ^ 2 - 4 * ω₀ ^ 2 < 0) ∧
    (classifyHarmonicTrap ω₀ τ = .criticallyDamped ↔ (1 / τ) ^ 2 - 4 * ω₀ ^ 2 = 0) ∧
    (classifyHarmonicTrap ω₀ τ = .overdamped ↔ 0 < (1 / τ) ^ 2 - 4 * ω₀ ^ 2) := by
  have hdiff : (1 / τ) ^ 2 - 4 * ω₀ ^ 2 =
      4 * (1 / 2 - ω₀ * τ) * (1 / 2 + ω₀ * τ) / τ ^ 2 := by
    have hτ_ne : τ ≠ 0 := hτ.ne'
    field_simp
    ring
  have hpos_sum : 0 < 1 / 2 + ω₀ * τ := by positivity
  have hpos_tau : 0 < τ ^ 2 := sq_pos_of_pos hτ
  rw [classifyHarmonicTrap_def]
  split_ifs with h1 h2
  · refine ⟨?_, ?_, ?_⟩
    · simp only [true_iff]
      rw [hdiff]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hpos_sum)
        hpos_tau
    · simp only [false_iff]
      rw [hdiff]
      exact ne_of_lt (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hpos_sum)
        hpos_tau)
    · simp only [false_iff, not_lt]
      rw [hdiff]
      exact le_of_lt (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hpos_sum)
        hpos_tau)
  · refine ⟨?_, ?_, ?_⟩
    · simp only [false_iff, not_lt]
      rw [hdiff, h2]
      norm_num
    · simp only [true_iff]
      rw [hdiff, h2]
      norm_num
    · simp only [false_iff, not_lt]
      rw [hdiff, h2]
      norm_num
  · have hlt : ω₀ * τ < 1 / 2 := lt_of_le_of_ne (not_lt.mp h1) h2
    have hgt : 0 < (1 / τ) ^ 2 - 4 * ω₀ ^ 2 := by
      rw [hdiff]
      exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hpos_sum) hpos_tau
    refine ⟨?_, ?_, ?_⟩
    · simp only [false_iff, not_lt]
      exact le_of_lt hgt
    · simp only [false_iff]
      exact ne_of_gt hgt
    · simp only [true_iff]
      exact hgt

/-- Dimensionless network parameter identity `ω_R τ = √(G / m_R) τ = (1 / η) √(G m / (6πR))`
relating the undamped natural frequency `ω_R = √(G / m_R)` and dissipation time
`τ = m / (6πRη)`. -/
theorem naturalFreq_mul_dissipationTime {G m R η : ℝ}
    (hG : 0 ≤ G) (hm : 0 < m) (hR : 0 < R) (hη : 0 < η) :
    Real.sqrt (G / distributedInertance m R) * dissipationTime m R η =
      (1 / η) * Real.sqrt (G * m / (6 * Real.pi * R)) := by
  rw [distributedInertance_def, dissipationTime_def]
  set c : ℝ := 6 * Real.pi * R
  have hc : 0 < c := by positivity
  have hm_ne : m ≠ 0 := hm.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hη_ne : η ≠ 0 := hη.ne'
  have hrad : G / (m / c) = (G * m / c) * (c / m) ^ 2 := by
    field_simp
  rw [hrad, Real.sqrt_mul (by positivity) ((c / m) ^ 2), Real.sqrt_sq (by positivity)]
  calc Real.sqrt (G * m / c) * (c / m) * (m / (c * η))
      = Real.sqrt (G * m / c) * ((c / m) * (m / (c * η))) := by ring
    _ = (1 / η) * Real.sqrt (G * m / c) := by
          rw [show (c / m) * (m / (c * η)) = 1 / η by field_simp, mul_comm]

/-- Constitutive stress `τ(t) = G γ(t) + η γ'(t) + m_R γ''(t)` of the inertoviscoelastic Kelvin
solid (parallel spring `G`, dashpot `η`, and inerter `m_R`, Eq. (31)). -/
@[expose] def kelvinSolidStress (G η mR : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  G * γ t + η * deriv γ t + mR * deriv (deriv γ) t

/-- Complex dynamic modulus `𝒢_{ve}(ω) = G + iωη` of a Kelvin–Voigt viscoelastic solid. -/
@[expose] def kelvinMaterialModulus (G η ω : ℝ) : ℂ :=
  (G : ℂ) + Complex.I * ω * η

/-- Complex dynamic modulus `𝒢(ω) = G + iωη - ω² m_R` of the inertoviscoelastic Kelvin solid
(Eq. (32)). -/
@[expose] def kelvinSolidModulus (G η mR ω : ℝ) : ℂ :=
  (G : ℂ) + Complex.I * ω * η - (mR : ℂ) * (ω : ℂ) ^ 2

theorem kelvinSolidStress_def (G η mR : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    kelvinSolidStress G η mR γ t = G * γ t + η * deriv γ t + mR * deriv (deriv γ) t := rfl

theorem kelvinMaterialModulus_def (G η ω : ℝ) :
    kelvinMaterialModulus G η ω = (G : ℂ) + Complex.I * ω * η := rfl

theorem kelvinSolidModulus_def (G η mR ω : ℝ) :
    kelvinSolidModulus G η mR ω = (G : ℂ) + Complex.I * ω * η - (mR : ℂ) * (ω : ℂ) ^ 2 := rfl

/-- Equivalence between the inertoviscoelastic Kelvin solid complex dynamic modulus (Eq. (32))
and the parallel viscoelastic–inerter correspondence modulus `𝒢_{ve}(ω) - m_R ω²`. -/
theorem kelvinSolidModulus_eq_parallel (G η mR ω : ℝ) :
    kelvinSolidModulus G η mR ω = parallelInerterModulus (kelvinMaterialModulus G η) mR ω := rfl

/-- Frequency-domain constitutive relation `ℱ{τ}(ω) = (G + iωη - ω² m_R) ℱ{γ}(ω)` obtained by
applying the two-sided Fourier transform to Eq. (31) (Eq. (32)). -/
theorem twoSidedFourier_kelvinSolidStress {G η mR : ℝ} {γ γ' γ'' : ℝ → ℝ} (ω : ℝ)
    (h1 : ∀ t, HasDerivAt γ (γ' t) t) (h2 : ∀ t, HasDerivAt γ' (γ'' t) t)
    (htop : Tendsto γ atTop (𝓝 0)) (hbot : Tendsto γ atBot (𝓝 0))
    (htop' : Tendsto γ' atTop (𝓝 0)) (hbot' : Tendsto γ' atBot (𝓝 0))
    (hγ : Integrable γ) (hγ' : Integrable γ') (hγ'' : Integrable γ'') :
    twoSidedFourier (kelvinSolidStress G η mR γ) ω =
      kelvinSolidModulus G η mR ω * twoSidedFourier γ ω := by
  have hderiv1 : deriv γ = γ' := funext fun t ↦ (h1 t).deriv
  have hderiv2 : deriv γ' = γ'' := funext fun t ↦ (h2 t).deriv
  have hstress : kelvinSolidStress G η mR γ = fun t ↦ (G * γ t + η * γ' t) + mR * γ'' t := by
    ext t
    rw [kelvinSolidStress_def, hderiv1, hderiv2]
  have h12 : Integrable (fun t ↦ G * γ t + η * γ' t) := (hγ.const_mul G).add (hγ'.const_mul η)
  rw [hstress, twoSidedFourier_add h12 (hγ''.const_mul mR),
    twoSidedFourier_add (hγ.const_mul G) (hγ'.const_mul η),
    twoSidedFourier_const_mul, twoSidedFourier_const_mul, twoSidedFourier_const_mul,
    twoSidedFourier_deriv ω h1 htop hbot hγ hγ',
    twoSidedFourier_second_deriv ω h1 h2 htop hbot htop' hbot' hγ hγ' hγ'',
    kelvinSolidModulus_def]
  ring

/-- Complex dynamic fluidity `φ(ω) = iω / (G + iωη - ω² m_R)` of the inertoviscoelastic Kelvin
solid in terms of the squared natural frequency `ω_R² = G / m_R` and dissipation time
`τ = m_R / η` for `G ≠ 0 ∨ ω ≠ 0` (Eq. (33)). -/
theorem kelvinSolidFluidity_eq {G η mR ω : ℝ}
    (hη : 0 < η) (hmR : 0 < mR) (hGω : G ≠ 0 ∨ ω ≠ 0) :
    complexDynamicFluidity (kelvinSolidModulus G η mR) ω =
      (1 / (mR : ℂ)) *
        ((((ω ^ 2 / (mR / η) : ℝ) : ℂ) + Complex.I * ((ω * (G / mR - ω ^ 2) : ℝ) : ℂ)) /
          ((((G / mR - ω ^ 2) ^ 2 + (ω / (mR / η)) ^ 2 : ℝ) : ℂ))) := by
  rw [complexDynamicFluidity_def, kelvinSolidModulus_def]
  have hτ : 0 < mR / η := div_pos hmR hη
  have hden2_pos : 0 < (G / mR - ω ^ 2) ^ 2 + (ω / (mR / η)) ^ 2 := by
    by_cases hω : ω = 0
    · subst hω
      have hG : G ≠ 0 := hGω.resolve_right (not_not.mpr rfl)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_div,
        add_zero]
      exact sq_pos_of_ne_zero (div_ne_zero hG hmR.ne')
    · positivity
  have hden1 : (G : ℂ) + Complex.I * (ω : ℂ) * (η : ℂ) -
      (mR : ℂ) * (ω : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, one_mul, mul_zero, sub_zero] at him
    ring_nf at him
    have hω0 : ω = 0 := (mul_eq_zero.mp him).resolve_right hη.ne'
    have hre := congrArg Complex.re h0
    rw [hω0] at hre
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sub_zero, Complex.ofReal_re, Complex.zero_re] at hre
    exact hGω.elim (fun hG ↦ hG hre) (fun hω ↦ hω hω0)
  have hden2 : (((G / mR - ω ^ 2) ^ 2 + (ω / (mR / η)) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden2_pos.ne'
  have hmR_c : (mR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR.ne'
  have hη_c : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  rw [← mul_div_assoc, div_eq_div_iff hden1 hden2]
  push_cast
  field_simp
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_sub]
  apply Complex.ext <;>
    simp [-Complex.ofReal_pow, -Complex.ofReal_mul, -Complex.ofReal_add,
      -Complex.ofReal_sub] <;>
    ring

/-- Natural angular frequency equivalence `ω_R = √(G / m_R) = √(6πRG / m) = √(k / m)` linking
the inertoviscoelastic Kelvin solid stiffness `G`, distributed inertance `m_R = m / (6πR)`, and
harmonic trap spring constant `k = 6πRG` (Eq. (33)). -/
theorem kelvinNaturalFreq_eq_harmonicTrap {G m R k : ℝ}
    (hR : R ≠ 0) (hk : k = 6 * Real.pi * R * G) :
    Real.sqrt (G / distributedInertance m R) = Real.sqrt (6 * Real.pi * R * G / m) ∧
      Real.sqrt (6 * Real.pi * R * G / m) = Real.sqrt (k / m) := by
  refine ⟨?_, ?_⟩
  · rw [distributedInertance_def]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      congr 1
      field_simp
  · rw [hk]

/-- Closed-form power spectral density of Brownian motion in a harmonic trap (Kelvin solid)
in terms of the dimensionless frequency `ωτ` and dimensionless stiffness parameter
`(ω_R τ)² = (G / m_R) τ²` for `G ≠ 0 ∨ ω ≠ 0` (Eq. (34)). -/
theorem kelvinSolidPSD_eq (N : ℕ) (kB T : ℝ) {G η m R ω : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hR : 0 < R) (hGω : G ≠ 0 ∨ ω ≠ 0) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity
          (kelvinSolidModulus G η (distributedInertance m R))) ω =
      ((N * kB * T) / (3 * Real.pi * R * η)) *
        ((ω * dissipationTime m R η) ^ 2 /
          (((G / distributedInertance m R) * (dissipationTime m R η) ^ 2 -
              (ω * dissipationTime m R η) ^ 2) ^ 2 +
            (ω * dissipationTime m R η) ^ 2)) := by
  have hmR : 0 < distributedInertance m R := by
    rw [distributedInertance_def]
    positivity
  have hτ : 0 < dissipationTime m R η := by
    rw [dissipationTime_def]
    positivity
  rw [brownianPSDFromFluidity_def, kelvinSolidFluidity_eq hη hmR hGω]
  have hre : ((1 / (distributedInertance m R : ℂ)) *
      ((((ω ^ 2 / (distributedInertance m R / η) : ℝ) : ℂ) +
        Complex.I * ((ω * (G / distributedInertance m R - ω ^ 2) : ℝ) : ℂ)) /
        ((((G / distributedInertance m R - ω ^ 2) ^ 2 +
          (ω / (distributedInertance m R / η)) ^ 2 : ℝ) : ℂ)))).re =
      (1 / distributedInertance m R) *
        ((ω ^ 2 / (distributedInertance m R / η)) /
          ((G / distributedInertance m R - ω ^ 2) ^ 2 +
            (ω / (distributedInertance m R / η)) ^ 2)) := by
    have hpref : (1 / (distributedInertance m R : ℂ)) =
        (((1 / distributedInertance m R : ℝ)) : ℂ) := by push_cast; rfl
    rw [hpref, Complex.re_ofReal_mul]
    congr 1
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  have hτ_eq : distributedInertance m R / η = dissipationTime m R η :=
    distributedInertance_div_viscosity m R η
  rw [hτ_eq, distributedInertance_def, dissipationTime_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR_ne : R ≠ 0 := hR.ne'
  have hη_ne : η ≠ 0 := hη.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hden1 : (G / (m / (6 * Real.pi * R)) - ω ^ 2) ^ 2 +
      (ω / (m / (6 * Real.pi * R * η))) ^ 2 ≠ 0 := by
    by_cases hω : ω = 0
    · subst hω
      have hG : G ≠ 0 := hGω.resolve_right (not_not.mpr rfl)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_div,
        add_zero]
      exact (sq_pos_of_ne_zero (div_ne_zero hG (by positivity))).ne'
    · positivity
  have hden2 : (G / (m / (6 * Real.pi * R)) * (m / (6 * Real.pi * R * η)) ^ 2 -
      (ω * (m / (6 * Real.pi * R * η))) ^ 2) ^ 2 +
      (ω * (m / (6 * Real.pi * R * η))) ^ 2 ≠ 0 := by
    by_cases hω : ω = 0
    · subst hω
      have hG : G ≠ 0 := hGω.resolve_right (not_not.mpr rfl)
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        add_zero]
      exact (sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hG (by positivity)) (by positivity))).ne'
    · positivity
  field_simp

/-- At zero frequency (`ω = 0`), a harmonically trapped particle (`G ≠ 0`) has vanishing power
spectral density `S(0) = 0` (Eq. (34)). -/
theorem kelvinSolidPSD_zero_freq (N : ℕ) (kB T : ℝ) {G η m R : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hR : 0 < R) (hG : G ≠ 0) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity
          (kelvinSolidModulus G η (distributedInertance m R))) 0 = 0 := by
  rw [kelvinSolidPSD_eq N kB T hη hm hR (Or.inl hG)]
  simp

/-- When the trap stiffness vanishes (`G = 0`), the Kelvin solid power spectrum reduces to the
memoryless Newtonian viscous fluid power spectrum Eq. (15) / Eq. (28). -/
theorem kelvinSolidPSD_zero_stiffness (N : ℕ) (kB T : ℝ) {η m R ω : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hR : 0 < R) (hω : ω ≠ 0) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity
          (kelvinSolidModulus 0 η (distributedInertance m R))) ω =
      viscousFluidPSD N kB T R η (dissipationTime m R η) ω := by
  rw [kelvinSolidPSD_eq N kB T hη hm hR (Or.inr hω), viscousFluidPSD_def]
  have hτ : dissipationTime m R η ≠ 0 := by
    rw [dissipationTime_def]
    positivity
  have hωτ : ω * dissipationTime m R η ≠ 0 := mul_ne_zero hω hτ
  simp only [zero_div]
  field_simp
  ring

end Papers.arxiv_2602_02297
