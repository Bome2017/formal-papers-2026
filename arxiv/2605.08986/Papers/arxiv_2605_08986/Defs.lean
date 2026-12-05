module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. I. Jafarov, S. M. Nagiyev, J. Van der
   Jeugt, "Impact of the non-canonical approach to the exact solution of the ideal
   one-dimensional electron gas confined with an anisotropic quantum wire of oscillator-shaped
   profile", arXiv:2605.08986 (v1), https://arxiv.org/abs/2605.08986v1, DOI:
   https://doi.org/10.1140/epjp/s13360-026-07764-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Definitions for the Anisotropic Quantum Wire with Position-Dependent Mass

Core mathematical definitions, differential operators, canonical and non-canonical stationary
wavefunctions, energy spectra, and algebraic/calculus APIs for the ideal one-dimensional electron
gas confined by an anisotropic oscillator-profile quantum wire with radial position-dependent
effective mass (`arXiv:2605.08986v1`).

## Main declarations

* Physical parameters and position-dependent mass: `lambda0`, `pdmMass`, `harmonicPotential`,
  `pdmPotential`, `effectiveRadialPotential`, `contactCoord`.
* Differential and momentum operators: `partialX`, `partialY`, `partialZ`, `partialX2D`,
  `partialY2D`, `momCanX`, `momCanY`, `momCanZ`, `momCanX2D`, `momCanY2D`, `reflectionXY`,
  `reflectionXY3D`, `momNonCanX2D`, `momNonCanY2D`, `momNonCanX3D`, `momNonCanY3D`,
  `vonRoosCanKinetic2D`, `vonRoosCanKinetic3D`, `vonRoosCanHamiltonian3D`,
  `vonRoosNonCanKinetic2D`, `vonRoosNonCanKinetic3D`, `vonRoosNonCanHamiltonian3D`.
* Canonical eigenstates and spectrum: `axialWavefn`, `axialEnergy`, `canonicalAngularWavefn`,
  `canonicalLaguerreIndex`, `canonicalRadNorm`, `canonicalRadialWavefn`, `canonicalEnergy`,
  `canonicalTotalEnergy`, `canonicalWavefn2D`, `canonicalWavefn3D`.
* Non-canonical eigenstates and spectrum (including literal-source and repaired normalizations):
  `paperPhaseSign`, `oddParityPhaseSign`, `nonCanonicalOddQuantumNum`,
  `nonCanonicalEvenQuantumNum`, `nonCanonicalOddAngNormPaper`, `nonCanonicalOddAngNorm`,
  `nonCanonicalEvenAngNormPaper`, `nonCanonicalEvenAngNorm`,
  `nonCanonicalOddAngularWavefnPaper`, `nonCanonicalOddAngularWavefn`,
  `nonCanonicalEvenAngularWavefnPaper`, `nonCanonicalEvenAngularWavefn`,
  `nonCanonicalEvenRadExponent`, `nonCanonicalOddRadExponent`, `nonCanonicalEvenRadNorm`,
  `nonCanonicalOddRadNorm`, `nonCanonicalEvenRadialWavefn`, `nonCanonicalOddRadialWavefn`,
  `nonCanonicalEvenEnergy`, `nonCanonicalOddEnergy`, `nonCanonicalEvenTotalEnergy`,
  `nonCanonicalOddTotalEnergy`, `nonCanonicalEvenWavefn2D`, `nonCanonicalOddWavefn2D`,
  `nonCanonicalEvenWavefn3D`, `nonCanonicalOddWavefn3D`.

## Source correspondence

* `eij-smn-jvdj-qw-pdm-epjp-final.tex` (`arXiv:2605.08986v1`):
  - `\label{p-uc-osc}`, `\label{mom-can}`: `harmonicPotential`,
    `vonRoosCanHamiltonian3D`, `momCanX`, `momCanY`, `momCanZ`.
  - `\label{z-wf}`, `\label{wf-phi-01}`: `axialWavefn`, `canonicalAngularWavefn`.
  - `\label{m-rho}`, `\label{cpt}`: `lambda0`, `pdmMass`, `contactCoord`.
  - `\label{e-rho-phi}`,
    `\label{total-wf}`: `canonicalEnergy`, `canonicalTotalEnergy`, `canonicalRadialWavefn`,
    `canonicalWavefn2D`, `canonicalWavefn3D`.
  - `\label{p-ncan}`, `\label{psit-odd-01}`: non-canonical operators, angular/radial
    wavefunctions, and energy spectra.

## Formalization Notes

See `Papers/arxiv_2605_08986/README.md` (`## Formalization Notes`) for details on the angular
`\sqrt{2}` normalization factor and `\hat{R}`-parity sign in the non-canonical odd states.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter
open scoped Nat Topology

section ParametersAndMass

/-- Characteristic inverse length scale `\lambda_0 = \sqrt{m_0 \omega / \hbar}`. -/
noncomputable def lambda0 (m₀ ω ℏ : ℝ) : ℝ :=
  Real.sqrt (m₀ * ω / ℏ)

/-- Definitional expansion of `lambda0`. -/
theorem lambda0_def (m₀ ω ℏ : ℝ) :
    lambda0 m₀ ω ℏ = Real.sqrt (m₀ * ω / ℏ) := by rfl

/-- Positivity of `\lambda_0` when `m_0, \omega, \hbar > 0`. -/
theorem lambda0_pos {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) :
    0 < lambda0 m₀ ω ℏ :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hm₀ hω) hℏ)

/-- Non-vanishing of `\lambda_0` when `m_0, \omega, \hbar > 0`. -/
theorem lambda0_ne_zero {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) :
    lambda0 m₀ ω ℏ ≠ 0 :=
  (lambda0_pos hm₀ hω hℏ).ne'

/-- Square identity `\lambda_0^2 = m_0 \omega / \hbar` for nonnegative parameters. -/
theorem lambda0_sq {m₀ ω ℏ : ℝ} (hm₀ : 0 ≤ m₀) (hω : 0 ≤ ω) (hℏ : 0 ≤ ℏ) :
    lambda0 m₀ ω ℏ ^ 2 = m₀ * ω / ℏ :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hm₀ hω) hℏ)

/-- Radial position-dependent effective mass `M(\rho) = m_0 \lambda_0^{2a} (\rho^2)^a`. -/
noncomputable def pdmMass (m₀ ω ℏ a ρ : ℝ) : ℝ :=
  m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * (ρ ^ 2) ^ a

/-- Definitional expansion of `pdmMass`. -/
theorem pdmMass_def (m₀ ω ℏ a ρ : ℝ) :
    pdmMass m₀ ω ℏ a ρ = m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * (ρ ^ 2) ^ a := by rfl

/-- Equivalent `rpow` expression for `pdmMass` on positive radii `\rho > 0`. -/
theorem pdmMass_eq_rpow_of_pos {m₀ ω ℏ : ℝ} (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    pdmMass m₀ ω ℏ a ρ = m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) := by
  rw [pdmMass_def, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le, Nat.cast_ofNat, mul_comm 2 a]

/-- Parity symmetry `M(-\rho) = M(\rho)`. -/
@[simp]
theorem pdmMass_neg (m₀ ω ℏ a ρ : ℝ) :
    pdmMass m₀ ω ℏ a (-ρ) = pdmMass m₀ ω ℏ a ρ := by
  simp [pdmMass_def]

/-- Positivity of `pdmMass` for `m_0, \omega, \hbar > 0` and `\rho \ne 0`. -/
theorem pdmMass_pos {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (a : ℝ) {ρ : ℝ}
    (hρ : ρ ≠ 0) :
    0 < pdmMass m₀ ω ℏ a ρ := by
  rw [pdmMass_def]
  exact mul_pos (mul_pos hm₀ (Real.rpow_pos_of_pos (lambda0_pos hm₀ hω hℏ) _))
    (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hρ) _)

/-- Constant-mass limit `a = 0` recovers `m_0`. -/
@[simp]
theorem pdmMass_zero_param (m₀ ω ℏ ρ : ℝ) :
    pdmMass m₀ ω ℏ 0 ρ = m₀ := by
  simp [pdmMass_def]

/-- First derivative of `pdmMass` at `\rho > 0`. -/
theorem hasDerivAt_pdmMass {m₀ ω ℏ : ℝ} (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (pdmMass m₀ ω ℏ a)
      (2 * a / ρ * pdmMass m₀ ω ℏ a ρ) ρ := by
  have hd : HasDerivAt (fun t : ℝ ↦ m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * t ^ (2 * a))
      (m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * ((2 * a) * ρ ^ (2 * a - 1))) ρ :=
    (Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).const_mul _
  refine hd.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [eventually_gt_nhds hρ] with t ht
    exact pdmMass_eq_rpow_of_pos a ht
  · rw [pdmMass_eq_rpow_of_pos a hρ,
      show 2 * a - 1 = 2 * a + (-1) by ring, Real.rpow_add hρ, Real.rpow_neg_one]
    ring

/-- Logarithmic derivative `M'(\rho) / M(\rho) = 2a / \rho` for `\rho > 0`. -/
theorem deriv_pdmMass_div {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (a : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ = 2 * a / ρ := by
  rw [(hasDerivAt_pdmMass a hρ).deriv, mul_div_cancel_right₀ _
    (pdmMass_pos hm₀ hω hℏ a hρ.ne').ne']

/-- Second derivative `M''(\rho) / M(\rho) = 2a(2a - 1) / \rho^2` for `\rho > 0`. -/
theorem deriv_deriv_pdmMass_div {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (a : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ = 2 * a * (2 * a - 1) / ρ ^ 2 := by
  have heq : Set.EqOn (deriv (pdmMass m₀ ω ℏ a))
      (fun t : ℝ ↦ 2 * a * m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * t ^ (2 * a - 1))
      (Set.Ioi 0) := by
    intro t ht
    dsimp only
    rw [(hasDerivAt_pdmMass a ht).deriv, pdmMass_eq_rpow_of_pos a ht,
      show 2 * a - 1 = 2 * a + (-1) by ring, Real.rpow_add ht, Real.rpow_neg_one]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * a * m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * t ^ (2 * a - 1))
      (2 * a * m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * ((2 * a - 1) * ρ ^ (2 * a - 2))) ρ := by
    convert (Real.hasDerivAt_rpow_const (p := 2 * a - 1) (Or.inl hρ.ne')).const_mul _ using 2
    ring
  have hev : deriv (pdmMass m₀ ω ℏ a) =ᶠ[𝓝 ρ]
      (fun t : ℝ ↦ 2 * a * m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * t ^ (2 * a - 1)) :=
    heq.eventuallyEq_of_mem (Ioi_mem_nhds hρ)
  have hd2 : HasDerivAt (deriv (pdmMass m₀ ω ℏ a))
      (2 * a * m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * ((2 * a - 1) * ρ ^ (2 * a - 2))) ρ :=
    hd.congr_of_eventuallyEq hev
  rw [hd2.deriv, pdmMass_eq_rpow_of_pos a hρ]
  have hρne : ρ ≠ 0 := hρ.ne'
  have hm_ne : m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) ≠ 0 :=
    (mul_pos hm₀ (Real.rpow_pos_of_pos (lambda0_pos hm₀ hω hℏ) _)).ne'
  have hpow : ρ ^ (2 * a - 2) = ρ ^ (2 * a) / ρ ^ 2 := by
    rw [show 2 * a - 2 = 2 * a + (-2) by ring, Real.rpow_add hρ, Real.rpow_neg hρ.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  rw [hpow]
  have hrpow_ne : ρ ^ (2 * a) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  have hlam_ne : lambda0 m₀ ω ℏ ^ (2 * a) ≠ 0 :=
    (Real.rpow_pos_of_pos (lambda0_pos hm₀ hω hℏ) _).ne'
  field_simp [hm_ne, hrpow_ne, hρne, hlam_ne]

/-- Circular harmonic oscillator potential `V(x, y) = \frac{1}{2} m_0 \omega^2 (x^2 + y^2)`. -/
noncomputable def harmonicPotential (m₀ ω x y : ℝ) : ℝ :=
  m₀ * ω ^ 2 / 2 * (x ^ 2 + y ^ 2)

/-- Definitional expansion of `harmonicPotential`. -/
theorem harmonicPotential_def (m₀ ω x y : ℝ) :
    harmonicPotential m₀ ω x y = m₀ * ω ^ 2 / 2 * (x ^ 2 + y ^ 2) := by rfl

/-- Effective position-dependent harmonic potential `\frac{1}{2} M(\rho) \omega^2 (x^2 + y^2)`. -/
noncomputable def pdmPotential (m₀ ω ℏ a x y : ℝ) : ℝ :=
  pdmMass m₀ ω ℏ a (Real.sqrt (x ^ 2 + y ^ 2)) * ω ^ 2 / 2 * (x ^ 2 + y ^ 2)

/-- Definitional expansion of `pdmPotential`. -/
theorem pdmPotential_def (m₀ ω ℏ a x y : ℝ) :
    pdmPotential m₀ ω ℏ a x y =
      pdmMass m₀ ω ℏ a (Real.sqrt (x ^ 2 + y ^ 2)) * ω ^ 2 / 2 * (x ^ 2 + y ^ 2) := by rfl

/-- Radial profile of the effective oscillator potential `\frac{1}{2} M(\rho) \omega^2 \rho^2`. -/
noncomputable def effectiveRadialPotential (m₀ ω ℏ a ρ : ℝ) : ℝ :=
  pdmMass m₀ ω ℏ a ρ * ω ^ 2 / 2 * ρ ^ 2

/-- Definitional expansion of `effectiveRadialPotential`. -/
theorem effectiveRadialPotential_def (m₀ ω ℏ a ρ : ℝ) :
    effectiveRadialPotential m₀ ω ℏ a ρ = pdmMass m₀ ω ℏ a ρ * ω ^ 2 / 2 * ρ ^ 2 := by rfl

/-- Polar equality relating `pdmPotential` and `effectiveRadialPotential`. -/
@[simp]
theorem pdmPotential_polar (m₀ ω ℏ a ρ θ : ℝ) :
    pdmPotential m₀ ω ℏ a (ρ * Real.cos θ) (ρ * Real.sin θ) =
      effectiveRadialPotential m₀ ω ℏ a |ρ| := by
  have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
    calc (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
        = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [pdmPotential_def, effectiveRadialPotential_def, hsq, Real.sqrt_sq_eq_abs, sq_abs]

/-- At `a = 0`, `effectiveRadialPotential` reduces to the circular harmonic oscillator. -/
@[simp]
theorem effectiveRadialPotential_zero_param (m₀ ω ℏ ρ : ℝ) :
    effectiveRadialPotential m₀ ω ℏ 0 ρ = m₀ * ω ^ 2 / 2 * ρ ^ 2 := by
  rw [effectiveRadialPotential_def, pdmMass_zero_param]

/-- At `a = -1`, `effectiveRadialPotential` degenerates to the constant `\frac{1}{2}\hbar\omega`
for all `\rho \ne 0` (motivating the restriction `-1 < a`). -/
theorem effectiveRadialPotential_neg_one {m₀ ω ℏ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    effectiveRadialPotential m₀ ω ℏ (-1) ρ = ℏ * ω / 2 := by
  rw [effectiveRadialPotential_def, pdmMass_def]
  have hlam : lambda0 m₀ ω ℏ ^ (2 * (-1 : ℝ)) = (m₀ * ω / ℏ)⁻¹ := by
    rw [show (2 * (-1 : ℝ)) = -(2 : ℕ) by norm_num, Real.rpow_neg (lambda0_pos hm₀ hω hℏ).le,
      Real.rpow_natCast, lambda0_sq hm₀.le hω.le hℏ.le]
  have hr : (ρ ^ 2) ^ (-1 : ℝ) = (ρ ^ 2)⁻¹ := by
    rw [Real.rpow_neg_one]
  rw [hlam, hr]
  have hmne : m₀ ≠ 0 := hm₀.ne'
  have hωne : ω ≠ 0 := hω.ne'
  have hℏne : ℏ ≠ 0 := hℏ.ne'
  have hρne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  field_simp [hmne, hωne, hℏne, hρne]

/-- Contact point coordinate `\xi(\rho) = (\lambda_0^{a+1} / \sqrt{a+1}) \rho^{a+1}`. -/
noncomputable def contactCoord (m₀ ω ℏ a ρ : ℝ) : ℝ :=
  (lambda0 m₀ ω ℏ) ^ (a + 1) / Real.sqrt (a + 1) * ρ ^ (a + 1)

/-- Definitional expansion of `contactCoord`. -/
theorem contactCoord_def (m₀ ω ℏ a ρ : ℝ) :
    contactCoord m₀ ω ℏ a ρ =
      (lambda0 m₀ ω ℏ) ^ (a + 1) / Real.sqrt (a + 1) * ρ ^ (a + 1) := by rfl

/-- Positivity of `contactCoord` for `m_0, \omega, \hbar > 0`, `-1 < a`, and `\rho > 0`. -/
theorem contactCoord_pos {m₀ ω ℏ a ρ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    (ha : -1 < a) (hρ : 0 < ρ) :
    0 < contactCoord m₀ ω ℏ a ρ := by
  rw [contactCoord_def]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (lambda0_pos hm₀ hω hℏ) _)
    (Real.sqrt_pos.mpr (by linarith))) (Real.rpow_pos_of_pos hρ _)

/-- Square identity for the contact coordinate `\xi(\rho)^2`. -/
theorem contactCoord_sq {a ρ : ℝ} (ha : -1 < a) (hρ : 0 ≤ ρ) (m₀ ω ℏ : ℝ) :
    contactCoord m₀ ω ℏ a ρ ^ 2 =
      (lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1)) := by
  have hlam_nn : 0 ≤ lambda0 m₀ ω ℏ := by
    rw [lambda0_def]
    exact Real.sqrt_nonneg _
  rw [contactCoord_def, mul_pow, div_pow, Real.sq_sqrt (by linarith),
    ← Real.rpow_natCast (lambda0 m₀ ω ℏ ^ (a + 1)) 2,
    ← Real.rpow_natCast (ρ ^ (a + 1)) 2,
    ← Real.rpow_mul hlam_nn, ← Real.rpow_mul hρ]
  norm_num; ring_nf

/-- Derivative of `\rho \mapsto \xi(\rho)` for `\rho > 0`. -/
theorem hasDerivAt_contactCoord (m₀ ω ℏ a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (contactCoord m₀ ω ℏ a)
      ((lambda0 m₀ ω ℏ) ^ (a + 1) / Real.sqrt (a + 1) * ((a + 1) * ρ ^ a)) ρ := by
  have hfun : contactCoord m₀ ω ℏ a =
      fun t : ℝ ↦ (lambda0 m₀ ω ℏ) ^ (a + 1) / Real.sqrt (a + 1) * t ^ (a + 1) := by
    ext t; rw [contactCoord_def]
  rw [hfun]
  simpa [add_sub_cancel_right] using
    (Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl hρ.ne')).const_mul
      ((lambda0 m₀ ω ℏ) ^ (a + 1) / Real.sqrt (a + 1))

end ParametersAndMass

section DifferentialOperators

/-- Partial derivative `\partial_x \psi(x, y, z)`. -/
noncomputable def partialX (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ ψ (t, y, z)) x

/-- Partial derivative `\partial_y \psi(x, y, z)`. -/
noncomputable def partialY (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ ψ (x, t, z)) y

/-- Partial derivative `\partial_z \psi(x, y, z)`. -/
noncomputable def partialZ (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ ψ (x, y, t)) z

/-- 2D partial derivative `\partial_x u(x, y)`. -/
noncomputable def partialX2D (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ u (t, y)) x

/-- 2D partial derivative `\partial_y u(x, y)`. -/
noncomputable def partialY2D (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ u (x, t)) y

/-- Definitional expansion of `partialX`. -/
theorem partialX_def (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    partialX ψ x y z = deriv (fun t : ℝ ↦ ψ (t, y, z)) x := by rfl

/-- Definitional expansion of `partialY`. -/
theorem partialY_def (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    partialY ψ x y z = deriv (fun t : ℝ ↦ ψ (x, t, z)) y := by rfl

/-- Definitional expansion of `partialZ`. -/
theorem partialZ_def (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    partialZ ψ x y z = deriv (fun t : ℝ ↦ ψ (x, y, t)) z := by rfl

/-- Definitional expansion of `partialX2D`. -/
theorem partialX2D_def (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    partialX2D u x y = deriv (fun t : ℝ ↦ u (t, y)) x := by rfl

/-- Definitional expansion of `partialY2D`. -/
theorem partialY2D_def (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    partialY2D u x y = deriv (fun t : ℝ ↦ u (x, t)) y := by rfl

/-- Canonical momentum operator `\hat{p}_x = -i\hbar \partial_x` on 3D wavefunctions. -/
noncomputable def momCanX (ℏ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * partialX ψ x y z

/-- Canonical momentum operator `\hat{p}_y = -i\hbar \partial_y` on 3D wavefunctions. -/
noncomputable def momCanY (ℏ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * partialY ψ x y z

/-- Canonical momentum operator `\hat{p}_z = -i\hbar \partial_z` on 3D wavefunctions. -/
noncomputable def momCanZ (ℏ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * partialZ ψ x y z

/-- Canonical momentum operator `\hat{p}_x = -i\hbar \partial_x` on 2D transverse functions. -/
noncomputable def momCanX2D (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * partialX2D u x y

/-- Canonical momentum operator `\hat{p}_y = -i\hbar \partial_y` on 2D transverse functions. -/
noncomputable def momCanY2D (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * partialY2D u x y

/-- Definitional expansion of `momCanX`. -/
theorem momCanX_def (ℏ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    momCanX ℏ ψ x y z = -(Complex.I * (ℏ : ℂ)) * partialX ψ x y z := by rfl

/-- Definitional expansion of `momCanY`. -/
theorem momCanY_def (ℏ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    momCanY ℏ ψ x y z = -(Complex.I * (ℏ : ℂ)) * partialY ψ x y z := by rfl

/-- Definitional expansion of `momCanZ`. -/
theorem momCanZ_def (ℏ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    momCanZ ℏ ψ x y z = -(Complex.I * (ℏ : ℂ)) * partialZ ψ x y z := by rfl

/-- Definitional expansion of `momCanX2D`. -/
theorem momCanX2D_def (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    momCanX2D ℏ u x y = -(Complex.I * (ℏ : ℂ)) * partialX2D u x y := by rfl

/-- Definitional expansion of `momCanY2D`. -/
theorem momCanY2D_def (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    momCanY2D ℏ u x y = -(Complex.I * (ℏ : ℂ)) * partialY2D u x y := by rfl

/-- Simultaneous spatial reflection `(\hat{R} u)(x, y) = u(-x, -y)` in the `(x, y)` plane. -/
def reflectionXY (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  u (-x, -y)

/-- Spatial reflection `(\hat{R} \psi)(x, y, z) = \psi(-x, -y, z)` in `(x, y)` fixing `z`. -/
def reflectionXY3D (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  ψ (-x, -y, z)

/-- Pointwise evaluation of `reflectionXY`. -/
@[simp]
theorem reflectionXY_apply (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    reflectionXY u x y = u (-x, -y) := by rfl

/-- Pointwise evaluation of `reflectionXY3D`. -/
@[simp]
theorem reflectionXY3D_apply (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    reflectionXY3D ψ x y z = ψ (-x, -y, z) := by rfl

/-- Involution property `\hat{R}^2 u = u`. -/
theorem reflectionXY_involutive (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    reflectionXY (fun p : ℝ × ℝ ↦ reflectionXY u p.1 p.2) x y = u (x, y) := by
  simp

/-- Non-canonical momentum `\hat{p}_x^p` on 2D transverse functions:
`\hat{p}_x^p u(x,y) = -i\hbar \partial_x u(x,y) + i\hbar \frac{\gamma - 1/2}{x} u(-x,-y)`. -/
noncomputable def momNonCanX2D (ℏ γ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  momCanX2D ℏ u x y + Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / x : ℝ) : ℂ) * reflectionXY u x y

/-- Non-canonical momentum `\hat{p}_y^p` on 2D transverse functions:
`\hat{p}_y^p u(x,y) = -i\hbar \partial_y u(x,y) + i\hbar \frac{\gamma - 1/2}{y} u(-x,-y)`. -/
noncomputable def momNonCanY2D (ℏ γ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  momCanY2D ℏ u x y + Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / y : ℝ) : ℂ) * reflectionXY u x y

/-- Non-canonical momentum `\hat{p}_x^p` on 3D wavefunctions. -/
noncomputable def momNonCanX3D (ℏ γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  momCanX ℏ ψ x y z + Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / x : ℝ) : ℂ) * reflectionXY3D ψ x y z

/-- Non-canonical momentum `\hat{p}_y^p` on 3D wavefunctions. -/
noncomputable def momNonCanY3D (ℏ γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) : ℂ :=
  momCanY ℏ ψ x y z + Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / y : ℝ) : ℂ) * reflectionXY3D ψ x y z

/-- Definitional expansion of `momNonCanX2D`. -/
theorem momNonCanX2D_def (ℏ γ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    momNonCanX2D ℏ γ u x y =
      momCanX2D ℏ u x y +
        Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / x : ℝ) : ℂ) * reflectionXY u x y := by rfl

/-- Definitional expansion of `momNonCanY2D`. -/
theorem momNonCanY2D_def (ℏ γ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    momNonCanY2D ℏ γ u x y =
      momCanY2D ℏ u x y +
        Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / y : ℝ) : ℂ) * reflectionXY u x y := by rfl

/-- Definitional expansion of `momNonCanX3D`. -/
theorem momNonCanX3D_def (ℏ γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    momNonCanX3D ℏ γ ψ x y z =
      momCanX ℏ ψ x y z +
        Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / x : ℝ) : ℂ) * reflectionXY3D ψ x y z := by rfl

/-- Definitional expansion of `momNonCanY3D`. -/
theorem momNonCanY3D_def (ℏ γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    momNonCanY3D ℏ γ ψ x y z =
      momCanY ℏ ψ x y z +
        Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / y : ℝ) : ℂ) * reflectionXY3D ψ x y z := by rfl

/-- Symmetric von Roos (`\alpha = \gamma_{vR} = -1/4`, `\beta = -1/2`) transverse kinetic
operator on 2D functions `u(x, y)` with radial mass `M(\rho)`. -/
noncomputable def vonRoosCanKinetic2D (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  let mNegQuarter (p : ℝ × ℝ) : ℂ := (M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ)
  let mNegHalf (p : ℝ × ℝ) : ℂ := (M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ)
  let uq (p : ℝ × ℝ) : ℂ := mNegQuarter p * u p
  let ux (p : ℝ × ℝ) : ℂ := mNegHalf p * momCanX2D ℏ uq p.1 p.2
  let uy (p : ℝ × ℝ) : ℂ := mNegHalf p * momCanY2D ℏ uq p.1 p.2
  (1 / 2 : ℂ) * mNegQuarter (x, y) * (momCanX2D ℏ ux x y + momCanY2D ℏ uy x y)

/-- Definitional expansion of `vonRoosCanKinetic2D`. -/
theorem vonRoosCanKinetic2D_def (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    vonRoosCanKinetic2D M ℏ u x y =
      let mNegQuarter (p : ℝ × ℝ) : ℂ :=
        (M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ)
      let mNegHalf (p : ℝ × ℝ) : ℂ := (M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ)
      (1 / 2 : ℂ) * mNegQuarter (x, y) *
        (momCanX2D ℏ (fun p ↦ mNegHalf p * momCanX2D ℏ (fun q ↦ mNegQuarter q * u q) p.1 p.2)
            x y +
         momCanY2D ℏ (fun p ↦ mNegHalf p * momCanY2D ℏ (fun q ↦ mNegQuarter q * u q) p.1 p.2)
            x y) := by rfl

/-- Full 3D canonical von Roos kinetic energy operator (transverse PDM + constant-mass axial). -/
noncomputable def vonRoosCanKinetic3D (M : ℝ → ℝ) (m₀ ℏ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (x y z : ℝ) : ℂ :=
  vonRoosCanKinetic2D M ℏ (fun p ↦ ψ (p.1, p.2, z)) x y +
    (1 / (2 * (m₀ : ℂ))) * momCanZ ℏ (fun p ↦ momCanZ ℏ ψ p.1 p.2.1 p.2.2) x y z

/-- Definitional expansion of `vonRoosCanKinetic3D`. -/
theorem vonRoosCanKinetic3D_def (M : ℝ → ℝ) (m₀ ℏ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    vonRoosCanKinetic3D M m₀ ℏ ψ x y z =
      vonRoosCanKinetic2D M ℏ (fun p ↦ ψ (p.1, p.2, z)) x y +
        (1 / (2 * (m₀ : ℂ))) * momCanZ ℏ (fun p ↦ momCanZ ℏ ψ p.1 p.2.1 p.2.2) x y z := by rfl

/-- Full 3D canonical von Roos PDM Hamiltonian `H_{can} \psi`. -/
noncomputable def vonRoosCanHamiltonian3D (m₀ ω ℏ a : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (x y z : ℝ) : ℂ :=
  vonRoosCanKinetic3D (pdmMass m₀ ω ℏ a) m₀ ℏ ψ x y z +
    (pdmPotential m₀ ω ℏ a x y : ℂ) * ψ (x, y, z)

/-- Definitional expansion of `vonRoosCanHamiltonian3D`. -/
theorem vonRoosCanHamiltonian3D_def (m₀ ω ℏ a : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (x y z : ℝ) :
    vonRoosCanHamiltonian3D m₀ ω ℏ a ψ x y z =
      vonRoosCanKinetic3D (pdmMass m₀ ω ℏ a) m₀ ℏ ψ x y z +
        (pdmPotential m₀ ω ℏ a x y : ℂ) * ψ (x, y, z) := by rfl

/-- Non-canonical 2D von Roos kinetic energy operator using `\hat{p}_x^p, \hat{p}_y^p`. -/
noncomputable def vonRoosNonCanKinetic2D (M : ℝ → ℝ) (ℏ γ : ℝ) (u : ℝ × ℝ → ℂ)
    (x y : ℝ) : ℂ :=
  let mNegQuarter (p : ℝ × ℝ) : ℂ := (M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ)
  let mNegHalf (p : ℝ × ℝ) : ℂ := (M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ)
  let uq (p : ℝ × ℝ) : ℂ := mNegQuarter p * u p
  let ux (p : ℝ × ℝ) : ℂ := mNegHalf p * momNonCanX2D ℏ γ uq p.1 p.2
  let uy (p : ℝ × ℝ) : ℂ := mNegHalf p * momNonCanY2D ℏ γ uq p.1 p.2
  (1 / 2 : ℂ) * mNegQuarter (x, y) * (momNonCanX2D ℏ γ ux x y + momNonCanY2D ℏ γ uy x y)

/-- Definitional expansion of `vonRoosNonCanKinetic2D`. -/
theorem vonRoosNonCanKinetic2D_def (M : ℝ → ℝ) (ℏ γ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    vonRoosNonCanKinetic2D M ℏ γ u x y =
      let mNegQuarter (p : ℝ × ℝ) : ℂ :=
        (M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ)
      let mNegHalf (p : ℝ × ℝ) : ℂ := (M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ)
      (1 / 2 : ℂ) * mNegQuarter (x, y) *
        (momNonCanX2D ℏ γ
            (fun p ↦ mNegHalf p * momNonCanX2D ℏ γ (fun q ↦ mNegQuarter q * u q) p.1 p.2) x y +
         momNonCanY2D ℏ γ
            (fun p ↦ mNegHalf p * momNonCanY2D ℏ γ (fun q ↦ mNegQuarter q * u q) p.1 p.2)
            x y) := by rfl

/-- Full 3D non-canonical von Roos kinetic energy operator. -/
noncomputable def vonRoosNonCanKinetic3D (M : ℝ → ℝ) (m₀ ℏ γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (x y z : ℝ) : ℂ :=
  vonRoosNonCanKinetic2D M ℏ γ (fun p ↦ ψ (p.1, p.2, z)) x y +
    (1 / (2 * (m₀ : ℂ))) * momCanZ ℏ (fun p ↦ momCanZ ℏ ψ p.1 p.2.1 p.2.2) x y z

/-- Definitional expansion of `vonRoosNonCanKinetic3D`. -/
theorem vonRoosNonCanKinetic3D_def (M : ℝ → ℝ) (m₀ ℏ γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (x y z : ℝ) :
    vonRoosNonCanKinetic3D M m₀ ℏ γ ψ x y z =
      vonRoosNonCanKinetic2D M ℏ γ (fun p ↦ ψ (p.1, p.2, z)) x y +
        (1 / (2 * (m₀ : ℂ))) * momCanZ ℏ (fun p ↦ momCanZ ℏ ψ p.1 p.2.1 p.2.2) x y z := by rfl

/-- Full 3D non-canonical von Roos PDM Hamiltonian. -/
noncomputable def vonRoosNonCanHamiltonian3D (m₀ ω ℏ a γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (x y z : ℝ) : ℂ :=
  vonRoosNonCanKinetic3D (pdmMass m₀ ω ℏ a) m₀ ℏ γ ψ x y z +
    (pdmPotential m₀ ω ℏ a x y : ℂ) * ψ (x, y, z)

/-- Definitional expansion of `vonRoosNonCanHamiltonian3D`. -/
theorem vonRoosNonCanHamiltonian3D_def (m₀ ω ℏ a γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ)
    (x y z : ℝ) :
    vonRoosNonCanHamiltonian3D m₀ ω ℏ a γ ψ x y z =
      vonRoosNonCanKinetic3D (pdmMass m₀ ω ℏ a) m₀ ℏ γ ψ x y z +
        (pdmPotential m₀ ω ℏ a x y : ℂ) * ψ (x, y, z) := by rfl

end DifferentialOperators

section CanonicalWavefunctions

/-- Free axial plane-wave eigenfunction `Z_{\kappa_z}(z) = \frac{1}{\sqrt{2\pi}} e^{i \kappa_z z}`.
-/
noncomputable def axialWavefn (κ_z z : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (Complex.I * ((κ_z * z : ℝ) : ℂ))

/-- Definitional expansion of `axialWavefn`. -/
theorem axialWavefn_def (κ_z z : ℝ) :
    axialWavefn κ_z z =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((κ_z * z : ℝ) : ℂ)) := by rfl

/-- Axial kinetic energy `E_z = \hbar^2 \kappa_z^2 / (2 m_0)`. -/
noncomputable def axialEnergy (m₀ ℏ κ_z : ℝ) : ℝ :=
  ℏ ^ 2 * κ_z ^ 2 / (2 * m₀)

/-- Definitional expansion of `axialEnergy`. -/
theorem axialEnergy_def (m₀ ℏ κ_z : ℝ) :
    axialEnergy m₀ ℏ κ_z = ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) := by rfl

/-- Canonical angular eigenfunction `\Phi_m(\varphi) = \frac{1}{\sqrt{2\pi}} e^{i m \varphi}`. -/
noncomputable def canonicalAngularWavefn (m : ℤ) (θ : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))

/-- Definitional expansion of `canonicalAngularWavefn`. -/
theorem canonicalAngularWavefn_def (m : ℤ) (θ : ℝ) :
    canonicalAngularWavefn m θ =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by rfl

/-- Generalized Laguerre index `d = \sqrt{m^2 + a^2/4} / (a + 1)` in the canonical radial states. -/
noncomputable def canonicalLaguerreIndex (a : ℝ) (m : ℤ) : ℝ :=
  Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) / (a + 1)

/-- Definitional expansion of `canonicalLaguerreIndex`. -/
theorem canonicalLaguerreIndex_def (a : ℝ) (m : ℤ) :
    canonicalLaguerreIndex a m = Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) / (a + 1) := by rfl

/-- Nonnegativity of `canonicalLaguerreIndex` for `-1 < a`. -/
theorem canonicalLaguerreIndex_nonneg {a : ℝ} (ha : -1 < a) (m : ℤ) :
    0 ≤ canonicalLaguerreIndex a m :=
  div_nonneg (Real.sqrt_nonneg _) (by linarith)

/-- Canonical Laguerre index simplifies to `|m|` at `a = 0`. -/
@[simp]
theorem canonicalLaguerreIndex_zero (m : ℤ) :
    canonicalLaguerreIndex 0 m = |(m : ℝ)| := by
  rw [canonicalLaguerreIndex_def]
  simp [Real.sqrt_sq_eq_abs]

/-- Normalization constant `C_{nm}` for the canonical radial wavefunction. -/
noncomputable def canonicalRadNorm (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt 2 * (lambda0 m₀ ω ℏ) ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) + 1) *
    (a + 1) ^ (-(Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) / (2 * (a + 1)))) *
    Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + canonicalLaguerreIndex a m + 1))

/-- Definitional expansion of `canonicalRadNorm`. -/
theorem canonicalRadNorm_def (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) :
    canonicalRadNorm m₀ ω ℏ a n m =
      Real.sqrt 2 * (lambda0 m₀ ω ℏ) ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) + 1) *
        (a + 1) ^ (-(Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) / (2 * (a + 1)))) *
        Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + canonicalLaguerreIndex a m + 1)) := by rfl

/-- Positivity of `canonicalRadNorm` when `m_0, \omega, \hbar > 0` and `-1 < a`. -/
theorem canonicalRadNorm_pos {m₀ ω ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    (ha : -1 < a) (n : ℕ) (m : ℤ) :
    0 < canonicalRadNorm m₀ ω ℏ a n m := by
  rw [canonicalRadNorm_def]
  have hd : 0 ≤ canonicalLaguerreIndex a m := canonicalLaguerreIndex_nonneg ha m
  have hgam : 0 < Real.Gamma ((n : ℝ) + canonicalLaguerreIndex a m + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos)
    (Real.rpow_pos_of_pos (lambda0_pos hm₀ hω hℏ) _))
    (Real.rpow_pos_of_pos (by linarith) _))
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) hgam))

/-- Exact canonical radial wavefunction `P_{nm}(\rho)` in terms of generalized Laguerre
polynomials `Polynomial.genLaguerre`. -/
noncomputable def canonicalRadialWavefn (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (ρ : ℝ) : ℝ :=
  canonicalRadNorm m₀ ω ℏ a n m * ρ ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) *
    Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
    (Polynomial.genLaguerre ℝ (canonicalLaguerreIndex a m) n).eval
      ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1)))

/-- Definitional expansion of `canonicalRadialWavefn`. -/
theorem canonicalRadialWavefn_def (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (ρ : ℝ) :
    canonicalRadialWavefn m₀ ω ℏ a n m ρ =
      canonicalRadNorm m₀ ω ℏ a n m * ρ ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) *
        Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
        (Polynomial.genLaguerre ℝ (canonicalLaguerreIndex a m) n).eval
          ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1))) := by rfl

/-- Canonical transverse energy eigenvalue `E_{\rho,\varphi}`. -/
noncomputable def canonicalEnergy (ω ℏ a : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + canonicalLaguerreIndex a m)

/-- Definitional expansion of `canonicalEnergy`. -/
theorem canonicalEnergy_def (ω ℏ a : ℝ) (n : ℕ) (m : ℤ) :
    canonicalEnergy ω ℏ a n m =
      ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + canonicalLaguerreIndex a m) := by rfl

/-- Total canonical energy `E = E_{\rho,\varphi} + E_z`. -/
noncomputable def canonicalTotalEnergy (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ) : ℝ :=
  canonicalEnergy ω ℏ a n m + axialEnergy m₀ ℏ κ_z

/-- Definitional expansion of `canonicalTotalEnergy`. -/
theorem canonicalTotalEnergy_def (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ) :
    canonicalTotalEnergy m₀ ω ℏ a n m κ_z =
      canonicalEnergy ω ℏ a n m + axialEnergy m₀ ℏ κ_z := by rfl

/-- 2D transverse canonical eigenfunction
`\Psi_{nm}(\rho, \varphi) = P_{nm}(\rho)\Phi_m(\varphi)`. -/
noncomputable def canonicalWavefn2D (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (ρ θ : ℝ) : ℂ :=
  (canonicalRadialWavefn m₀ ω ℏ a n m ρ : ℂ) * canonicalAngularWavefn m θ

/-- Definitional expansion of `canonicalWavefn2D`. -/
theorem canonicalWavefn2D_def (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (ρ θ : ℝ) :
    canonicalWavefn2D m₀ ω ℏ a n m ρ θ =
      (canonicalRadialWavefn m₀ ω ℏ a n m ρ : ℂ) * canonicalAngularWavefn m θ := by rfl

/-- Full 3D canonical stationary wavefunction
`\Psi_{n,m,\kappa_z}(\rho, \varphi, z) = P_{nm}(\rho)\Phi_m(\varphi) Z_{\kappa_z}(z)`. -/
noncomputable def canonicalWavefn3D (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (κ_z ρ θ z : ℝ) : ℂ :=
  canonicalWavefn2D m₀ ω ℏ a n m ρ θ * axialWavefn κ_z z

/-- Definitional expansion of `canonicalWavefn3D`. -/
theorem canonicalWavefn3D_def (m₀ ω ℏ a : ℝ) (n : ℕ) (m : ℤ) (κ_z ρ θ z : ℝ) :
    canonicalWavefn3D m₀ ω ℏ a n m κ_z ρ θ z =
      canonicalWavefn2D m₀ ω ℏ a n m ρ θ * axialWavefn κ_z z := by rfl

end CanonicalWavefunctions

section NonCanonicalWavefunctions

/-- Quadrant phase factor `\varepsilon(\varphi)` stated in the source paper: `1` on quadrants I
and III (`\cos\varphi \sin\varphi \ge 0`), and `(-1)^m` on quadrants II and IV
(`\cos\varphi \sin\varphi < 0`). -/
noncomputable def paperPhaseSign (m : ℕ) (θ : ℝ) : ℝ :=
  if 0 ≤ Real.cos θ * Real.sin θ then 1 else (-1 : ℝ) ^ m

/-- Definitional expansion of `paperPhaseSign`. -/
theorem paperPhaseSign_def (m : ℕ) (θ : ℝ) :
    paperPhaseSign m θ = if 0 ≤ Real.cos θ * Real.sin θ then 1 else (-1 : ℝ) ^ m := by rfl

/-- Repaired `\hat{R}`-odd quadrant phase factor: `(1, (-1)^m, -1, -(-1)^m)` on quadrants I--IV,
flipping sign under `\varphi \mapsto \varphi + \pi` while agreeing with `paperPhaseSign` in
magnitude. -/
noncomputable def oddParityPhaseSign (m : ℕ) (θ : ℝ) : ℝ :=
  (if 0 ≤ Real.sin θ then 1 else -1) * paperPhaseSign m θ

/-- Definitional expansion of `oddParityPhaseSign`. -/
theorem oddParityPhaseSign_def (m : ℕ) (θ : ℝ) :
    oddParityPhaseSign m θ = (if 0 ≤ Real.sin θ then 1 else -1) * paperPhaseSign m θ := by rfl

/-- Squared value `(paperPhaseSign m θ)^2 = 1`. -/
@[simp]
theorem paperPhaseSign_sq (m : ℕ) (θ : ℝ) :
    paperPhaseSign m θ ^ 2 = 1 := by
  rw [paperPhaseSign_def]
  split_ifs
  · norm_num
  · rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]

/-- Squared value `(oddParityPhaseSign m θ)^2 = 1`. -/
@[simp]
theorem oddParityPhaseSign_sq (m : ℕ) (θ : ℝ) :
    oddParityPhaseSign m θ ^ 2 = 1 := by
  rw [oddParityPhaseSign_def, mul_pow, paperPhaseSign_sq, mul_one]
  split_ifs <;> norm_num

/-- `2π`-periodicity of `paperPhaseSign`. -/
@[simp]
theorem paperPhaseSign_add_two_pi (m : ℕ) (θ : ℝ) :
    paperPhaseSign m (θ + 2 * Real.pi) = paperPhaseSign m θ := by
  simp [paperPhaseSign_def]

/-- `2π`-periodicity of `oddParityPhaseSign`. -/
@[simp]
theorem oddParityPhaseSign_add_two_pi (m : ℕ) (θ : ℝ) :
    oddParityPhaseSign m (θ + 2 * Real.pi) = oddParityPhaseSign m θ := by
  simp [oddParityPhaseSign_def]

/-- Non-canonical odd angular quantum number `|m^{(o)}| = 2(\gamma + m) + 1`. -/
noncomputable def nonCanonicalOddQuantumNum (γ : ℝ) (m : ℕ) : ℝ :=
  2 * (γ + (m : ℝ)) + 1

/-- Non-canonical even angular quantum number `|m^{(e)}| = 2(\gamma + m) - 1`. -/
noncomputable def nonCanonicalEvenQuantumNum (γ : ℝ) (m : ℕ) : ℝ :=
  2 * (γ + (m : ℝ)) - 1

/-- Definitional expansion of `nonCanonicalOddQuantumNum`. -/
theorem nonCanonicalOddQuantumNum_def (γ : ℝ) (m : ℕ) :
    nonCanonicalOddQuantumNum γ m = 2 * (γ + (m : ℝ)) + 1 := by rfl

/-- Definitional expansion of `nonCanonicalEvenQuantumNum`. -/
theorem nonCanonicalEvenQuantumNum_def (γ : ℝ) (m : ℕ) :
    nonCanonicalEvenQuantumNum γ m = 2 * (γ + (m : ℝ)) - 1 := by rfl

/-- Literal source paper odd angular normalization constant `C_m^o` with `2^{\gamma - 1}`. -/
noncomputable def nonCanonicalOddAngNormPaper (γ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  2 ^ (γ - 1) * paperPhaseSign m θ * Real.Gamma (γ + 1 / 2) *
    Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
      (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1)))

/-- Repaired `L^2([0, 2\pi])`-unit-norm odd angular normalization constant with `2^{\gamma - 1/2}`
and `\hat{R}`-odd phase `oddParityPhaseSign`. -/
noncomputable def nonCanonicalOddAngNorm (γ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  2 ^ (γ - 1 / 2) * oddParityPhaseSign m θ * Real.Gamma (γ + 1 / 2) *
    Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
      (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1)))

/-- Literal source paper even angular normalization constant `C_m^e` with `2^{\gamma - 2}`. -/
noncomputable def nonCanonicalEvenAngNormPaper (γ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  2 ^ (γ - 2) * paperPhaseSign m θ * Real.Gamma (γ - 1 / 2) *
    Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
      (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1)))

/-- Repaired `L^2([0, 2\pi])`-unit-norm even angular normalization constant with `2^{\gamma - 3/2}`.
-/
noncomputable def nonCanonicalEvenAngNorm (γ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  2 ^ (γ - 3 / 2) * paperPhaseSign m θ * Real.Gamma (γ - 1 / 2) *
    Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
      (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1)))

/-- Definitional expansion of `nonCanonicalOddAngNormPaper`. -/
theorem nonCanonicalOddAngNormPaper_def (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalOddAngNormPaper γ m θ =
      2 ^ (γ - 1) * paperPhaseSign m θ * Real.Gamma (γ + 1 / 2) *
        Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
          (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1))) := by rfl

/-- Definitional expansion of `nonCanonicalOddAngNorm`. -/
theorem nonCanonicalOddAngNorm_def (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalOddAngNorm γ m θ =
      2 ^ (γ - 1 / 2) * oddParityPhaseSign m θ * Real.Gamma (γ + 1 / 2) *
        Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
          (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1))) := by rfl

/-- Definitional expansion of `nonCanonicalEvenAngNormPaper`. -/
theorem nonCanonicalEvenAngNormPaper_def (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalEvenAngNormPaper γ m θ =
      2 ^ (γ - 2) * paperPhaseSign m θ * Real.Gamma (γ - 1 / 2) *
        Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
          (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1))) := by rfl

/-- Definitional expansion of `nonCanonicalEvenAngNorm`. -/
theorem nonCanonicalEvenAngNorm_def (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalEvenAngNorm γ m θ =
      2 ^ (γ - 3 / 2) * paperPhaseSign m θ * Real.Gamma (γ - 1 / 2) *
        Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
          (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1))) := by rfl

/-- Literal source paper odd angular wavefunction `\Phi_m^{(o)}(\varphi)`. -/
noncomputable def nonCanonicalOddAngularWavefnPaper (γ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  nonCanonicalOddAngNormPaper γ m θ *
    (1 - Real.cos (2 * θ) ^ 2) ^ ((γ + 1 / 2) / 2) *
    (Polynomial.gegenbauerPoly ℝ (γ + 1 / 2) m).eval (Real.cos (2 * θ))

/-- Repaired `\hat{R}`-odd, unit-`L^2([0,2\pi])` angular wavefunction `\Phi_m^{(o)}(\varphi)`. -/
noncomputable def nonCanonicalOddAngularWavefn (γ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  nonCanonicalOddAngNorm γ m θ *
    (1 - Real.cos (2 * θ) ^ 2) ^ ((γ + 1 / 2) / 2) *
    (Polynomial.gegenbauerPoly ℝ (γ + 1 / 2) m).eval (Real.cos (2 * θ))

/-- Literal source paper even angular wavefunction `\Phi_m^{(e)}(\varphi)`. -/
noncomputable def nonCanonicalEvenAngularWavefnPaper (γ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  nonCanonicalEvenAngNormPaper γ m θ *
    (1 - Real.cos (2 * θ) ^ 2) ^ ((γ - 1 / 2) / 2) *
    (Polynomial.gegenbauerPoly ℝ (γ - 1 / 2) m).eval (Real.cos (2 * θ))

/-- Repaired unit-`L^2([0,2\pi])` even angular wavefunction `\Phi_m^{(e)}(\varphi)`. -/
noncomputable def nonCanonicalEvenAngularWavefn (γ : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  nonCanonicalEvenAngNorm γ m θ *
    (1 - Real.cos (2 * θ) ^ 2) ^ ((γ - 1 / 2) / 2) *
    (Polynomial.gegenbauerPoly ℝ (γ - 1 / 2) m).eval (Real.cos (2 * θ))

/-- Definitional expansion of `nonCanonicalOddAngularWavefnPaper`. -/
theorem nonCanonicalOddAngularWavefnPaper_def (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalOddAngularWavefnPaper γ m θ =
      nonCanonicalOddAngNormPaper γ m θ *
        (1 - Real.cos (2 * θ) ^ 2) ^ ((γ + 1 / 2) / 2) *
        (Polynomial.gegenbauerPoly ℝ (γ + 1 / 2) m).eval (Real.cos (2 * θ)) := by rfl

/-- Definitional expansion of `nonCanonicalOddAngularWavefn`. -/
theorem nonCanonicalOddAngularWavefn_def (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalOddAngularWavefn γ m θ =
      nonCanonicalOddAngNorm γ m θ *
        (1 - Real.cos (2 * θ) ^ 2) ^ ((γ + 1 / 2) / 2) *
        (Polynomial.gegenbauerPoly ℝ (γ + 1 / 2) m).eval (Real.cos (2 * θ)) := by rfl

/-- Definitional expansion of `nonCanonicalEvenAngularWavefnPaper`. -/
theorem nonCanonicalEvenAngularWavefnPaper_def (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalEvenAngularWavefnPaper γ m θ =
      nonCanonicalEvenAngNormPaper γ m θ *
        (1 - Real.cos (2 * θ) ^ 2) ^ ((γ - 1 / 2) / 2) *
        (Polynomial.gegenbauerPoly ℝ (γ - 1 / 2) m).eval (Real.cos (2 * θ)) := by rfl

/-- Definitional expansion of `nonCanonicalEvenAngularWavefn`. -/
theorem nonCanonicalEvenAngularWavefn_def (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalEvenAngularWavefn γ m θ =
      nonCanonicalEvenAngNorm γ m θ *
        (1 - Real.cos (2 * θ) ^ 2) ^ ((γ - 1 / 2) / 2) *
        (Polynomial.gegenbauerPoly ℝ (γ - 1 / 2) m).eval (Real.cos (2 * θ)) := by rfl

/-- Non-canonical even radial square-root exponent
`\sqrt{m^{(e)2} + a^2/4 - (2\gamma - 1)a}`. -/
noncomputable def nonCanonicalEvenRadExponent (a γ : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (nonCanonicalEvenQuantumNum γ m ^ 2 + a ^ 2 / 4 - (2 * γ - 1) * a)

/-- Non-canonical odd radial square-root exponent
`\sqrt{m^{(o)2} + a^2/4 + (2\gamma - 1)a}`. -/
noncomputable def nonCanonicalOddRadExponent (a γ : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (nonCanonicalOddQuantumNum γ m ^ 2 + a ^ 2 / 4 + (2 * γ - 1) * a)

/-- Definitional expansion of `nonCanonicalEvenRadExponent`. -/
theorem nonCanonicalEvenRadExponent_def (a γ : ℝ) (m : ℕ) :
    nonCanonicalEvenRadExponent a γ m =
      Real.sqrt (nonCanonicalEvenQuantumNum γ m ^ 2 + a ^ 2 / 4 - (2 * γ - 1) * a) := by rfl

/-- Definitional expansion of `nonCanonicalOddRadExponent`. -/
theorem nonCanonicalOddRadExponent_def (a γ : ℝ) (m : ℕ) :
    nonCanonicalOddRadExponent a γ m =
      Real.sqrt (nonCanonicalOddQuantumNum γ m ^ 2 + a ^ 2 / 4 + (2 * γ - 1) * a) := by rfl

/-- Normalization constant `C_{nm}^{(e)}` for the non-canonical even radial wavefunction. -/
noncomputable def nonCanonicalEvenRadNorm (m₀ ω ℏ a γ : ℝ) (n m : ℕ) : ℝ :=
  (lambda0 m₀ ω ℏ) ^ (a + nonCanonicalEvenRadExponent a γ m + 1) *
    (a + 1) ^ (-(nonCanonicalEvenRadExponent a γ m / (2 * (a + 1)))) *
    Real.sqrt (2 * (n ! : ℝ) /
      Real.Gamma ((n : ℝ) + nonCanonicalEvenRadExponent a γ m / (a + 1) + 1))

/-- Normalization constant `C_{nm}^{(o)}` for the non-canonical odd radial wavefunction. -/
noncomputable def nonCanonicalOddRadNorm (m₀ ω ℏ a γ : ℝ) (n m : ℕ) : ℝ :=
  (lambda0 m₀ ω ℏ) ^ (a + nonCanonicalOddRadExponent a γ m + 1) *
    (a + 1) ^ (-(nonCanonicalOddRadExponent a γ m / (2 * (a + 1)))) *
    Real.sqrt (2 * (n ! : ℝ) /
      Real.Gamma ((n : ℝ) + nonCanonicalOddRadExponent a γ m / (a + 1) + 1))

/-- Definitional expansion of `nonCanonicalEvenRadNorm`. -/
theorem nonCanonicalEvenRadNorm_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) :
    nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m =
      (lambda0 m₀ ω ℏ) ^ (a + nonCanonicalEvenRadExponent a γ m + 1) *
        (a + 1) ^ (-(nonCanonicalEvenRadExponent a γ m / (2 * (a + 1)))) *
        Real.sqrt (2 * (n ! : ℝ) /
          Real.Gamma ((n : ℝ) + nonCanonicalEvenRadExponent a γ m / (a + 1) + 1)) := by rfl

/-- Definitional expansion of `nonCanonicalOddRadNorm`. -/
theorem nonCanonicalOddRadNorm_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) :
    nonCanonicalOddRadNorm m₀ ω ℏ a γ n m =
      (lambda0 m₀ ω ℏ) ^ (a + nonCanonicalOddRadExponent a γ m + 1) *
        (a + 1) ^ (-(nonCanonicalOddRadExponent a γ m / (2 * (a + 1)))) *
        Real.sqrt (2 * (n ! : ℝ) /
          Real.Gamma ((n : ℝ) + nonCanonicalOddRadExponent a γ m / (a + 1) + 1)) := by rfl

/-- Non-canonical even radial wavefunction `P_{nm}^{(e)}(\rho)`. -/
noncomputable def nonCanonicalEvenRadialWavefn (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (ρ : ℝ) : ℝ :=
  nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m * ρ ^ (a + nonCanonicalEvenRadExponent a γ m) *
    Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
    (Polynomial.genLaguerre ℝ (nonCanonicalEvenRadExponent a γ m / (a + 1)) n).eval
      ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1)))

/-- Non-canonical odd radial wavefunction `P_{nm}^{(o)}(\rho)`. -/
noncomputable def nonCanonicalOddRadialWavefn (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (ρ : ℝ) : ℝ :=
  nonCanonicalOddRadNorm m₀ ω ℏ a γ n m * ρ ^ (a + nonCanonicalOddRadExponent a γ m) *
    Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
    (Polynomial.genLaguerre ℝ (nonCanonicalOddRadExponent a γ m / (a + 1)) n).eval
      ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1)))

/-- Definitional expansion of `nonCanonicalEvenRadialWavefn`. -/
theorem nonCanonicalEvenRadialWavefn_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (ρ : ℝ) :
    nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m ρ =
      nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m * ρ ^ (a + nonCanonicalEvenRadExponent a γ m) *
        Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
        (Polynomial.genLaguerre ℝ (nonCanonicalEvenRadExponent a γ m / (a + 1)) n).eval
          ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1))) := by rfl

/-- Definitional expansion of `nonCanonicalOddRadialWavefn`. -/
theorem nonCanonicalOddRadialWavefn_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (ρ : ℝ) :
    nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m ρ =
      nonCanonicalOddRadNorm m₀ ω ℏ a γ n m * ρ ^ (a + nonCanonicalOddRadExponent a γ m) *
        Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
        (Polynomial.genLaguerre ℝ (nonCanonicalOddRadExponent a γ m / (a + 1)) n).eval
          ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1))) := by rfl

/-- Non-canonical even transverse energy `E_{\rho,\varphi}^{(e)}`. -/
noncomputable def nonCanonicalEvenEnergy (ω ℏ a γ : ℝ) (n m : ℕ) : ℝ :=
  ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + nonCanonicalEvenRadExponent a γ m / (a + 1))

/-- Non-canonical odd transverse energy `E_{\rho,\varphi}^{(o)}`. -/
noncomputable def nonCanonicalOddEnergy (ω ℏ a γ : ℝ) (n m : ℕ) : ℝ :=
  ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + nonCanonicalOddRadExponent a γ m / (a + 1))

/-- Non-canonical even total energy `E^{(e)} = E_{\rho,\varphi}^{(e)} + E_z`. -/
noncomputable def nonCanonicalEvenTotalEnergy (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ) : ℝ :=
  nonCanonicalEvenEnergy ω ℏ a γ n m + axialEnergy m₀ ℏ κ_z

/-- Non-canonical odd total energy `E^{(o)} = E_{\rho,\varphi}^{(o)} + E_z`. -/
noncomputable def nonCanonicalOddTotalEnergy (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ) : ℝ :=
  nonCanonicalOddEnergy ω ℏ a γ n m + axialEnergy m₀ ℏ κ_z

/-- Definitional expansion of `nonCanonicalEvenEnergy`. -/
theorem nonCanonicalEvenEnergy_def (ω ℏ a γ : ℝ) (n m : ℕ) :
    nonCanonicalEvenEnergy ω ℏ a γ n m =
      ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + nonCanonicalEvenRadExponent a γ m / (a + 1)) := by rfl

/-- Definitional expansion of `nonCanonicalOddEnergy`. -/
theorem nonCanonicalOddEnergy_def (ω ℏ a γ : ℝ) (n m : ℕ) :
    nonCanonicalOddEnergy ω ℏ a γ n m =
      ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + nonCanonicalOddRadExponent a γ m / (a + 1)) := by rfl

/-- Definitional expansion of `nonCanonicalEvenTotalEnergy`. -/
theorem nonCanonicalEvenTotalEnergy_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ) :
    nonCanonicalEvenTotalEnergy m₀ ω ℏ a γ n m κ_z =
      nonCanonicalEvenEnergy ω ℏ a γ n m + axialEnergy m₀ ℏ κ_z := by rfl

/-- Definitional expansion of `nonCanonicalOddTotalEnergy`. -/
theorem nonCanonicalOddTotalEnergy_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ) :
    nonCanonicalOddTotalEnergy m₀ ω ℏ a γ n m κ_z =
      nonCanonicalOddEnergy ω ℏ a γ n m + axialEnergy m₀ ℏ κ_z := by rfl

/-- Repaired unit-norm 2D non-canonical even wavefunction
`\Psi_{nm}^{(e)}(\rho, \varphi) = P_{nm}^{(e)}(\rho) \Phi_m^{(e)}(\varphi)`. -/
noncomputable def nonCanonicalEvenWavefn2D (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (ρ θ : ℝ) : ℂ :=
  ((nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m ρ *
    nonCanonicalEvenAngularWavefn γ m θ : ℝ) : ℂ)

/-- Repaired unit-norm 2D non-canonical odd wavefunction
`\Psi_{nm}^{(o)}(\rho, \varphi) = P_{nm}^{(o)}(\rho) \Phi_m^{(o)}(\varphi)`. -/
noncomputable def nonCanonicalOddWavefn2D (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (ρ θ : ℝ) : ℂ :=
  ((nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m ρ *
    nonCanonicalOddAngularWavefn γ m θ : ℝ) : ℂ)

/-- Repaired 3D non-canonical even wavefunction
`\Psi_{n,m,\kappa_z}^{(e)}(\rho, \varphi, z) =
P_{nm}^{(e)}(\rho)\Phi_m^{(e)}(\varphi) Z_{\kappa_z}(z)`. -/
noncomputable def nonCanonicalEvenWavefn3D (m₀ ω ℏ a γ : ℝ) (n m : ℕ)
    (κ_z ρ θ z : ℝ) : ℂ :=
  nonCanonicalEvenWavefn2D m₀ ω ℏ a γ n m ρ θ * axialWavefn κ_z z

/-- Repaired 3D non-canonical odd wavefunction
`\Psi_{n,m,\kappa_z}^{(o)}(\rho, \varphi, z) =
P_{nm}^{(o)}(\rho)\Phi_m^{(o)}(\varphi) Z_{\kappa_z}(z)`. -/
noncomputable def nonCanonicalOddWavefn3D (m₀ ω ℏ a γ : ℝ) (n m : ℕ)
    (κ_z ρ θ z : ℝ) : ℂ :=
  nonCanonicalOddWavefn2D m₀ ω ℏ a γ n m ρ θ * axialWavefn κ_z z

/-- Definitional expansion of `nonCanonicalEvenWavefn2D`. -/
theorem nonCanonicalEvenWavefn2D_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (ρ θ : ℝ) :
    nonCanonicalEvenWavefn2D m₀ ω ℏ a γ n m ρ θ =
      ((nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m ρ *
        nonCanonicalEvenAngularWavefn γ m θ : ℝ) : ℂ) := by rfl

/-- Definitional expansion of `nonCanonicalOddWavefn2D`. -/
theorem nonCanonicalOddWavefn2D_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (ρ θ : ℝ) :
    nonCanonicalOddWavefn2D m₀ ω ℏ a γ n m ρ θ =
      ((nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m ρ *
        nonCanonicalOddAngularWavefn γ m θ : ℝ) : ℂ) := by rfl

/-- Definitional expansion of `nonCanonicalEvenWavefn3D`. -/
theorem nonCanonicalEvenWavefn3D_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z ρ θ z : ℝ) :
    nonCanonicalEvenWavefn3D m₀ ω ℏ a γ n m κ_z ρ θ z =
      nonCanonicalEvenWavefn2D m₀ ω ℏ a γ n m ρ θ * axialWavefn κ_z z := by rfl

/-- Definitional expansion of `nonCanonicalOddWavefn3D`. -/
theorem nonCanonicalOddWavefn3D_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z ρ θ z : ℝ) :
    nonCanonicalOddWavefn3D m₀ ω ℏ a γ n m κ_z ρ θ z =
      nonCanonicalOddWavefn2D m₀ ω ℏ a γ n m ρ θ * axialWavefn κ_z z := by rfl

end NonCanonicalWavefunctions

end Papers.arxiv_2605_08986
