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

public import Papers.arxiv_2605_08986.CanonicalRadialODE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-!
# Canonical Laguerre Solutions and 3D Stationary Eigenstates

Formalization of the generalized Laguerre differential equation reduction and full 2D/3D
stationary eigenstates of the canonical von Roos Hamiltonian in Section 3 of
`arXiv:2605.08986v1`, under standard Lean axioms.

## Main declarations

* `genLaguerre_sq_ode`, `canonicalEnergy_wavevector_eq`, `contDiffAt_canonicalRadialWavefn`,
  `canonicalRadialWavefn_ode_div`, `canonicalRadialWavefn_ode`.
* `canonicalAngularCart`, `canonicalWavefn2DCart`, `canonicalWavefn3DCart`,
  `canonicalAngularCart_polar`, `canonicalWavefn2DCart_polar`, `canonicalWavefn3DCart_polar`,
  `contDiffAt_canonicalAngularCart`, `vonRoosCanHamiltonian2D_canonicalWavefn2DCart`,
  `vonRoosCanHamiltonian3D_canonicalWavefn3DCart`.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter
open scoped Nat Topology ContDiff

section LaguerreODEAndEigenfunctions

private lemma contDiffAt_canonicalBoundaryEnvelope_local (a : ℝ) (m : ℤ) {ξ : ℝ} (hξ : 0 < ξ) :
    ContDiffAt ℝ 2 (canonicalBoundaryEnvelope a m) ξ := by
  have hfun : canonicalBoundaryEnvelope a m =
      fun t : ℝ ↦ t ^ canonicalBoundaryExponent a m * Real.exp (-t ^ 2 / 2) := by
    ext t; exact canonicalBoundaryEnvelope_def a m t
  rw [hfun]
  exact (ContDiffAt.rpow_const_of_ne (p := canonicalBoundaryExponent a m) contDiffAt_id hξ.ne').mul
    ((contDiffAt_id.pow 2).neg.div_const 2).exp

private lemma contDiffAt_polynomial_eval_real (p : Polynomial ℝ) (x : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ p.eval t) x := by
  have heq : (fun t : ℝ ↦ p.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i := by
    ext t; exact p.eval_eq_sum_range t
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)

/-- Second-order differential equation (`L318`) satisfied by `\Pi(\xi) = L_n^{(d)}(\xi^2)`. -/
theorem genLaguerre_sq_ode (d : ℝ) (n : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    let Q := fun t : ℝ ↦ (Polynomial.genLaguerre ℝ d n).eval (t ^ 2)
    deriv (deriv Q) ξ + ((2 * d + 1) * ξ⁻¹ - 2 * ξ) * deriv Q ξ + 4 * (n : ℝ) * Q ξ = 0 := by
  intro Q
  set L := Polynomial.genLaguerre ℝ d n
  have hderiv1 : ∀ t : ℝ, deriv Q t = 2 * t * L.derivative.eval (t ^ 2) := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    change deriv ((fun u : ℝ ↦ L.eval u) ∘ (fun s : ℝ ↦ s ^ 2)) t = _
    rw [((L.hasDerivAt (t ^ 2)).comp t hsq).deriv]; ring
  have hderiv2 : deriv (deriv Q) ξ =
      2 * L.derivative.eval (ξ ^ 2) + 4 * ξ ^ 2 * L.derivative.derivative.eval (ξ ^ 2) := by
    rw [show deriv Q = fun t : ℝ ↦ 2 * t * L.derivative.eval (t ^ 2) from funext hderiv1]
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 ξ := by
      simpa using (hasDerivAt_id' ξ).const_mul (2 : ℝ)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ) ξ := by simpa using hasDerivAt_pow 2 ξ
    have hL2 : HasDerivAt (fun t : ℝ ↦ L.derivative.eval (t ^ 2))
        (L.derivative.derivative.eval (ξ ^ 2) * (2 * ξ)) ξ :=
      (L.derivative.hasDerivAt (ξ ^ 2)).comp_of_eq ξ hsq rfl
    rw [(h1.fun_mul hL2).deriv]; ring
  have h_poly_ode := congrArg (Polynomial.eval (ξ ^ 2)) (Polynomial.genLaguerre_ode ℝ d n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero] at h_poly_ode
  rw [hderiv1 ξ, hderiv2]
  dsimp only [Q]
  have h_alg :
      (2 * L.derivative.eval (ξ ^ 2) + 4 * ξ ^ 2 * L.derivative.derivative.eval (ξ ^ 2)) +
        ((2 * d + 1) * ξ⁻¹ - 2 * ξ) * (2 * ξ * L.derivative.eval (ξ ^ 2)) +
        4 * (n : ℝ) * L.eval (ξ ^ 2) =
      4 * (ξ ^ 2 * L.derivative.derivative.eval (ξ ^ 2) +
        (d + 1 - ξ ^ 2) * L.derivative.eval (ξ ^ 2) + (n : ℝ) * L.eval (ξ ^ 2)) := by
    field_simp [hξ]; ring
  rw [h_alg, h_poly_ode, mul_zero]

/-- Energy quantization identity (`\ref{kappa-01}`). -/
theorem canonicalEnergy_wavevector_eq {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : a + 1 ≠ 0) (n : ℕ) (m : ℤ) :
    (2 * m₀ * canonicalEnergy ω₀ ℏ a n m / ℏ ^ 2) * (lambda0 m₀ ω₀ ℏ)⁻¹ ^ 2 -
        2 * (a + 1) - Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2) =
      4 * (n : ℝ) * (a + 1) := by
  have hlam_sq : lambda0 m₀ ω₀ ℏ ^ 2 = m₀ * ω₀ / ℏ := lambda0_sq hm₀.le hω.le hℏ.le
  have hsqrt : Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2) =
      2 * Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) := by
    rw [show a ^ 2 + 4 * (m : ℝ) ^ 2 = 2 ^ 2 * ((m : ℝ) ^ 2 + a ^ 2 / 4) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [canonicalEnergy_def, canonicalLaguerreIndex_def, inv_pow, hlam_sq, hsqrt]
  field_simp [hm₀.ne', hω.ne', hℏ.ne', ha]; ring

private lemma canonicalRadialWavefn_eq_contact {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (n : ℕ) (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ =
      (Real.sqrt 2 * lambda0 m₀ ω₀ ℏ * (a + 1) ^ (a / (2 * (a + 1))) *
        Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + canonicalLaguerreIndex a m + 1))) *
        (canonicalBoundaryEnvelope a m (contactCoord m₀ ω₀ ℏ a ρ) *
          (Polynomial.genLaguerre ℝ (canonicalLaguerreIndex a m) n).eval
            (contactCoord m₀ ω₀ ℏ a ρ ^ 2)) := by
  have hlam_pos : 0 < lambda0 m₀ ω₀ ℏ := lambda0_pos hm₀ hω hℏ
  have ha1_pos : 0 < a + 1 := by linarith
  have hξ_sq : contactCoord m₀ ω₀ ℏ a ρ ^ 2 =
      (lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1)) :=
    contactCoord_sq ha hρ.le m₀ ω₀ ℏ
  have hξ_pow : contactCoord m₀ ω₀ ℏ a ρ ^ canonicalBoundaryExponent a m =
      (lambda0 m₀ ω₀ ℏ) ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) *
        (a + 1) ^ (-(canonicalBoundaryExponent a m / 2)) *
        ρ ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) := by
    have h1 : (lambda0 m₀ ω₀ ℏ) ^ (a + 1) / Real.sqrt (a + 1) =
        (lambda0 m₀ ω₀ ℏ) ^ (a + 1) * (a + 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg ha1_pos.le, div_eq_mul_inv]
    have hbase_nn : 0 ≤ (lambda0 m₀ ω₀ ℏ) ^ (a + 1) * (a + 1) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (Real.rpow_nonneg ha1_pos.le _)
    have hα_mul : (a + 1) * canonicalBoundaryExponent a m =
        a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) := by
      rw [canonicalBoundaryExponent_def]; exact mul_div_cancel₀ _ ha1_pos.ne'
    rw [contactCoord_def, h1, Real.mul_rpow hbase_nn (Real.rpow_nonneg hρ.le _),
      Real.mul_rpow (Real.rpow_nonneg hlam_pos.le _) (Real.rpow_nonneg ha1_pos.le _),
      ← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul ha1_pos.le, ← Real.rpow_mul hρ.le,
      hα_mul, show -(1 / 2 : ℝ) * canonicalBoundaryExponent a m =
        -(canonicalBoundaryExponent a m / 2) by ring]
  have ha_split : (a + 1) ^ (a / (2 * (a + 1))) *
      (a + 1) ^ (-(canonicalBoundaryExponent a m / 2)) =
      (a + 1) ^ (-(Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) / (2 * (a + 1)))) := by
    rw [← Real.rpow_add ha1_pos]; congr 1
    rw [canonicalBoundaryExponent_def]; field_simp [ha1_pos.ne']; ring
  have hlam_split : lambda0 m₀ ω₀ ℏ *
      (lambda0 m₀ ω₀ ℏ) ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) =
      (lambda0 m₀ ω₀ ℏ) ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) + 1) := by
    rw [← Real.rpow_one_add' hlam_pos.le (by
      have hnn := Real.sqrt_nonneg ((m : ℝ) ^ 2 + a ^ 2 / 4); linarith)]
    ring_nf
  have hexp_eq : -((lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1))) =
      -(contactCoord m₀ ω₀ ℏ a ρ ^ 2 / 2) := by
    rw [hξ_sq]; field_simp [ha1_pos.ne']
  rw [canonicalRadialWavefn_def, canonicalRadNorm_def, canonicalBoundaryEnvelope_def,
    hexp_eq, ← hξ_sq, hξ_pow]
  calc Real.sqrt 2 * (lambda0 m₀ ω₀ ℏ) ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) + 1) *
        (a + 1) ^ (-(Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) / (2 * (a + 1)))) *
        Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + canonicalLaguerreIndex a m + 1)) *
        ρ ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) *
        Real.exp (-(contactCoord m₀ ω₀ ℏ a ρ ^ 2 / 2)) *
        (Polynomial.genLaguerre ℝ (canonicalLaguerreIndex a m) n).eval
          (contactCoord m₀ ω₀ ℏ a ρ ^ 2)
      = Real.sqrt 2 * (lambda0 m₀ ω₀ ℏ *
          (lambda0 m₀ ω₀ ℏ) ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4))) *
          ((a + 1) ^ (a / (2 * (a + 1))) *
            (a + 1) ^ (-(canonicalBoundaryExponent a m / 2))) *
          Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + canonicalLaguerreIndex a m + 1)) *
          ρ ^ (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) *
          Real.exp (-(contactCoord m₀ ω₀ ℏ a ρ ^ 2 / 2)) *
          (Polynomial.genLaguerre ℝ (canonicalLaguerreIndex a m) n).eval
            (contactCoord m₀ ω₀ ℏ a ρ ^ 2) := by
          rw [hlam_split, ha_split]
    _ = _ := by ring

/-- Smoothness (`C^2`) of `canonicalRadialWavefn` on `(0, \infty)`. -/
theorem contDiffAt_canonicalRadialWavefn {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (n : ℕ) (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 (canonicalRadialWavefn m₀ ω₀ ℏ a n m) ρ := by
  have hev : canonicalRadialWavefn m₀ ω₀ ℏ a n m =ᶠ[𝓝 ρ]
      fun r : ℝ ↦ (Real.sqrt 2 * lambda0 m₀ ω₀ ℏ * (a + 1) ^ (a / (2 * (a + 1))) *
        Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + canonicalLaguerreIndex a m + 1))) *
        (canonicalBoundaryEnvelope a m (contactCoord m₀ ω₀ ℏ a r) *
          (Polynomial.genLaguerre ℝ (canonicalLaguerreIndex a m) n).eval
            (contactCoord m₀ ω₀ ℏ a r ^ 2)) := by
    filter_upwards [eventually_gt_nhds hρ] with r hr
    exact canonicalRadialWavefn_eq_contact hm₀ hω hℏ ha n m hr
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hξ_cd : ContDiffAt ℝ 2 (contactCoord m₀ ω₀ ℏ a) ρ := by
    have hfun : contactCoord m₀ ω₀ ℏ a =
        fun r : ℝ ↦ (lambda0 m₀ ω₀ ℏ) ^ (a + 1) / Real.sqrt (a + 1) * r ^ (a + 1) := by
      ext r; exact contactCoord_def m₀ ω₀ ℏ a r
    rw [hfun]
    exact contDiffAt_const.mul (ContDiffAt.rpow_const_of_ne (p := a + 1) contDiffAt_id hρ.ne')
  have hξ_pos : 0 < contactCoord m₀ ω₀ ℏ a ρ := contactCoord_pos hm₀ hω hℏ ha hρ
  exact contDiffAt_const.mul
    (((contDiffAt_canonicalBoundaryEnvelope_local a m hξ_pos).comp ρ hξ_cd).mul
      ((contDiffAt_polynomial_eval_real
        (Polynomial.genLaguerre ℝ (canonicalLaguerreIndex a m) n) _).comp ρ (hξ_cd.pow 2)))

/-- Exact canonical radial wavefunction `P_{nm}(\rho)` solves `scheq-rho-03` (`\rho > 0`). -/
theorem canonicalRadialWavefn_ode_div {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (n : ℕ) (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    let P := canonicalRadialWavefn m₀ ω₀ ℏ a n m
    let lam := lambda0 m₀ ω₀ ℏ
    let κ_sq := 2 * m₀ * canonicalEnergy ω₀ ℏ a n m / ℏ ^ 2
    deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) -
          lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * P ρ = 0 := by
  intro P lam κ_sq
  let d := canonicalLaguerreIndex a m
  let c := Real.sqrt 2 * lam * (a + 1) ^ (a / (2 * (a + 1))) *
    Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + d + 1))
  let Q : ℝ → ℝ := fun t ↦ (Polynomial.genLaguerre ℝ d n).eval (t ^ 2)
  let Ptilde : ℝ → ℝ := fun t ↦ canonicalBoundaryEnvelope a m t * Q t
  have hev : P =ᶠ[𝓝 ρ] fun r ↦ c * Ptilde (contactCoord m₀ ω₀ ℏ a r) := by
    filter_upwards [eventually_gt_nhds hρ] with r hr
    exact canonicalRadialWavefn_eq_contact hm₀ hω hℏ ha n m hr
  have hP_at : P ρ = c * Ptilde (contactCoord m₀ ω₀ ℏ a ρ) :=
    canonicalRadialWavefn_eq_contact hm₀ hω hℏ ha n m hρ
  have hP1 : deriv P ρ = c * deriv (fun r ↦ Ptilde (contactCoord m₀ ω₀ ℏ a r)) ρ := by
    rw [hev.deriv_eq, deriv_const_mul_field]
  have hP2 : deriv (deriv P) ρ =
      c * deriv (fun r ↦ deriv (fun s ↦ Ptilde (contactCoord m₀ ω₀ ℏ a s)) r) ρ := by
    have hev1 : deriv P =ᶠ[𝓝 ρ]
        fun r ↦ c * deriv (fun s ↦ Ptilde (contactCoord m₀ ω₀ ℏ a s)) r := by
      filter_upwards [eventually_gt_nhds hρ] with r hr
      have hevr : P =ᶠ[𝓝 r] fun s ↦ c * Ptilde (contactCoord m₀ ω₀ ℏ a s) := by
        filter_upwards [eventually_gt_nhds hr] with s hs
        exact canonicalRadialWavefn_eq_contact hm₀ hω hℏ ha n m hs
      rw [hevr.deriv_eq, deriv_const_mul_field]
    rw [hev1.deriv_eq, deriv_const_mul_field]
  have hξ_pos : 0 < contactCoord m₀ ω₀ ℏ a ρ := contactCoord_pos hm₀ hω hℏ ha hρ
  have hQ_cd : ContDiffAt ℝ 2 Q (contactCoord m₀ ω₀ ℏ a ρ) :=
    (contDiffAt_polynomial_eval_real (Polynomial.genLaguerre ℝ d n) _).comp _
      (contDiffAt_id.pow 2)
  have hPtilde_cd : ContDiffAt ℝ 2 Ptilde (contactCoord m₀ ω₀ ℏ a ρ) :=
    (contDiffAt_canonicalBoundaryEnvelope_local a m hξ_pos).mul hQ_cd
  have h_cpt := contactCoord_radialODE_eq hm₀ hω hℏ ha m hρ hPtilde_cd (κ_sq := κ_sq)
  have h_cmp := contactCoord_radialODE_compact_eq (by linarith : a + 1 ≠ 0) hξ_pos.ne' m Ptilde
    (κ_sq := κ_sq * lam ^ (-2 : ℝ))
  have h_env := envelope_contactODE_eq (by linarith : a + 1 ≠ 0) m hξ_pos hQ_cd
    (κ_sq := κ_sq * lam ^ (-2 : ℝ))
  have h_lag := genLaguerre_sq_ode d n hξ_pos.ne'
  have h_en := canonicalEnergy_wavevector_eq hm₀ hω hℏ (by linarith : a + 1 ≠ 0) n m
  have h_lag_coeff :
      (κ_sq * lam ^ (-2 : ℝ) - 2 * (a + 1) - Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2)) / (a + 1) =
        4 * (n : ℝ) := by
    have hinv : lam ^ (-2 : ℝ) = lam⁻¹ ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (lambda0_pos hm₀ hω hℏ).le,
        Real.rpow_natCast, inv_pow]
    dsimp only [κ_sq]; rw [hinv, h_en]; field_simp [(by linarith : a + 1 ≠ 0)]
  have h_ang_coeff :
      (a + 1 + Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2)) / (a + 1) = 2 * d + 1 := by
    have hsqrt : Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2) =
        2 * Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) := by
      rw [show a ^ 2 + 4 * (m : ℝ) ^ 2 = 2 ^ 2 * ((m : ℝ) ^ 2 + a ^ 2 / 4) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    dsimp only [d]; rw [canonicalLaguerreIndex_def, hsqrt]
    field_simp [(by linarith : a + 1 ≠ 0)]; ring
  rw [hP_at, hP1, hP2]
  have h_pull :
      c * deriv (fun r ↦ deriv (fun s ↦ Ptilde (contactCoord m₀ ω₀ ℏ a s)) r) ρ +
        (1 - 2 * a) * (1 / ρ) * (c * deriv (fun r ↦ Ptilde (contactCoord m₀ ω₀ ℏ a r)) ρ) +
        (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) -
          lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * (c * Ptilde (contactCoord m₀ ω₀ ℏ a ρ)) =
      c * (deriv (deriv (fun r ↦ Ptilde (contactCoord m₀ ω₀ ℏ a r))) ρ +
        (1 - 2 * a) * (1 / ρ) * deriv (fun r ↦ Ptilde (contactCoord m₀ ω₀ ℏ a r)) ρ +
        (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) -
          lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * Ptilde (contactCoord m₀ ω₀ ℏ a ρ)) := by ring
  rw [h_pull]
  dsimp only at h_cpt h_cmp h_env
  rw [h_cpt, h_cmp, h_env, h_ang_coeff, h_lag_coeff]
  dsimp only [Q] at h_lag
  rw [h_lag, mul_zero, mul_zero, mul_zero]

/-- Exact canonical radial wavefunction `P_{nm}(\rho)` solves `scheq-rho-02` for all `\rho > 0`. -/
theorem canonicalRadialWavefn_ode {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (n : ℕ) (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    let P := canonicalRadialWavefn m₀ ω₀ ℏ a n m
    let lam := lambda0 m₀ ω₀ ℏ
    let κ_sq := 2 * m₀ * canonicalEnergy ω₀ ℏ a n m / ℏ ^ 2
    ρ ^ 2 * deriv (deriv P) ρ + (1 - 2 * a) * ρ * deriv P ρ +
        (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a + 2) -
          lam ^ (4 * a + 4) * ρ ^ (4 * a + 4) - (m : ℝ) ^ 2 + 3 / 4 * a ^ 2) * P ρ = 0 := by
  intro P lam κ_sq
  rw [radialODE_eq_mul_sq lam a κ_sq m P hρ,
    canonicalRadialWavefn_ode_div hm₀ hω hℏ ha n m hρ, mul_zero]

/-- Smooth Cartesian angular factor `\Phi_m^{\mathrm{cart}}(x, y) = \frac{1}{\sqrt{2\pi}}
(x + i y)^m (x^2 + y^2)^{-m/2}` on `\mathbb{R}^2 \setminus \{(0, 0)\}` (branch-cut free). -/
noncomputable def canonicalAngularCart (m : ℤ) (q : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ^ m *
    ((Real.sqrt (q.1 ^ 2 + q.2 ^ 2) : ℝ) : ℂ) ^ (-m)

/-- Definitional expansion of `canonicalAngularCart`. -/
theorem canonicalAngularCart_def (m : ℤ) (q : ℝ × ℝ) :
    canonicalAngularCart m q =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ^ m *
        ((Real.sqrt (q.1 ^ 2 + q.2 ^ 2) : ℝ) : ℂ) ^ (-m) := by rfl

/-- 2D Cartesian extension of the canonical transverse eigenfunction `\Psi_{nm}(x, y)`. -/
noncomputable def canonicalWavefn2DCart (m₀ ω₀ ℏ a : ℝ) (n : ℕ) (m : ℤ) (q : ℝ × ℝ) : ℂ :=
  (canonicalRadialWavefn m₀ ω₀ ℏ a n m (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) : ℂ) *
    canonicalAngularCart m q

/-- Definitional expansion of `canonicalWavefn2DCart`. -/
theorem canonicalWavefn2DCart_def (m₀ ω₀ ℏ a : ℝ) (n : ℕ) (m : ℤ) (q : ℝ × ℝ) :
    canonicalWavefn2DCart m₀ ω₀ ℏ a n m q =
      (canonicalRadialWavefn m₀ ω₀ ℏ a n m (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) : ℂ) *
        canonicalAngularCart m q := by rfl

/-- 3D Cartesian extension of the canonical stationary eigenfunction
`\Psi_{n,m,\kappa_z}(x, y, z)`. -/
noncomputable def canonicalWavefn3DCart (m₀ ω₀ ℏ a : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ)
    (p : ℝ × ℝ × ℝ) : ℂ :=
  canonicalWavefn2DCart m₀ ω₀ ℏ a n m (p.1, p.2.1) * axialWavefn κ_z p.2.2

/-- Definitional expansion of `canonicalWavefn3DCart`. -/
theorem canonicalWavefn3DCart_def (m₀ ω₀ ℏ a : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ)
    (p : ℝ × ℝ × ℝ) :
    canonicalWavefn3DCart m₀ ω₀ ℏ a n m κ_z p =
      canonicalWavefn2DCart m₀ ω₀ ℏ a n m (p.1, p.2.1) * axialWavefn κ_z p.2.2 := by rfl

/-- Polar evaluation of `canonicalAngularCart` for `r > 0` and all `\eta \in \mathbb{R}`. -/
theorem canonicalAngularCart_polar (m : ℤ) {r : ℝ} (hr : 0 < r) (η : ℝ) :
    canonicalAngularCart m (r * Real.cos η, r * Real.sin η) = canonicalAngularWavefn m η := by
  rw [canonicalAngularCart_def, canonicalAngularWavefn_def]
  have hsq : (r * Real.cos η) ^ 2 + (r * Real.sin η) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq η
  have hr_sqrt : Real.sqrt ((r * Real.cos η) ^ 2 + (r * Real.sin η) ^ 2) = r := by
    rw [hsq, Real.sqrt_sq hr.le]
  have hz : ((r * Real.cos η : ℝ) : ℂ) + ((r * Real.sin η : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * Complex.exp (Complex.I * (η : ℂ)) := by
    rw [mul_comm Complex.I (η : ℂ), Complex.exp_mul_I]; push_cast; ring
  have hpow : ((r : ℂ) * Complex.exp (Complex.I * (η : ℂ))) ^ m * (r : ℂ) ^ (-m) =
      Complex.exp (Complex.I * (((m : ℝ) * η : ℝ) : ℂ)) := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hmz : ((r : ℂ) * Complex.exp (Complex.I * (η : ℂ))) ^ m =
        (r : ℂ) ^ m * Complex.exp (Complex.I * (η : ℂ)) ^ m := mul_zpow _ _ m
    rw [hmz, ← Complex.exp_int_mul]
    calc (r : ℂ) ^ m * Complex.exp ((m : ℂ) * (Complex.I * (η : ℂ))) * (r : ℂ) ^ (-m)
        = ((r : ℂ) ^ m * (r : ℂ) ^ (-m)) *
            Complex.exp ((m : ℂ) * (Complex.I * (η : ℂ))) := by ring
      _ = Complex.exp (Complex.I * (((m : ℝ) * η : ℝ) : ℂ)) := by
          rw [← zpow_add₀ hr_ne, add_neg_cancel, zpow_zero, one_mul]
          congr 1; push_cast; ring
  rw [hr_sqrt, hz, mul_assoc, hpow]

/-- Polar evaluation of `canonicalWavefn2DCart` for `r > 0`. -/
theorem canonicalWavefn2DCart_polar (m₀ ω₀ ℏ a : ℝ) (n : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r)
    (η : ℝ) :
    canonicalWavefn2DCart m₀ ω₀ ℏ a n m (r * Real.cos η, r * Real.sin η) =
      canonicalWavefn2D m₀ ω₀ ℏ a n m r η := by
  have hsq : (r * Real.cos η) ^ 2 + (r * Real.sin η) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq η
  rw [canonicalWavefn2DCart_def, canonicalWavefn2D_def, hsq, Real.sqrt_sq hr.le,
    canonicalAngularCart_polar m hr η]

/-- Polar evaluation of `canonicalWavefn3DCart` for `r > 0`. -/
theorem canonicalWavefn3DCart_polar (m₀ ω₀ ℏ a : ℝ) (n : ℕ) (m : ℤ) (κ_z : ℝ) {r : ℝ}
    (hr : 0 < r) (η z : ℝ) :
    canonicalWavefn3DCart m₀ ω₀ ℏ a n m κ_z (r * Real.cos η, r * Real.sin η, z) =
      canonicalWavefn3D m₀ ω₀ ℏ a n m κ_z r η z := by
  rw [canonicalWavefn3DCart_def, canonicalWavefn3D_def,
    canonicalWavefn2DCart_polar m₀ ω₀ ℏ a n m hr η]

private lemma contDiffAt_zpow_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {q : E} {n : ℕ∞ω} (hf : ContDiffAt ℝ n f q) (hq : f q ≠ 0) (m : ℤ) :
    ContDiffAt ℝ n (fun p ↦ f p ^ m) q := by
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow k
  | negSucc k =>
    have h1 : (fun p ↦ f p ^ Int.negSucc k) = fun p ↦ (f p)⁻¹ ^ (k + 1) := by
      ext p; rw [zpow_negSucc, inv_pow]
    rw [h1]
    exact (hf.inv hq).pow (k + 1)

/-- Smoothness (`C^2`) of `canonicalAngularCart` on `\mathbb{R}^2 \setminus \{(0, 0)\}`. -/
theorem contDiffAt_canonicalAngularCart (m : ℤ) {q : ℝ × ℝ} (hq : q ≠ (0, 0)) :
    ContDiffAt ℝ 2 (canonicalAngularCart m) q := by
  have hfun : canonicalAngularCart m =
      fun p : ℝ × ℝ ↦ ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.equivRealProdCLM.symm p) ^ m *
        ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) ^ (-m) := by
    ext p; rw [canonicalAngularCart_def, Complex.equivRealProdCLM_symm_apply]
  rw [hfun]
  have hz_ne : Complex.equivRealProdCLM.symm q ≠ 0 := fun h ↦
    hq (Complex.equivRealProdCLM.symm.injective (h.trans (map_zero _).symm))
  have hz_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Complex.equivRealProdCLM.symm p) ^ m) q :=
    contDiffAt_zpow_of_ne Complex.equivRealProdCLM.symm.contDiff.contDiffAt hz_ne m
  have hr_pos : 0 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle; push Not at hle
    exact hq (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg q.1, sq_nonneg q.2]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg q.1, sq_nonneg q.2])))
  have hr_cd : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ ↦ ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) ^ (-m)) q :=
    contDiffAt_zpow_of_ne
      ((contDiffAt_sqrt_sq_add_sq hq 2).continuousLinearMap_comp Complex.ofRealCLM)
      (Complex.ofReal_ne_zero.mpr hr_pos.ne') (-m)
  exact (contDiffAt_const.mul hz_cd).mul hr_cd

private lemma secondDeriv_canonicalAngularWavefn (m : ℤ) (θ : ℝ) :
    deriv (fun η ↦ deriv (fun ξ ↦ canonicalAngularWavefn m ξ) η) θ =
      -(((m : ℝ) ^ 2 : ℝ) : ℂ) * canonicalAngularWavefn m θ := by
  set c : ℂ := Complex.I * (m : ℂ)
  have hd1 : ∀ η : ℝ, deriv (fun ξ ↦ canonicalAngularWavefn m ξ) η =
      c * canonicalAngularWavefn m η := fun η ↦ by
    have harg : HasDerivAt (fun ξ : ℝ ↦ c * (ξ : ℂ)) c η := by
      simpa using (hasDerivAt_id' η).ofReal_comp.const_mul c
    have hfun : (fun ξ : ℝ ↦ canonicalAngularWavefn m ξ) =
        fun ξ : ℝ ↦ ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (c * (ξ : ℂ)) := by
      ext ξ; rw [canonicalAngularWavefn_def]; congr 2; dsimp only [c]; push_cast; ring
    rw [hfun, (harg.cexp.const_mul ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)).deriv,
      canonicalAngularWavefn_def]
    dsimp only [c]; push_cast; ring
  have hd2 : deriv (fun η ↦ c * canonicalAngularWavefn m η) θ =
      c * (c * canonicalAngularWavefn m θ) := by
    have harg : HasDerivAt (fun η : ℝ ↦ c * (η : ℂ)) c θ := by
      simpa using (hasDerivAt_id' θ).ofReal_comp.const_mul c
    have hfun : (fun η : ℝ ↦ c * canonicalAngularWavefn m η) =
        fun η : ℝ ↦ (c * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.exp (c * (η : ℂ)) := by
      ext η; rw [canonicalAngularWavefn_def]; dsimp only [c]; push_cast; ring
    rw [hfun, (harg.cexp.const_mul (c * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ))).deriv,
      canonicalAngularWavefn_def]
    dsimp only [c]; push_cast; ring
  simp_rw [hd1]
  rw [hd2]
  have hc2 : c ^ 2 = -(((m : ℝ) ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]; rw [mul_pow, Complex.I_sq]; push_cast; ring
  linear_combination canonicalAngularWavefn m θ * hc2

private lemma vonRoosCanKinetic2D_mul_const (M : ℝ → ℝ) (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (c : ℂ)
    (x y : ℝ) :
    vonRoosCanKinetic2D M ℏ (fun p ↦ u p * c) x y = vonRoosCanKinetic2D M ℏ u x y * c := by
  have hpull : ∀ (g : ℝ → ℝ) (v : ℝ → ℂ) (t : ℝ),
      deriv (fun s ↦ (g s : ℂ) * (v s * c)) t = deriv (fun s ↦ (g s : ℂ) * v s) t * c :=
    fun g v t ↦ by
      rw [show (fun s ↦ (g s : ℂ) * (v s * c)) = fun s ↦ ((g s : ℂ) * v s) * c from
        by ext s; ring, deriv_mul_const_field]
  have hpull2 : ∀ (g1 g2 : ℝ → ℝ) (v : ℝ → ℂ) (t : ℝ),
      deriv (fun s ↦ (g1 s : ℂ) * (-(Complex.I * (ℏ : ℂ)) *
        (deriv (fun r ↦ (g2 r : ℂ) * (v r * c)) s))) t =
      deriv (fun s ↦ (g1 s : ℂ) * (-(Complex.I * (ℏ : ℂ)) *
        deriv (fun r ↦ (g2 r : ℂ) * v r) s)) t * c := fun g1 g2 v t ↦ by
    simp_rw [hpull g2 v]
    rw [show (fun s ↦ (g1 s : ℂ) * (-(Complex.I * (ℏ : ℂ)) *
        (deriv (fun r ↦ (g2 r : ℂ) * v r) s * c))) =
      fun s ↦ ((g1 s : ℂ) * (-(Complex.I * (ℏ : ℂ)) *
        deriv (fun r ↦ (g2 r : ℂ) * v r) s)) * c from by ext s; ring, deriv_mul_const_field]
  rw [vonRoosCanKinetic2D_def, vonRoosCanKinetic2D_def]
  simp only [momCanX2D_def, momCanY2D_def, partialX2D_def, partialY2D_def]
  rw [hpull2 (fun t ↦ M (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)))
      (fun s ↦ M (Real.sqrt (s ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ))) (fun s ↦ u (s, y)) x,
    hpull2 (fun t ↦ M (Real.sqrt (x ^ 2 + t ^ 2)) ^ (-(1 / 2 : ℝ)))
      (fun s ↦ M (Real.sqrt (x ^ 2 + s ^ 2)) ^ (-(1 / 4 : ℝ))) (fun s ↦ u (x, s)) y]
  ring

private lemma real_eigen_aux {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (n : ℕ) (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    -(ℏ ^ 2 / (2 * pdmMass m₀ ω₀ ℏ a ρ)) *
        (deriv (deriv (canonicalRadialWavefn m₀ ω₀ ℏ a n m)) ρ +
          (1 - 2 * a) * (1 / ρ) * deriv (canonicalRadialWavefn m₀ ω₀ ℏ a n m) ρ +
          (3 / 4 * a ^ 2 / ρ ^ 2) * canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ -
          ((m : ℝ) ^ 2 / ρ ^ 2) * canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ) +
        (pdmMass m₀ ω₀ ℏ a ρ * ω₀ ^ 2 / 2 * ρ ^ 2) *
          canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ =
      canonicalEnergy ω₀ ℏ a n m * canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ := by
  set M := pdmMass m₀ ω₀ ℏ a
  set P := canonicalRadialWavefn m₀ ω₀ ℏ a n m
  have hM_pos : 0 < M ρ := pdmMass_pos hm₀ hω hℏ a hρ.ne'
  have hM_val : M ρ = m₀ * (lambda0 m₀ ω₀ ℏ) ^ (2 * a) * ρ ^ (2 * a) :=
    pdmMass_eq_rpow_of_pos a hρ
  have hlam_pos : 0 < lambda0 m₀ ω₀ ℏ := lambda0_pos hm₀ hω hℏ
  have hlam_sq : lambda0 m₀ ω₀ ℏ ^ 2 = m₀ * ω₀ / ℏ := lambda0_sq hm₀.le hω.le hℏ.le
  have hlam4 : lambda0 m₀ ω₀ ℏ ^ (4 * a + 4) =
      (lambda0 m₀ ω₀ ℏ ^ 2) ^ 2 * (lambda0 m₀ ω₀ ℏ ^ (2 * a)) ^ 2 := by
    have h1 : (lambda0 m₀ ω₀ ℏ ^ 2) ^ 2 = lambda0 m₀ ω₀ ℏ ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h2 : (lambda0 m₀ ω₀ ℏ ^ (2 * a)) ^ 2 = lambda0 m₀ ω₀ ℏ ^ (4 * a) := by
      rw [← Real.rpow_natCast (lambda0 m₀ ω₀ ℏ ^ (2 * a)) 2, ← Real.rpow_mul hlam_pos.le]
      congr 1; ring
    rw [h1, h2, ← Real.rpow_add hlam_pos]; congr 1; ring
  have hρ4 : ρ ^ (4 * a + 2) = (ρ ^ (2 * a)) ^ 2 * ρ ^ 2 := by
    rw [← Real.rpow_natCast (ρ ^ (2 * a)) 2, ← Real.rpow_mul hρ.le,
      ← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ]
    congr 1; push_cast; ring
  have h_ode := canonicalRadialWavefn_ode_div hm₀ hω hℏ ha n m hρ
  dsimp only at h_ode
  have hlam_ne : lambda0 m₀ ω₀ ℏ ^ (2 * a) ≠ 0 :=
    (Real.rpow_pos_of_pos hlam_pos _).ne'
  have hρ2a_ne : ρ ^ (2 * a) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  have hpot_r : M ρ * ω₀ ^ 2 / 2 * ρ ^ 2 =
      (ℏ ^ 2 / (2 * M ρ)) * (lambda0 m₀ ω₀ ℏ ^ (4 * a + 4) * ρ ^ (4 * a + 2)) := by
    rw [hM_val, hlam4, hρ4, hlam_sq]
    field_simp [hm₀.ne', hℏ.ne', hlam_ne, hρ2a_ne]
  have hE_r : canonicalEnergy ω₀ ℏ a n m =
      (ℏ ^ 2 / (2 * M ρ)) * ((2 * m₀ * canonicalEnergy ω₀ ℏ a n m / ℏ ^ 2) *
        lambda0 m₀ ω₀ ℏ ^ (2 * a) * ρ ^ (2 * a)) := by
    rw [hM_val]; field_simp [hm₀.ne', hℏ.ne', hlam_ne, hρ2a_ne]
  rw [hpot_r, hE_r]
  have h_alg :
      -(ℏ ^ 2 / (2 * M ρ)) * (deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        (3 / 4 * a ^ 2 / ρ ^ 2) * P ρ - ((m : ℝ) ^ 2 / ρ ^ 2) * P ρ) +
        (ℏ ^ 2 / (2 * M ρ)) * (lambda0 m₀ ω₀ ℏ ^ (4 * a + 4) * ρ ^ (4 * a + 2)) * P ρ -
        (ℏ ^ 2 / (2 * M ρ)) * ((2 * m₀ * canonicalEnergy ω₀ ℏ a n m / ℏ ^ 2) *
          lambda0 m₀ ω₀ ℏ ^ (2 * a) * ρ ^ (2 * a)) * P ρ =
      -(ℏ ^ 2 / (2 * M ρ)) * (deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        ((2 * m₀ * canonicalEnergy ω₀ ℏ a n m / ℏ ^ 2) *
            (lambda0 m₀ ω₀ ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω₀ ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * P ρ) := by
    field_simp [hM_pos.ne', hρ.ne']; ring
  have hzero : -(ℏ ^ 2 / (2 * M ρ)) * (deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
      ((2 * m₀ * canonicalEnergy ω₀ ℏ a n m / ℏ ^ 2) *
          (lambda0 m₀ ω₀ ℏ) ^ (2 * a) * ρ ^ (2 * a) -
        (lambda0 m₀ ω₀ ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
        ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * P ρ) = 0 := by
    rw [h_ode, mul_zero]
  linarith

private lemma complex_eigen_factor_aux (ℏ Mρ ρ a m ω₀ E Pρ dP ddP : ℝ) (Φ : ℂ)
    (h_real : -(ℏ ^ 2 / (2 * Mρ)) * (ddP + (1 - 2 * a) * (1 / ρ) * dP +
      (3 / 4 * a ^ 2 / ρ ^ 2) * Pρ - ((m : ℝ) ^ 2 / ρ ^ 2) * Pρ) +
      (Mρ * ω₀ ^ 2 / 2 * ρ ^ 2) * Pρ = E * Pρ) :
    -((ℏ : ℂ) ^ 2 / (2 * (Mρ : ℂ))) *
        ((ddP : ℂ) * Φ +
          ((1 - 2 * (a : ℂ)) * (1 / (ρ : ℂ))) * ((dP : ℂ) * Φ) +
          ((3 / 4 * (a : ℂ) ^ 2 / (ρ : ℂ) ^ 2)) * ((Pρ : ℂ) * Φ) +
          (1 / (ρ : ℂ) ^ 2) * ((Pρ : ℂ) * (-((m : ℂ) ^ 2) * Φ))) +
        ((Mρ : ℂ) * (ω₀ : ℂ) ^ 2 / 2 * (ρ : ℂ) ^ 2) * ((Pρ : ℂ) * Φ) =
      (E : ℂ) * ((Pρ : ℂ) * Φ) := by
  have h_c := congrArg (fun r : ℝ ↦ (r : ℂ) * Φ) h_real
  push_cast at h_c
  calc -((ℏ : ℂ) ^ 2 / (2 * (Mρ : ℂ))) *
        ((ddP : ℂ) * Φ +
          ((1 - 2 * (a : ℂ)) * (1 / (ρ : ℂ))) * ((dP : ℂ) * Φ) +
          ((3 / 4 * (a : ℂ) ^ 2 / (ρ : ℂ) ^ 2)) * ((Pρ : ℂ) * Φ) +
          (1 / (ρ : ℂ) ^ 2) * ((Pρ : ℂ) * (-((m : ℂ) ^ 2) * Φ))) +
        ((Mρ : ℂ) * (ω₀ : ℂ) ^ 2 / 2 * (ρ : ℂ) ^ 2) * ((Pρ : ℂ) * Φ)
      = (-((ℏ : ℂ) ^ 2 / (2 * (Mρ : ℂ))) *
          ((ddP : ℂ) + (1 - 2 * (a : ℂ)) * (1 / (ρ : ℂ)) * (dP : ℂ) +
            (3 / 4 * (a : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * (Pρ : ℂ) -
            ((m : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * (Pρ : ℂ)) +
          ((Mρ : ℂ) * (ω₀ : ℂ) ^ 2 / 2 * (ρ : ℂ) ^ 2) * (Pρ : ℂ)) * Φ := by ring
    _ = ((E : ℂ) * (Pρ : ℂ)) * Φ := h_c
    _ = (E : ℂ) * ((Pρ : ℂ) * Φ) := by ring

/-- 2D transverse eigenvalue equation for `canonicalWavefn2DCart` on
`\mathbb{R}^2 \setminus \{(0, 0)\}`. -/
theorem vonRoosCanHamiltonian2D_canonicalWavefn2DCart {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω₀) (hℏ : 0 < ℏ) (ha : -1 < a) (n : ℕ) (m : ℤ) {x y : ℝ}
    (hxy : (x, y) ≠ (0, 0)) :
    let u := canonicalWavefn2DCart m₀ ω₀ ℏ a n m
    vonRoosCanKinetic2D (pdmMass m₀ ω₀ ℏ a) ℏ u x y +
        (pdmPotential m₀ ω₀ ℏ a x y : ℂ) * u (x, y) =
      (canonicalEnergy ω₀ ℏ a n m : ℂ) * u (x, y) := by
  intro u
  set ρ := Real.sqrt (x ^ 2 + y ^ 2)
  have hρ : 0 < ρ := by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle; push Not at hle
    exact hxy (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y])))
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  set θ := Complex.arg z
  have hnorm_z : ‖z‖ = ρ := by rw [Complex.norm_def, Complex.normSq_add_mul_I]
  have hz_ne : z ≠ 0 := by rw [← norm_ne_zero_iff, hnorm_z]; exact hρ.ne'
  have hx_eq : x = ρ * Real.cos θ := by
    rw [Complex.cos_arg hz_ne, hnorm_z, show z.re = x by simp [z], mul_div_cancel₀ _ hρ.ne']
  have hy_eq : y = ρ * Real.sin θ := by
    rw [Complex.sin_arg, hnorm_z, show z.im = y by simp [z], mul_div_cancel₀ _ hρ.ne']
  have hpolar : (ρ * Real.cos θ, ρ * Real.sin θ) = (x, y) := Prod.ext hx_eq.symm hy_eq.symm
  set M := pdmMass m₀ ω₀ ℏ a
  set P := canonicalRadialWavefn m₀ ω₀ ℏ a n m
  have hM_cd : ContDiffAt ℝ 2 M ρ := by
    have hev : M =ᶠ[𝓝 ρ] fun r : ℝ ↦ m₀ * (lambda0 m₀ ω₀ ℏ) ^ (2 * a) * r ^ (2 * a) := by
      filter_upwards [eventually_gt_nhds hρ] with r hr; exact pdmMass_eq_rpow_of_pos a hr
    exact (contDiffAt_const.mul (ContDiffAt.rpow_const_of_ne (p := 2 * a)
      contDiffAt_id hρ.ne')).congr_of_eventuallyEq hev
  have hM_pos : 0 < M ρ := pdmMass_pos hm₀ hω hℏ a hρ.ne'
  have hP_cd : ContDiffAt ℝ 2 P ρ := contDiffAt_canonicalRadialWavefn hm₀ hω hℏ ha n m hρ
  have hΦ_cd : ContDiffAt ℝ 2 (canonicalAngularCart m) (ρ * Real.cos θ, ρ * Real.sin θ) := by
    rw [hpolar]; exact contDiffAt_canonicalAngularCart m hxy
  have hΦ_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (ρ, θ),
      canonicalAngularCart m (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
        canonicalAngularWavefn m q.2 := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hρ)] with q hq
    exact canonicalAngularCart_polar m hq q.2
  have hkin := vonRoosCanKinetic2D_cartesian_product (M := M) (P := P)
    (Φ_cart := canonicalAngularCart m) (Φ := canonicalAngularWavefn m) (ℏ := ℏ)
    hρ hM_cd hM_pos hP_cd hΦ_cd hΦ_eq
  have hkin' : vonRoosCanKinetic2D M ℏ u x y =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (((deriv (deriv P) ρ : ℝ) : ℂ) * canonicalAngularWavefn m θ +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) * (((deriv P ρ : ℝ) : ℂ) *
            canonicalAngularWavefn m θ) +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) : ℝ) : ℂ) *
            ((P ρ : ℂ) * canonicalAngularWavefn m θ) +
          ((1 / ρ ^ 2 : ℝ) : ℂ) * ((P ρ : ℂ) *
            deriv (fun η ↦ deriv (fun ξ ↦ canonicalAngularWavefn m ξ) η) θ)) := by
    rw [hx_eq, hy_eq]; exact hkin
  have hM1 : deriv M ρ / M ρ = 2 * a / ρ := deriv_pdmMass_div hm₀ hω hℏ a hρ
  have hM2 : deriv (deriv M) ρ / M ρ = 2 * a * (2 * a - 1) / ρ ^ 2 :=
    deriv_deriv_pdmMass_div hm₀ hω hℏ a hρ
  have h_a_coeff :
      -(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
        (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
        (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) = (3 / 4 * a ^ 2) / ρ ^ 2 := by
    rw [hM1, hM2]; field_simp [hρ.ne']; ring
  have h_r_coeff : 1 / ρ - deriv M ρ / M ρ = (1 - 2 * a) * (1 / ρ) := by
    rw [hM1]; field_simp [hρ.ne']
  have hΦ2 : deriv (fun η ↦ deriv (fun ξ ↦ canonicalAngularWavefn m ξ) η) θ =
      -(((m : ℝ) ^ 2 : ℝ) : ℂ) * canonicalAngularWavefn m θ :=
    secondDeriv_canonicalAngularWavefn m θ
  have hpot_val : pdmPotential m₀ ω₀ ℏ a x y = M ρ * ω₀ ^ 2 / 2 * ρ ^ 2 := by
    rw [pdmPotential_def, show Real.sqrt (x ^ 2 + y ^ 2) = ρ from rfl,
      Real.sq_sqrt (by positivity)]
  have hu_val : u (x, y) = (P ρ : ℂ) * canonicalAngularWavefn m θ := by
    dsimp only [u]; rw [hx_eq, hy_eq, canonicalWavefn2DCart_polar m₀ ω₀ ℏ a n m hρ θ,
      canonicalWavefn2D_def]
  have h_real_eigen := real_eigen_aux hm₀ hω hℏ ha n m hρ
  rw [hkin', h_a_coeff, h_r_coeff, hΦ2, hpot_val, hu_val]
  push_cast
  exact complex_eigen_factor_aux ℏ (M ρ) ρ a m ω₀ (canonicalEnergy ω₀ ℏ a n m)
    (P ρ) (deriv P ρ) (deriv (deriv P) ρ) (canonicalAngularWavefn m θ) h_real_eigen

/-- Full 3D stationary Schrödinger eigenvalue equation (`\ref{scheq-03}`) for the canonical
von Roos Hamiltonian on `(\mathbb{R}^2 \setminus \{(0, 0)\}) \times \mathbb{R}`. -/
theorem vonRoosCanHamiltonian3D_canonicalWavefn3DCart {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω₀) (hℏ : 0 < ℏ) (ha : -1 < a) (n : ℕ) (m : ℤ) (κ_z : ℝ)
    {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) (z : ℝ) :
    vonRoosCanHamiltonian3D m₀ ω₀ ℏ a (canonicalWavefn3DCart m₀ ω₀ ℏ a n m κ_z) x y z =
      (canonicalTotalEnergy m₀ ω₀ ℏ a n m κ_z : ℂ) *
        canonicalWavefn3DCart m₀ ω₀ ℏ a n m κ_z (x, y, z) := by
  set u := canonicalWavefn2DCart m₀ ω₀ ℏ a n m
  set ψ := canonicalWavefn3DCart m₀ ω₀ ℏ a n m κ_z
  have h_trans : vonRoosCanKinetic2D (pdmMass m₀ ω₀ ℏ a) ℏ
      (fun p : ℝ × ℝ ↦ ψ (p.1, p.2, z)) x y =
      vonRoosCanKinetic2D (pdmMass m₀ ω₀ ℏ a) ℏ u x y * axialWavefn κ_z z := by
    have hfun : (fun p : ℝ × ℝ ↦ ψ (p.1, p.2, z)) = fun p ↦ u p * axialWavefn κ_z z := rfl
    rw [hfun, vonRoosCanKinetic2D_mul_const]
  have hz_deriv1 : ∀ t : ℝ, momCanZ ℏ ψ x y t =
      ((ℏ * κ_z : ℝ) : ℂ) * (u (x, y) * axialWavefn κ_z t) := fun t ↦ by
    rw [momCanZ_def, partialZ_def]
    have harg : HasDerivAt (fun s : ℝ ↦ (Complex.I * (κ_z : ℂ)) * (s : ℂ))
        (Complex.I * (κ_z : ℂ)) t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.const_mul (Complex.I * (κ_z : ℂ))
    have hfun : (fun s : ℝ ↦ ψ (x, y, s)) =
        fun s : ℝ ↦ (u (x, y) * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.exp ((Complex.I * (κ_z : ℂ)) * (s : ℂ)) := by
      ext s
      rw [show ψ (x, y, s) = u (x, y) * axialWavefn κ_z s from rfl, axialWavefn_def]
      have hexp : Complex.I * ((κ_z * s : ℝ) : ℂ) = (Complex.I * (κ_z : ℂ)) * (s : ℂ) := by
        push_cast; ring
      rw [hexp]; ring
    rw [hfun, (harg.cexp.const_mul (u (x, y) * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ))).deriv]
    have hi : -(Complex.I * (ℏ : ℂ)) * (Complex.I * (κ_z : ℂ)) = ((ℏ * κ_z : ℝ) : ℂ) := by
      calc -(Complex.I * (ℏ : ℂ)) * (Complex.I * (κ_z : ℂ))
          = -(Complex.I ^ 2) * ((ℏ : ℂ) * (κ_z : ℂ)) := by ring
        _ = ((ℏ * κ_z : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    rw [axialWavefn_def]
    calc -(Complex.I * (ℏ : ℂ)) * (u (x, y) * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (Complex.exp ((Complex.I * (κ_z : ℂ)) * (t : ℂ)) * (Complex.I * (κ_z : ℂ))))
        = (-(Complex.I * (ℏ : ℂ)) * (Complex.I * (κ_z : ℂ))) *
            (u (x, y) * (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
              Complex.exp ((Complex.I * (κ_z : ℂ)) * (t : ℂ)))) := by ring
      _ = ((ℏ * κ_z : ℝ) : ℂ) * (u (x, y) * (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((κ_z * t : ℝ) : ℂ)))) := by
          rw [hi]; congr 3; push_cast; ring
  have hz_deriv2 : momCanZ ℏ (fun p ↦ momCanZ ℏ ψ p.1 p.2.1 p.2.2) x y z =
      ((ℏ ^ 2 * κ_z ^ 2 : ℝ) : ℂ) * ψ (x, y, z) := by
    rw [momCanZ_def, partialZ_def,
      show (fun t : ℝ ↦ momCanZ ℏ ψ x y t) =
        fun t : ℝ ↦ ((ℏ * κ_z : ℝ) : ℂ) * (u (x, y) * axialWavefn κ_z t) from funext hz_deriv1,
      deriv_const_mul_field]
    have hψ_eq : ψ (x, y, z) = u (x, y) * axialWavefn κ_z z := rfl
    have hderiv_eq : deriv (fun t : ℝ ↦ u (x, y) * axialWavefn κ_z t) z =
        partialZ ψ x y z := by
      rw [partialZ_def]; rfl
    calc -(Complex.I * (ℏ : ℂ)) *
          (((ℏ * κ_z : ℝ) : ℂ) * deriv (fun t : ℝ ↦ u (x, y) * axialWavefn κ_z t) z)
        = ((ℏ * κ_z : ℝ) : ℂ) * (-(Complex.I * (ℏ : ℂ)) * partialZ ψ x y z) := by
          rw [hderiv_eq]; ring
      _ = ((ℏ * κ_z : ℝ) : ℂ) * momCanZ ℏ ψ x y z := by rw [← momCanZ_def]
      _ = ((ℏ * κ_z : ℝ) : ℂ) * (((ℏ * κ_z : ℝ) : ℂ) * (u (x, y) * axialWavefn κ_z z)) := by
          rw [hz_deriv1 z]
      _ = ((ℏ ^ 2 * κ_z ^ 2 : ℝ) : ℂ) * ψ (x, y, z) := by
          rw [hψ_eq]; push_cast; ring
  have h2d := vonRoosCanHamiltonian2D_canonicalWavefn2DCart hm₀ hω hℏ ha n m hxy
  dsimp only at h2d
  rw [vonRoosCanHamiltonian3D_def, vonRoosCanKinetic3D_def, h_trans, hz_deriv2,
    canonicalTotalEnergy_def, axialEnergy_def]
  have h_ax : (1 / (2 * (m₀ : ℂ))) * (((ℏ ^ 2 * κ_z ^ 2 : ℝ) : ℂ) * ψ (x, y, z)) =
      ((ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) : ℝ) : ℂ) * ψ (x, y, z) := by push_cast; ring
  rw [h_ax]
  calc vonRoosCanKinetic2D (pdmMass m₀ ω₀ ℏ a) ℏ u x y * axialWavefn κ_z z +
        ((ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) : ℝ) : ℂ) * ψ (x, y, z) +
        (pdmPotential m₀ ω₀ ℏ a x y : ℂ) * ψ (x, y, z)
      = (vonRoosCanKinetic2D (pdmMass m₀ ω₀ ℏ a) ℏ u x y +
          (pdmPotential m₀ ω₀ ℏ a x y : ℂ) * u (x, y)) * axialWavefn κ_z z +
          ((ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) : ℝ) : ℂ) * ψ (x, y, z) := by
          dsimp only [ψ]; rw [canonicalWavefn3DCart_def]; ring
    _ = ((canonicalEnergy ω₀ ℏ a n m : ℂ) * u (x, y)) * axialWavefn κ_z z +
          ((ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) : ℝ) : ℂ) * ψ (x, y, z) := by rw [h2d]
    _ = ((canonicalEnergy ω₀ ℏ a n m + ℏ ^ 2 * κ_z ^ 2 / (2 * m₀) : ℝ) : ℂ) * ψ (x, y, z) := by
          dsimp only [ψ]; rw [canonicalWavefn3DCart_def]; push_cast; ring

end LaguerreODEAndEigenfunctions

end Papers.arxiv_2605_08986
