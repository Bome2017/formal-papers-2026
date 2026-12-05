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

public import Papers.arxiv_2605_08986.CylindricalOperators

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Canonical Radial ODE, Contact Point Transformation, and Boundary Asymptotics

Formalization of the first half of Section 3 of `arXiv:2605.08986v1`: radial position-dependent
mass substitution (`scheq-rho-02`, `scheq-rho-03`), contact point transformation (`cpt`,
`scheq-rho-04`, `scheq-rho-05`), and boundary indicial exponent and asymptotic envelope
(`alphabeta`, `f-01`, `bc-wf`, `scheq-rho-06`, `scheq-rho-07`), under standard Lean axioms.

## Main declarations

* `transverseWavevector`, `radialSchrodinger_pdmMass_eq`, `radialODE_eq_mul_sq`,
  `contactCoord_radialODE_eq`, `contactCoord_radialODE_compact_eq`.
* `canonicalBoundaryExponent`, `canonicalBoundaryEnvelope`, `canonicalBoundaryExponent_indicial`,
  `tendsto_canonicalBoundaryEnvelope_atTop`, `canonicalBoundaryExponent_pos_of_ne_or_pos`,
  `tendsto_canonicalBoundaryEnvelope_nhdsGT_zero`, `canonicalBoundaryExponent_zero_neg`,
  `tendsto_canonicalBoundaryEnvelope_nhdsGT_zero_of_neg`, `canonicalBoundaryEnvelope_zero_zero`,
  `productRule_contactODE`, `envelope_contactODE_eq`.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Filter
open scoped Topology ContDiff

section RadialContactTransformation

/-- Transverse wavevector `\kappa_{\rho,\varphi} = \sqrt{2 m_0 E_{\rho,\varphi} / \hbar^2}`. -/
noncomputable def transverseWavevector (m₀ ℏ E_rp : ℝ) : ℝ :=
  Real.sqrt (2 * m₀ * E_rp / ℏ ^ 2)

/-- Definitional expansion of `transverseWavevector`. -/
theorem transverseWavevector_def (m₀ ℏ E_rp : ℝ) :
    transverseWavevector m₀ ℏ E_rp = Real.sqrt (2 * m₀ * E_rp / ℏ ^ 2) := by rfl

/-- Square identity `\kappa_{\rho,\varphi}^2 = 2 m_0 E_{\rho,\varphi} / \hbar^2`. -/
theorem transverseWavevector_sq {m₀ ℏ E_rp : ℝ} (hm₀ : 0 ≤ m₀) (hE : 0 ≤ E_rp) :
    transverseWavevector m₀ ℏ E_rp ^ 2 = 2 * m₀ * E_rp / ℏ ^ 2 :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hm₀) hE) (sq_nonneg ℏ))

/-- Substituting `M(\rho) = m_0 \lambda_0^{2a} (\rho^2)^a` into `scheq-rho-01` yields
`scheq-rho-02` for `\rho > 0`. -/
theorem radialSchrodinger_pdmMass_eq {m₀ ω₀ ℏ a E_rp : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (m : ℤ) (P : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let M := pdmMass m₀ ω₀ ℏ a
    let lam := lambda0 m₀ ω₀ ℏ
    ρ ^ 2 * deriv (deriv P) ρ + (ρ - ρ ^ 2 * (deriv M ρ / M ρ)) * deriv P ρ +
        ((7 * ρ ^ 2 / 16) * (deriv M ρ / M ρ) ^ 2 -
          ρ ^ 2 * deriv (deriv M) ρ / (4 * M ρ) - ρ * deriv M ρ / (4 * M ρ) +
          2 * ρ ^ 2 * M ρ * E_rp / ℏ ^ 2 - (m : ℝ) ^ 2 -
          M ρ ^ 2 * ω₀ ^ 2 / ℏ ^ 2 * ρ ^ 4) * P ρ =
      ρ ^ 2 * deriv (deriv P) ρ + (1 - 2 * a) * ρ * deriv P ρ +
        ((2 * m₀ * E_rp / ℏ ^ 2) * lam ^ (2 * a) * ρ ^ (2 * a + 2) -
          lam ^ (4 * a + 4) * ρ ^ (4 * a + 4) - (m : ℝ) ^ 2 + 3 / 4 * a ^ 2) * P ρ := by
  intro M lam
  have hM1 : deriv M ρ / M ρ = 2 * a / ρ := deriv_pdmMass_div hm₀ hω hℏ a hρ
  have hM2 : deriv (deriv M) ρ / M ρ = 2 * a * (2 * a - 1) / ρ ^ 2 :=
    deriv_deriv_pdmMass_div hm₀ hω hℏ a hρ
  have hM_val : M ρ = m₀ * lam ^ (2 * a) * ρ ^ (2 * a) := pdmMass_eq_rpow_of_pos a hρ
  have hlam_pos : 0 < lam := lambda0_pos hm₀ hω hℏ
  have hlam_sq : lam ^ 2 = m₀ * ω₀ / ℏ := lambda0_sq hm₀.le hω.le hℏ.le
  have h_coeff_P' : ρ - ρ ^ 2 * (deriv M ρ / M ρ) = (1 - 2 * a) * ρ := by
    rw [hM1]; field_simp [hρ.ne']
  have h_a_terms :
      (7 * ρ ^ 2 / 16) * (deriv M ρ / M ρ) ^ 2 -
        ρ ^ 2 * deriv (deriv M) ρ / (4 * M ρ) -
        ρ * deriv M ρ / (4 * M ρ) = 3 / 4 * a ^ 2 := by
    rw [show ρ ^ 2 * deriv (deriv M) ρ / (4 * M ρ) =
        ρ ^ 2 / 4 * (deriv (deriv M) ρ / M ρ) from by ring,
      show ρ * deriv M ρ / (4 * M ρ) = ρ / 4 * (deriv M ρ / M ρ) from by ring, hM1, hM2]
    field_simp [hρ.ne']; ring
  have h_energy : 2 * ρ ^ 2 * M ρ * E_rp / ℏ ^ 2 =
      (2 * m₀ * E_rp / ℏ ^ 2) * lam ^ (2 * a) * ρ ^ (2 * a + 2) := by
    rw [hM_val, show (2 * a + 2 : ℝ) = 2 * a + (2 : ℕ) by ring, Real.rpow_add hρ,
      Real.rpow_natCast]; ring
  have h_pot : M ρ ^ 2 * ω₀ ^ 2 / ℏ ^ 2 * ρ ^ 4 = lam ^ (4 * a + 4) * ρ ^ (4 * a + 4) := by
    rw [hM_val]
    have hlam4 : (lambda0 m₀ ω₀ ℏ ^ 2) ^ 2 * (lambda0 m₀ ω₀ ℏ ^ (2 * a)) ^ 2 =
        lambda0 m₀ ω₀ ℏ ^ (4 * a + 4) := by
      have h1 : (lambda0 m₀ ω₀ ℏ ^ 2) ^ 2 = lambda0 m₀ ω₀ ℏ ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have h2 : (lambda0 m₀ ω₀ ℏ ^ (2 * a)) ^ 2 = lambda0 m₀ ω₀ ℏ ^ (4 * a) := by
        rw [← Real.rpow_natCast (lambda0 m₀ ω₀ ℏ ^ (2 * a)) 2, ← Real.rpow_mul hlam_pos.le]
        congr 1; ring
      rw [h1, h2, ← Real.rpow_add hlam_pos]; congr 1; ring
    have hρ4 : (ρ ^ (2 * a)) ^ 2 * ρ ^ 4 = ρ ^ (4 * a + 4) := by
      rw [← Real.rpow_natCast (ρ ^ (2 * a)) 2, ← Real.rpow_mul hρ.le,
        ← Real.rpow_natCast ρ 4, ← Real.rpow_add hρ]
      congr 1; push_cast; ring
    dsimp only [lam]
    calc (m₀ * lambda0 m₀ ω₀ ℏ ^ (2 * a) * ρ ^ (2 * a)) ^ 2 * ω₀ ^ 2 / ℏ ^ 2 * ρ ^ 4
        = (m₀ * ω₀ / ℏ) ^ 2 * (lambda0 m₀ ω₀ ℏ ^ (2 * a)) ^ 2 *
            ((ρ ^ (2 * a)) ^ 2 * ρ ^ 4) := by ring
      _ = lambda0 m₀ ω₀ ℏ ^ (4 * a + 4) * ρ ^ (4 * a + 4) := by
          rw [← hlam_sq, hlam4, hρ4]
  rw [h_coeff_P']
  linear_combination (h_a_terms + h_energy - h_pot) * P ρ

/-- Dividing `scheq-rho-02` by `\rho^2` yields `scheq-rho-03` for `\rho > 0`. -/
theorem radialODE_eq_mul_sq (lam a κ_sq : ℝ) (m : ℤ) (P : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ 2 * deriv (deriv P) ρ + (1 - 2 * a) * ρ * deriv P ρ +
        (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a + 2) -
          lam ^ (4 * a + 4) * ρ ^ (4 * a + 4) - (m : ℝ) ^ 2 + 3 / 4 * a ^ 2) * P ρ =
      ρ ^ 2 * (deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) -
          lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * P ρ) := by
  have h1 : ρ ^ (2 * a + 2) = ρ ^ 2 * ρ ^ (2 * a) := by
    rw [show (2 * a + 2 : ℝ) = (2 : ℕ) + 2 * a by ring, Real.rpow_add hρ, Real.rpow_natCast]
  have h2 : ρ ^ (4 * a + 4) = ρ ^ 2 * ρ ^ (4 * a + 2) := by
    rw [show (4 * a + 4 : ℝ) = (2 : ℕ) + (4 * a + 2) by ring, Real.rpow_add hρ, Real.rpow_natCast]
  rw [h1, h2]
  field_simp [hρ.ne']; ring

private lemma hasDerivAt_deriv_of_contDiffAt_real {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h2 : deriv f = fun t ↦ fderiv ℝ f t 1 := by ext t; rw [← fderiv_apply_one_eq_deriv]
  rw [h2]
  exact ((ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp x h1).hasDerivAt

private lemma secondDeriv_comp_mul_rpow (c p : ℝ) {Ptilde : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ContDiffAt ℝ 2 Ptilde (c * ρ ^ p)) :
    deriv (fun r ↦ Ptilde (c * r ^ p)) ρ = (c * p * ρ ^ (p - 1)) * deriv Ptilde (c * ρ ^ p) ∧
      deriv (fun r ↦ deriv (fun s ↦ Ptilde (c * s ^ p)) r) ρ =
        (c ^ 2 * p ^ 2 * ρ ^ (2 * p - 2)) * deriv (deriv Ptilde) (c * ρ ^ p) +
          (c * p * (p - 1) * ρ ^ (p - 2)) * deriv Ptilde (c * ρ ^ p) := by
  have hξ_d : ∀ {r : ℝ}, 0 < r → HasDerivAt (fun s : ℝ ↦ c * s ^ p) (c * p * r ^ (p - 1)) r :=
    fun {r} hr ↦ ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul c).congr_deriv
      (by ring)
  have hd1 : ∀ {r : ℝ}, 0 < r → ContDiffAt ℝ 2 Ptilde (c * r ^ p) →
      deriv (fun s ↦ Ptilde (c * s ^ p)) r = (c * p * r ^ (p - 1)) * deriv Ptilde (c * r ^ p) :=
    fun {r} hr hPr ↦ by
      change deriv (Ptilde ∘ fun s : ℝ ↦ c * s ^ p) r = _
      rw [((hPr.differentiableAt (by norm_num)).hasDerivAt.comp r (hξ_d hr)).deriv, mul_comm]
  refine ⟨hd1 hρ hP, ?_⟩
  have hev : (fun r ↦ deriv (fun s ↦ Ptilde (c * s ^ p)) r) =ᶠ[𝓝 ρ]
      (fun r ↦ (c * p * r ^ (p - 1)) * deriv Ptilde (c * r ^ p)) := by
    filter_upwards [eventually_gt_nhds hρ,
      (hξ_d hρ).continuousAt.eventually (hP.eventually (by norm_num))] with r hr hPr
    exact hd1 hr hPr
  rw [hev.deriv_eq]
  have hc_d : HasDerivAt (fun r : ℝ ↦ c * p * r ^ (p - 1))
      (c * p * (p - 1) * ρ ^ (p - 2)) ρ := by
    have hp := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hρ.ne')).const_mul (c * p)
    refine hp.congr_deriv ?_
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  have hP2 : HasDerivAt (fun r ↦ deriv Ptilde (c * r ^ p))
      (deriv (deriv Ptilde) (c * ρ ^ p) * (c * p * ρ ^ (p - 1))) ρ :=
    (hasDerivAt_deriv_of_contDiffAt_real hP).comp_of_eq ρ (hξ_d hρ) rfl
  rw [(hc_d.fun_mul hP2).deriv]
  have hpow : (c * p * ρ ^ (p - 1)) * (c * p * ρ ^ (p - 1)) =
      c ^ 2 * p ^ 2 * ρ ^ (2 * p - 2) := by
    have h1 : ρ ^ (p - 1) * ρ ^ (p - 1) = ρ ^ (2 * p - 2) := by
      rw [← Real.rpow_add hρ]; ring_nf
    calc (c * p * ρ ^ (p - 1)) * (c * p * ρ ^ (p - 1))
        = c ^ 2 * p ^ 2 * (ρ ^ (p - 1) * ρ ^ (p - 1)) := by ring
      _ = c ^ 2 * p ^ 2 * ρ ^ (2 * p - 2) := by rw [h1]
  calc (c * p * (p - 1) * ρ ^ (p - 2)) * deriv Ptilde (c * ρ ^ p) +
        (c * p * ρ ^ (p - 1)) * (deriv (deriv Ptilde) (c * ρ ^ p) * (c * p * ρ ^ (p - 1)))
      = ((c * p * ρ ^ (p - 1)) * (c * p * ρ ^ (p - 1))) * deriv (deriv Ptilde) (c * ρ ^ p) +
          (c * p * (p - 1) * ρ ^ (p - 2)) * deriv Ptilde (c * ρ ^ p) := by ring
    _ = (c ^ 2 * p ^ 2 * ρ ^ (2 * p - 2)) * deriv (deriv Ptilde) (c * ρ ^ p) +
          (c * p * (p - 1) * ρ ^ (p - 2)) * deriv Ptilde (c * ρ ^ p) := by rw [hpow]

/-- Contact point transformation `\xi = \mathrm{contactCoord}(m_0, \omega, \hbar, a, \rho)`
(`cpt`) converts `scheq-rho-03` into `scheq-rho-04` for `\rho > 0`. -/
theorem contactCoord_radialODE_eq {m₀ ω₀ ℏ a κ_sq : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (m : ℤ) {Ptilde : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ContDiffAt ℝ 2 Ptilde (contactCoord m₀ ω₀ ℏ a ρ)) :
    let P := fun r ↦ Ptilde (contactCoord m₀ ω₀ ℏ a r)
    let ξ := contactCoord m₀ ω₀ ℏ a ρ
    let lam := lambda0 m₀ ω₀ ℏ
    deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) -
          lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * P ρ =
      (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
        (deriv (deriv Ptilde) ξ + (1 - a) / ((a + 1) * ξ) * deriv Ptilde ξ +
          (κ_sq * lam ^ (-2 : ℝ) / (a + 1) - ξ ^ 2 -
            ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ((a + 1) ^ 2 * ξ ^ 2)) * Ptilde ξ) := by
  intro P ξ lam
  have hlam_pos : 0 < lam := lambda0_pos hm₀ hω hℏ
  have ha1_pos : 0 < a + 1 := by linarith
  have hs_pos : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr ha1_pos
  have hc_eq : contactCoord m₀ ω₀ ℏ a =
      fun r ↦ (lam ^ (a + 1) / Real.sqrt (a + 1)) * r ^ (a + 1) := by
    ext r; exact contactCoord_def m₀ ω₀ ℏ a r
  have hP' : ContDiffAt ℝ 2 Ptilde
      ((lam ^ (a + 1) / Real.sqrt (a + 1)) * ρ ^ (a + 1)) := by
    simpa [hc_eq] using hP
  obtain ⟨hP1, hP2⟩ := secondDeriv_comp_mul_rpow
    (lam ^ (a + 1) / Real.sqrt (a + 1)) (a + 1) hρ hP'
  have h_fun_eq : (fun r ↦ Ptilde (lam ^ (a + 1) / Real.sqrt (a + 1) * r ^ (a + 1))) = P := by
    ext r; dsimp only [P]; rw [hc_eq]
  rw [h_fun_eq] at hP1 hP2
  have h_pt_eq : lam ^ (a + 1) / Real.sqrt (a + 1) * ρ ^ (a + 1) = ξ := by
    dsimp only [ξ]; rw [hc_eq]
  rw [h_pt_eq] at hP1 hP2
  have hP1' : deriv P ρ =
      ((lam ^ (a + 1) / Real.sqrt (a + 1)) * (a + 1) * ρ ^ a) * deriv Ptilde ξ := by
    simpa [add_sub_cancel_right] using hP1
  have hP2' : deriv (deriv P) ρ =
      (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * deriv (deriv Ptilde) ξ +
        ((lam ^ (a + 1) / Real.sqrt (a + 1)) * (a + 1) * a * ρ ^ (a - 1)) *
          deriv Ptilde ξ := by
    have hc2 : (lam ^ (a + 1) / Real.sqrt (a + 1)) ^ 2 * (a + 1) ^ 2 *
        ρ ^ (2 * (a + 1) - 2) = lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a) := by
      have h1 : (lambda0 m₀ ω₀ ℏ ^ (a + 1)) ^ 2 = lambda0 m₀ ω₀ ℏ ^ (2 * a + 2) := by
        rw [← Real.rpow_natCast (lambda0 m₀ ω₀ ℏ ^ (a + 1)) 2, ← Real.rpow_mul hlam_pos.le]
        congr 1; ring
      rw [div_pow, Real.sq_sqrt ha1_pos.le, show 2 * (a + 1) - 2 = 2 * a by ring]
      dsimp only [lam]; rw [h1]; field_simp [ha1_pos.ne']
    have h2 : a + 1 - 2 = a - 1 := by ring
    have h3 : a + 1 - 1 = a := by ring
    rw [hc2, h2, h3] at hP2
    simpa [mul_assoc] using hP2
  have hξ_sq : ξ ^ 2 = lam ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1)) :=
    contactCoord_sq ha hρ.le m₀ ω₀ ℏ
  have hρa_pos : 0 < ρ ^ a := Real.rpow_pos_of_pos hρ a
  have hρ2a_pos : 0 < ρ ^ (2 * a) := Real.rpow_pos_of_pos hρ (2 * a)
  have hlam1_pos : 0 < lam ^ (a + 1) := Real.rpow_pos_of_pos hlam_pos (a + 1)
  have hlam2_pos : 0 < lam ^ (2 * (a + 1)) := Real.rpow_pos_of_pos hlam_pos (2 * (a + 1))
  have h_coeff_1 :
      ((lam ^ (a + 1) / Real.sqrt (a + 1)) * (a + 1) * a * ρ ^ (a - 1)) +
        (1 - 2 * a) * (1 / ρ) *
          ((lam ^ (a + 1) / Real.sqrt (a + 1)) * (a + 1) * ρ ^ a) =
      (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * ((1 - a) / ((a + 1) * ξ)) := by
    have hρa1 : ρ ^ (a - 1) = ρ ^ a / ρ := by
      rw [show a - 1 = a + (-1) by ring, Real.rpow_add hρ, Real.rpow_neg_one, div_eq_mul_inv]
    have hlam2 : lam ^ (2 * a + 2) = lam ^ (a + 1) * lam ^ (a + 1) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have hρ2a : ρ ^ (2 * a) = ρ ^ a * ρ ^ a := by rw [← Real.rpow_add hρ]; congr 1; ring
    have hξ_eq : ξ = lam ^ (a + 1) / Real.sqrt (a + 1) * (ρ ^ a * ρ) := by
      dsimp only [ξ]; rw [contactCoord_def, Real.rpow_add hρ, Real.rpow_one]
    rw [hρa1, hlam2, hρ2a, hξ_eq]
    field_simp [hlam1_pos.ne', hs_pos.ne', ha1_pos.ne', hρ.ne', hρa_pos.ne']
    rw [Real.sq_sqrt ha1_pos.le]; ring
  have h_energy :
      (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * (κ_sq * lam ^ (-2 : ℝ) / (a + 1)) =
        κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) := by
    have hlam_e : lam ^ (2 * a + 2) * lam ^ (-2 : ℝ) = lam ^ (2 * a) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    calc (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * (κ_sq * lam ^ (-2 : ℝ) / (a + 1))
        = κ_sq * (lam ^ (2 * a + 2) * lam ^ (-2 : ℝ)) * ρ ^ (2 * a) *
            ((a + 1) / (a + 1)) := by ring
      _ = κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) := by
          rw [hlam_e, div_self ha1_pos.ne', mul_one]
  have h_pot :
      (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * ξ ^ 2 =
        lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) := by
    rw [hξ_sq]
    have hlam4 : lam ^ (2 * a + 2) * lam ^ (2 * (a + 1)) = lam ^ (4 * a + 4) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have hρ4 : ρ ^ (2 * a) * ρ ^ (2 * (a + 1)) = ρ ^ (4 * a + 2) := by
      rw [← Real.rpow_add hρ]; congr 1; ring
    calc (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
          (lam ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1)))
        = (lam ^ (2 * a + 2) * lam ^ (2 * (a + 1))) * (ρ ^ (2 * a) * ρ ^ (2 * (a + 1))) *
            ((a + 1) / (a + 1)) := by ring
      _ = lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) := by
          rw [hlam4, hρ4, div_self ha1_pos.ne', mul_one]
  have h_cent :
      (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
        (((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ((a + 1) ^ 2 * ξ ^ 2)) =
        ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2 := by
    have hρ2 : ρ ^ (2 * (a + 1)) = ρ ^ (2 * a) * ρ ^ 2 := by
      rw [show 2 * (a + 1) = 2 * a + (2 : ℕ) by ring, Real.rpow_add hρ, Real.rpow_natCast]
    have h2a2 : lam ^ (2 * a + 2) = lam ^ (2 * (a + 1)) := by ring_nf
    rw [hξ_sq, hρ2, h2a2]
    field_simp [ha1_pos.ne', hρ.ne', hρ2a_pos.ne', hlam2_pos.ne']
  change deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
      (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) - lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
        ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * Ptilde ξ = _
  rw [hP1', hP2']
  calc (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * deriv (deriv Ptilde) ξ +
        ((lam ^ (a + 1) / Real.sqrt (a + 1)) * (a + 1) * a * ρ ^ (a - 1)) * deriv Ptilde ξ +
        (1 - 2 * a) * (1 / ρ) *
          (((lam ^ (a + 1) / Real.sqrt (a + 1)) * (a + 1) * ρ ^ a) * deriv Ptilde ξ) +
        (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) - lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * Ptilde ξ
      = (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * deriv (deriv Ptilde) ξ +
          (((lam ^ (a + 1) / Real.sqrt (a + 1)) * (a + 1) * a * ρ ^ (a - 1)) +
            (1 - 2 * a) * (1 / ρ) *
              ((lam ^ (a + 1) / Real.sqrt (a + 1)) * (a + 1) * ρ ^ a)) * deriv Ptilde ξ +
          (κ_sq * lam ^ (2 * a) * ρ ^ (2 * a) - lam ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
            ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ρ ^ 2) * Ptilde ξ := by ring
    _ = (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * deriv (deriv Ptilde) ξ +
          ((lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * ((1 - a) / ((a + 1) * ξ))) *
            deriv Ptilde ξ +
          ((lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * (κ_sq * lam ^ (-2 : ℝ) / (a + 1)) -
            (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * ξ ^ 2 -
            (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
              (((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ((a + 1) ^ 2 * ξ ^ 2))) * Ptilde ξ := by
          rw [h_coeff_1, h_energy, h_pot, h_cent]
    _ = (lam ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
          (deriv (deriv Ptilde) ξ + (1 - a) / ((a + 1) * ξ) * deriv Ptilde ξ +
            (κ_sq * lam ^ (-2 : ℝ) / (a + 1) - ξ ^ 2 -
              ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ((a + 1) ^ 2 * ξ ^ 2)) * Ptilde ξ) := by ring

/-- Compact rational form `scheq-rho-05` of the contact-transformed radial equation. -/
theorem contactCoord_radialODE_compact_eq {a κ_sq ξ : ℝ} (ha : a + 1 ≠ 0) (hξ : ξ ≠ 0)
    (m : ℤ) (Ptilde : ℝ → ℝ) :
    deriv (deriv Ptilde) ξ + (1 - a) / ((a + 1) * ξ) * deriv Ptilde ξ +
        (κ_sq / (a + 1) - ξ ^ 2 -
          ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ((a + 1) ^ 2 * ξ ^ 2)) * Ptilde ξ =
      deriv (deriv Ptilde) ξ + (1 - a) / ((a + 1) * ξ) * deriv Ptilde ξ +
        (κ_sq * (a + 1) * ξ ^ 2 - (a + 1) ^ 2 * ξ ^ 4 - (m : ℝ) ^ 2 + 3 / 4 * a ^ 2) /
          ((a + 1) ^ 2 * ξ ^ 2) * Ptilde ξ := by
  have h_coeff : κ_sq / (a + 1) - ξ ^ 2 -
      ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / ((a + 1) ^ 2 * ξ ^ 2) =
      (κ_sq * (a + 1) * ξ ^ 2 - (a + 1) ^ 2 * ξ ^ 4 - (m : ℝ) ^ 2 + 3 / 4 * a ^ 2) /
        ((a + 1) ^ 2 * ξ ^ 2) := by
    field_simp [ha, hξ]; ring
  rw [h_coeff]

end RadialContactTransformation

section BoundaryAnsatzAndAsymptotics

/-- Boundary indicial exponent `\alpha = (a + \sqrt{m^2 + a^2/4}) / (a + 1)` (`\ref{alphabeta}`).
-/
noncomputable def canonicalBoundaryExponent (a : ℝ) (m : ℤ) : ℝ :=
  (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) / (a + 1)

/-- Definitional expansion of `canonicalBoundaryExponent`. -/
theorem canonicalBoundaryExponent_def (a : ℝ) (m : ℤ) :
    canonicalBoundaryExponent a m = (a + Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)) / (a + 1) := by
  rfl

/-- Asymptotic boundary envelope `f(\xi) = \xi^\alpha e^{-\xi^2 / 2}` (`\ref{f-01}`). -/
noncomputable def canonicalBoundaryEnvelope (a : ℝ) (m : ℤ) (ξ : ℝ) : ℝ :=
  ξ ^ canonicalBoundaryExponent a m * Real.exp (-ξ ^ 2 / 2)

/-- Definitional expansion of `canonicalBoundaryEnvelope`. -/
theorem canonicalBoundaryEnvelope_def (a : ℝ) (m : ℤ) (ξ : ℝ) :
    canonicalBoundaryEnvelope a m ξ =
      ξ ^ canonicalBoundaryExponent a m * Real.exp (-ξ ^ 2 / 2) := by rfl

/-- The boundary exponent `\alpha` solves the indicial quadratic equation
`\alpha(\alpha - 1) + \frac{1 - a}{a + 1}\alpha - \frac{m^2 - 3a^2/4}{(a + 1)^2} = 0`. -/
theorem canonicalBoundaryExponent_indicial {a : ℝ} (ha : a + 1 ≠ 0) (m : ℤ) :
    let α := canonicalBoundaryExponent a m
    α * (α - 1) + (1 - a) / (a + 1) * α - ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / (a + 1) ^ 2 = 0 := by
  intro α
  dsimp only [α]
  rw [canonicalBoundaryExponent_def]
  set R := Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)
  have hsq : R ^ 2 = (m : ℝ) ^ 2 + a ^ 2 / 4 := Real.sq_sqrt (by positivity)
  field_simp [ha]
  linear_combination 4 * hsq

/-- Asymptotic decay `\lim_{\xi \to +\infty} \xi^\alpha e^{-\xi^2 / 2} = 0` (`\ref{bc-wf}` at
`\infty`). -/
theorem tendsto_canonicalBoundaryEnvelope_atTop (a : ℝ) (m : ℤ) :
    Tendsto (canonicalBoundaryEnvelope a m) atTop (𝓝 0) := by
  set α := canonicalBoundaryExponent a m
  have h_base := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α / 2) (1 / 2) (by norm_num)
  refine (h_base.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  dsimp only [Function.comp_def]
  rw [canonicalBoundaryEnvelope_def, ← Real.rpow_natCast ξ 2, ← Real.rpow_mul hξ.le]
  congr 1
  · congr 1; push_cast; ring
  · ring_nf

/-- Positivity of `\alpha` whenever `a > -1` and `m \ne 0 \vee 0 < a`. -/
theorem canonicalBoundaryExponent_pos_of_ne_or_pos {a : ℝ} (ha : -1 < a) {m : ℤ}
    (hm : m ≠ 0 ∨ 0 < a) :
    0 < canonicalBoundaryExponent a m := by
  rw [canonicalBoundaryExponent_def]
  refine div_pos ?_ (by linarith)
  rcases hm with hm0 | ha_pos
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ m ^ 2 := by nlinarith [sq_abs m, Int.one_le_abs hm0]
      exact_mod_cast h1
    rcases le_or_gt 0 a with ha_nn | ha_neg
    · have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4) :=
        Real.sqrt_pos.mpr (by positivity)
      linarith
    · have hlt : (-a) ^ 2 < (m : ℝ) ^ 2 + a ^ 2 / 4 := by nlinarith
      linarith [Real.lt_sqrt_of_sq_lt hlt]
  · linarith [Real.sqrt_nonneg ((m : ℝ) ^ 2 + a ^ 2 / 4)]

/-- Origin vanishing `\lim_{\xi \to 0^+} \xi^\alpha e^{-\xi^2 / 2} = 0` (`\ref{bc-wf}` at `0`)
whenever `a > -1` and `m \ne 0 \vee 0 < a`. -/
theorem tendsto_canonicalBoundaryEnvelope_nhdsGT_zero {a : ℝ} (ha : -1 < a) {m : ℤ}
    (hm : m ≠ 0 ∨ 0 < a) :
    Tendsto (canonicalBoundaryEnvelope a m) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ξ : ℝ ↦ ξ ^ canonicalBoundaryExponent a m) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.rpow_const_nhds_zero (canonicalBoundaryExponent_pos_of_ne_or_pos ha hm))
  have h2 : Tendsto (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfun : canonicalBoundaryEnvelope a m =
      fun ξ : ℝ ↦ ξ ^ canonicalBoundaryExponent a m * Real.exp (-ξ ^ 2 / 2) :=
    funext (canonicalBoundaryEnvelope_def a m)
  rw [hfun]
  simpa using h1.mul h2

/-- When `m = 0` and `-1 < a < 0`, `\alpha = a / (2(a + 1)) < 0`. -/
theorem canonicalBoundaryExponent_zero_neg {a : ℝ} (ha : -1 < a) (ha0 : a < 0) :
    canonicalBoundaryExponent a 0 = a / (2 * (a + 1)) ∧ canonicalBoundaryExponent a 0 < 0 := by
  have hsqrt : Real.sqrt (((0 : ℤ) : ℝ) ^ 2 + a ^ 2 / 4) = -(a / 2) := by
    rw [show ((0 : ℤ) : ℝ) ^ 2 + a ^ 2 / 4 = (a / 2) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
  have heq : canonicalBoundaryExponent a 0 = a / (2 * (a + 1)) := by
    rw [canonicalBoundaryExponent_def, hsqrt]
    have ha1 : a + 1 ≠ 0 := by linarith
    field_simp [ha1]; ring
  exact ⟨heq, heq ▸ div_neg_of_neg_of_pos ha0 (by linarith)⟩

/-- When `m = 0` and `-1 < a < 0`, `\xi^\alpha e^{-\xi^2 / 2} \to +\infty` as `\xi \to 0^+`
(while `|P_{n0}(\rho)|^2 \rho` remains integrable on `(0, \infty)` since `d > 0 > -1`). -/
theorem tendsto_canonicalBoundaryEnvelope_nhdsGT_zero_of_neg {a : ℝ} (ha : -1 < a)
    (ha0 : a < 0) :
    Tendsto (canonicalBoundaryEnvelope a 0) (𝓝[>] 0) atTop := by
  set α := canonicalBoundaryExponent a 0
  have hα_neg : α < 0 := (canonicalBoundaryExponent_zero_neg ha ha0).2
  have h_inv : Tendsto (fun ξ : ℝ ↦ ξ ^ α) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hα_neg
  have h_exp : Tendsto (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfun : canonicalBoundaryEnvelope a 0 =
      fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / 2) * ξ ^ α := by
    ext ξ; rw [canonicalBoundaryEnvelope_def, mul_comm]
  rw [hfun]
  simpa using h_exp.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) h_inv

/-- At `a = 0, m = 0`, `\alpha = 0` and the boundary envelope reduces to `e^{-\xi^2 / 2}`
taking value `1` at `\xi = 0`. -/
theorem canonicalBoundaryEnvelope_zero_zero :
    canonicalBoundaryExponent 0 0 = 0 ∧
      (∀ ξ : ℝ, canonicalBoundaryEnvelope 0 0 ξ = Real.exp (-ξ ^ 2 / 2)) ∧
      canonicalBoundaryEnvelope 0 0 0 = 1 ∧
      Tendsto (canonicalBoundaryEnvelope 0 0) (𝓝[>] 0) (𝓝 1) := by
  have hα : canonicalBoundaryExponent 0 0 = 0 := by simp [canonicalBoundaryExponent_def]
  have hfun : ∀ ξ : ℝ, canonicalBoundaryEnvelope 0 0 ξ = Real.exp (-ξ ^ 2 / 2) := fun ξ ↦ by
    simp [canonicalBoundaryEnvelope_def, hα]
  have ht : Tendsto (canonicalBoundaryEnvelope 0 0) (𝓝[>] 0) (𝓝 1) := by
    have hfun' : canonicalBoundaryEnvelope 0 0 = fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / 2) :=
      funext hfun
    rw [hfun']
    have hc : Continuous (fun ξ : ℝ ↦ Real.exp (-ξ ^ 2 / 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ⟨hα, hfun, by simp [hfun 0], ht⟩

/-- Concrete witness at `a = -3/5` (`-0.6` from Fig. 1a) and `m = 0`: `\alpha = -3/4 < 0` and
the boundary envelope diverges to `+\infty` as `\xi \to 0^+`. -/
theorem canonicalBoundaryEnvelope_neg_three_fifths :
    canonicalBoundaryExponent (-3 / 5) 0 = -3 / 4 ∧
      canonicalBoundaryExponent (-3 / 5) 0 < 0 ∧
      Tendsto (canonicalBoundaryEnvelope (-3 / 5) 0) (𝓝[>] 0) atTop := by
  have h1 := canonicalBoundaryExponent_zero_neg (a := -3 / 5) (by norm_num) (by norm_num)
  have hval : (-3 / 5 : ℝ) / (2 * (-3 / 5 + 1)) = -3 / 4 := by norm_num
  exact ⟨h1.1.trans hval, h1.2,
    tendsto_canonicalBoundaryEnvelope_nhdsGT_zero_of_neg (by norm_num) (by norm_num)⟩

/-- Product rule (`\ref{scheq-rho-06}`) for `f(\xi) \Pi(\xi)`. -/
theorem productRule_contactODE {f Q : ℝ → ℝ} {ξ : ℝ} (hf : ContDiffAt ℝ 2 f ξ)
    (hQ : ContDiffAt ℝ 2 Q ξ) (c1 c0 : ℝ) :
    deriv (deriv (fun t ↦ f t * Q t)) ξ + c1 * deriv (fun t ↦ f t * Q t) ξ +
        c0 * (f ξ * Q ξ) =
      f ξ * deriv (deriv Q) ξ + (2 * deriv f ξ + c1 * f ξ) * deriv Q ξ +
        (deriv (deriv f) ξ + c1 * deriv f ξ + c0 * f ξ) * Q ξ := by
  have hf1 : HasDerivAt f (deriv f ξ) ξ := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hQ1 : HasDerivAt Q (deriv Q ξ) ξ := (hQ.differentiableAt (by norm_num)).hasDerivAt
  have hd1 : deriv (fun t ↦ f t * Q t) ξ = deriv f ξ * Q ξ + f ξ * deriv Q ξ :=
    (hf1.fun_mul hQ1).deriv
  have hev : (fun t ↦ deriv (fun s ↦ f s * Q s) t) =ᶠ[𝓝 ξ]
      (fun t ↦ deriv f t * Q t + f t * deriv Q t) := by
    filter_upwards [hf.eventually (by norm_num), hQ.eventually (by norm_num)] with t hft hQt
    exact ((hft.differentiableAt (by norm_num)).hasDerivAt.fun_mul
      (hQt.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun t ↦ f t * Q t)) ξ =
      (deriv (deriv f) ξ * Q ξ + deriv f ξ * deriv Q ξ) +
        (deriv f ξ * deriv Q ξ + f ξ * deriv (deriv Q) ξ) := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_deriv_of_contDiffAt_real hf).fun_mul hQ1).fun_add
      (hf1.fun_mul (hasDerivAt_deriv_of_contDiffAt_real hQ))).deriv
  rw [hd1, hd2]; ring

private lemma contDiffAt_canonicalBoundaryEnvelope (a : ℝ) (m : ℤ) {ξ : ℝ} (hξ : 0 < ξ) :
    ContDiffAt ℝ 2 (canonicalBoundaryEnvelope a m) ξ := by
  have hfun : canonicalBoundaryEnvelope a m =
      fun t : ℝ ↦ t ^ canonicalBoundaryExponent a m * Real.exp (-t ^ 2 / 2) := by
    ext t; exact canonicalBoundaryEnvelope_def a m t
  rw [hfun]
  exact (ContDiffAt.rpow_const_of_ne (p := canonicalBoundaryExponent a m) contDiffAt_id hξ.ne').mul
    ((contDiffAt_id.pow 2).neg.div_const 2).exp

private lemma deriv_canonicalBoundaryEnvelope (a : ℝ) (m : ℤ) {ξ : ℝ} (hξ : 0 < ξ) :
    let α := canonicalBoundaryExponent a m
    deriv (canonicalBoundaryEnvelope a m) ξ =
        (α * ξ⁻¹ - ξ) * canonicalBoundaryEnvelope a m ξ ∧
      deriv (deriv (canonicalBoundaryEnvelope a m)) ξ =
        (α * (α - 1) * ξ⁻¹ ^ 2 - (2 * α + 1) + ξ ^ 2) *
          canonicalBoundaryEnvelope a m ξ := by
  intro α
  have hfun : canonicalBoundaryEnvelope a m =
      fun t : ℝ ↦ t ^ α * Real.exp (-t ^ 2 / 2) := by
    ext t; exact canonicalBoundaryEnvelope_def a m t
  have hderiv_pt : ∀ {t : ℝ}, 0 < t →
      deriv (canonicalBoundaryEnvelope a m) t =
        (α * t⁻¹ - t) * canonicalBoundaryEnvelope a m t := fun {t} ht ↦ by
    rw [hfun]
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t :=
      ((hasDerivAt_pow 2 t).neg.div_const 2 |>.congr_deriv (by ring)).exp
    rw [(hp.fun_mul he).deriv, show t ^ (α - 1) = t ^ α * t⁻¹ by
      rw [show α - 1 = α + (-1) by ring, Real.rpow_add ht, Real.rpow_neg_one]]
    ring
  refine ⟨hderiv_pt hξ, ?_⟩
  have hev : deriv (canonicalBoundaryEnvelope a m) =ᶠ[𝓝 ξ]
      (fun t ↦ (α * t⁻¹ - t) * canonicalBoundaryEnvelope a m t) := by
    filter_upwards [eventually_gt_nhds hξ] with t ht; exact hderiv_pt ht
  rw [hev.deriv_eq]
  have h_coeff : HasDerivAt (fun t : ℝ ↦ α * t⁻¹ - t) (-α * ξ⁻¹ ^ 2 - 1) ξ := by
    refine ((hasDerivAt_inv hξ.ne').const_mul α |>.sub (hasDerivAt_id' ξ)).congr_deriv ?_; ring
  have h_env : HasDerivAt (canonicalBoundaryEnvelope a m)
      ((α * ξ⁻¹ - ξ) * canonicalBoundaryEnvelope a m ξ) ξ :=
    ((contDiffAt_canonicalBoundaryEnvelope a m hξ).differentiableAt
      (by norm_num)).hasDerivAt.congr_deriv (hderiv_pt hξ)
  rw [(h_coeff.fun_mul h_env).deriv]
  field_simp [hξ.ne']; ring

/-- Substituting `f(\xi) = \xi^\alpha e^{-\xi^2 / 2}` into `scheq-rho-06` yields `scheq-rho-07`. -/
theorem envelope_contactODE_eq {a κ_sq : ℝ} (ha : a + 1 ≠ 0) (m : ℤ) {Q : ℝ → ℝ}
    {ξ : ℝ} (hξ : 0 < ξ) (hQ : ContDiffAt ℝ 2 Q ξ) :
    let f := canonicalBoundaryEnvelope a m
    let c1 := (1 - a) / ((a + 1) * ξ)
    let c0 := (κ_sq * (a + 1) * ξ ^ 2 - (a + 1) ^ 2 * ξ ^ 4 - (m : ℝ) ^ 2 + 3 / 4 * a ^ 2) /
      ((a + 1) ^ 2 * ξ ^ 2)
    deriv (deriv (fun t ↦ f t * Q t)) ξ + c1 * deriv (fun t ↦ f t * Q t) ξ +
        c0 * (f ξ * Q ξ) =
      f ξ * (deriv (deriv Q) ξ +
        ((a + 1 + Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2)) / (a + 1) * ξ⁻¹ - 2 * ξ) * deriv Q ξ +
        ((κ_sq - 2 * (a + 1) - Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2)) / (a + 1)) * Q ξ) := by
  intro f c1 c0
  rw [productRule_contactODE (contDiffAt_canonicalBoundaryEnvelope a m hξ) hQ c1 c0]
  obtain ⟨hf1, hf2⟩ := deriv_canonicalBoundaryEnvelope a m hξ
  set α := canonicalBoundaryExponent a m
  set R := Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)
  have hsqrt : Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2) = 2 * R := by
    rw [show a ^ 2 + 4 * (m : ℝ) ^ 2 = 2 ^ 2 * ((m : ℝ) ^ 2 + a ^ 2 / 4) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hind := canonicalBoundaryExponent_indicial ha m
  dsimp only at hind
  change α * (α - 1) + (1 - a) / (a + 1) * α - ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / (a + 1) ^ 2 = 0
    at hind
  have hα : α = (a + R) / (a + 1) := canonicalBoundaryExponent_def a m
  have h_c1 : 2 * deriv f ξ + c1 * f ξ =
      ((a + 1 + Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2)) / (a + 1) * ξ⁻¹ - 2 * ξ) * f ξ := by
    rw [hf1, hsqrt]; dsimp only [c1]; rw [hα]; field_simp [ha, hξ.ne']; ring
  have h_c0 : deriv (deriv f) ξ + c1 * deriv f ξ + c0 * f ξ =
      ((κ_sq - 2 * (a + 1) - Real.sqrt (a ^ 2 + 4 * (m : ℝ) ^ 2)) / (a + 1)) * f ξ := by
    rw [hf1, hf2, hsqrt]
    have h_alg : (α * (α - 1) * ξ⁻¹ ^ 2 - (2 * α + 1) + ξ ^ 2) +
        c1 * (α * ξ⁻¹ - ξ) + c0 = (κ_sq - 2 * (a + 1) - 2 * R) / (a + 1) := by
      have hind' : α * (α - 1) = ((m : ℝ) ^ 2 - 3 / 4 * a ^ 2) / (a + 1) ^ 2 -
          (1 - a) / (a + 1) * α := by linarith
      dsimp only [c1, c0]; rw [hind', hα]; field_simp [ha, hξ.ne']; ring
    calc (α * (α - 1) * ξ⁻¹ ^ 2 - (2 * α + 1) + ξ ^ 2) * f ξ +
          c1 * ((α * ξ⁻¹ - ξ) * f ξ) + c0 * f ξ
        = ((α * (α - 1) * ξ⁻¹ ^ 2 - (2 * α + 1) + ξ ^ 2) +
            c1 * (α * ξ⁻¹ - ξ) + c0) * f ξ := by ring
      _ = ((κ_sq - 2 * (a + 1) - 2 * R) / (a + 1)) * f ξ := by rw [h_alg]
  rw [h_c1, h_c0]; ring

end BoundaryAnsatzAndAsymptotics

end Papers.arxiv_2605_08986
