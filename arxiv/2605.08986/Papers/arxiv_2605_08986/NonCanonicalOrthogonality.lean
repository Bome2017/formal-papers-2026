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

public import Papers.arxiv_2605_08986.CanonicalOrthogonality
public import Papers.arxiv_2605_08986.NonCanonical3DSolutions
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Radial and 2D Cartesian `L²` Orthonormality of Non-Canonical Wavefunctions

Formalization of the Section 4 radial `L²((0, \infty), \rho\,\mathrm{d}\rho)` orthonormality
and full 2D Cartesian `L²(\mathbb{R}^2)` orthonormality and even–odd sector orthogonality of the
repaired non-canonical stationary eigenstates (`arXiv:2605.08986v1`), under standard Lean axioms.

## Source correspondence

* `eij-smn-jvdj-qw-pdm-epjp-final.tex` (`arXiv:2605.08986v1`),
  Section 4 (lines 610–622): `L²` radial and 2D transverse orthonormality.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter MeasureTheory
open scoped Nat Topology Interval

section NonCanonicalOrthogonality

private noncomputable def radialScaleMap (k p ρ : ℝ) : ℝ :=
  k * ρ ^ p

private lemma radial_change_of_vars_bij {k p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    radialScaleMap k p '' Ioi (0 : ℝ) = Ioi (0 : ℝ) ∧
      InjOn (radialScaleMap k p) (Ioi (0 : ℝ)) ∧
      ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt (radialScaleMap k p) (p * k * ρ ^ (p - 1))
        (Ioi (0 : ℝ)) ρ := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [mem_image, mem_Ioi, radialScaleMap]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩; exact mul_pos hk (Real.rpow_pos_of_pos hρ p)
    · intro hx
      refine ⟨(x / k) ^ (1 / p), Real.rpow_pos_of_pos (div_pos hx hk) _, ?_⟩
      rw [← Real.rpow_mul (div_pos hx hk).le, one_div_mul_cancel hp.ne', Real.rpow_one,
        mul_div_cancel₀ _ hk.ne']
  · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    dsimp [radialScaleMap] at heq
    have hpow : ρ₁ ^ p = ρ₂ ^ p := mul_left_cancel₀ hk.ne' heq
    calc ρ₁ = (ρ₁ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (le_of_lt hρ₁), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ = (ρ₂ ^ p) ^ (1 / p) := by rw [hpow]
      _ = ρ₂ := by
          rw [← Real.rpow_mul (le_of_lt hρ₂), mul_one_div_cancel hp.ne', Real.rpow_one]
  · intro ρ hρ
    exact (((Real.hasDerivAt_rpow_const (p := p) (Or.inl (mem_Ioi.mp hρ).ne')).const_mul
      k).congr_deriv (by ring)).hasDerivWithinAt

private lemma radial_norm_alg (L2 A2 Ad G F ha1 : ℝ)
    (h1 : ha1 ≠ 0) (h2 : L2 ≠ 0) (h3 : Ad ≠ 0) (h4 : G ≠ 0) (h5 : F ≠ 0)
    (h6 : A2 * Ad = ha1) :
    L2 * A2 * (2 * F / G) / (2 * ha1 * (L2 / Ad)) * (G / F) = 1 := by
  calc L2 * A2 * (2 * F / G) / (2 * ha1 * (L2 / Ad)) * (G / F)
      = (A2 * Ad) / ha1 := by field_simp [h1, h2, h3, h4, h5]
    _ = 1 := by rw [h6, div_self h1]

private lemma integral_radialLaguerreFn_mul {m₀ ω ℏ a s : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hs : 0 ≤ s) (n n' : ℕ) :
    let Cn : ℕ → ℝ := fun j ↦
      (lambda0 m₀ ω ℏ) ^ (a + s + 1) * (a + 1) ^ (-(s / (2 * (a + 1)))) *
        Real.sqrt (2 * (j ! : ℝ) / Real.Gamma ((j : ℝ) + s / (a + 1) + 1))
    IntegrableOn (fun ρ ↦ radialLaguerreFn m₀ ω ℏ a (Cn n) s n ρ *
        radialLaguerreFn m₀ ω ℏ a (Cn n') s n' ρ * ρ) (Ioi (0 : ℝ)) ∧
      ∫ ρ in Ioi (0 : ℝ),
        radialLaguerreFn m₀ ω ℏ a (Cn n) s n ρ *
          radialLaguerreFn m₀ ω ℏ a (Cn n') s n' ρ * ρ =
        if n = n' then 1 else 0 := by
  intro Cn
  have ha1 : 0 < a + 1 := by linarith
  have hp : 0 < 2 * (a + 1) := by linarith
  have hlam_pos := lambda0_pos hm₀ hω hℏ
  set k : ℝ := (lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1)
  have hk : 0 < k := div_pos (Real.rpow_pos_of_pos hlam_pos _) ha1
  set d : ℝ := s / (a + 1)
  have hd_nn : 0 ≤ d := div_nonneg hs ha1.le
  obtain ⟨him, hinj, hderiv⟩ := radial_change_of_vars_bij hk hp
  set radMap : ℝ → ℝ := radialScaleMap k (2 * (a + 1))
  let g : ℝ → ℝ := fun x ↦
    (Polynomial.genLaguerre ℝ d n).eval x * (Polynomial.genLaguerre ℝ d n').eval x *
      (x ^ d * Real.exp (-x))
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
    have hpoly : g = fun x ↦
        ((Polynomial.genLaguerre ℝ d n) * (Polynomial.genLaguerre ℝ d n')).eval x *
          (x ^ d * Real.exp (-x)) := by ext x; simp [g, Polynomial.eval_mul]
    rw [hpoly]
    exact Polynomial.integrableOn_poly_mul_laguerreWeight (by linarith : -1 < d) _
  have h_pull_int : IntegrableOn
      (fun ρ ↦ |2 * (a + 1) * k * ρ ^ (2 * (a + 1) - 1)| • g (radMap ρ)) (Ioi (0 : ℝ)) := by
    rw [← MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv hinj g, him]
    exact hg_int
  have h_pull_val :
      ∫ ρ in Ioi (0 : ℝ), |2 * (a + 1) * k * ρ ^ (2 * (a + 1) - 1)| • g (radMap ρ) =
        if n = n' then Real.Gamma (d + n + 1) / (n ! : ℝ) else 0 := by
    rw [← MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g,
      him]
    have hint := Polynomial.integral_genLaguerre_mul (by linarith : -1 < d) n n'
    by_cases h : n = n'
    · subst h; simpa using hint
    · simpa [h] using hint
  let α_c : ℝ := Cn n * Cn n' / (2 * (a + 1) * k ^ (d + 1))
  have h_ptwise : EqOn
      (fun ρ ↦ radialLaguerreFn m₀ ω ℏ a (Cn n) s n ρ *
        radialLaguerreFn m₀ ω ℏ a (Cn n') s n' ρ * ρ)
      (fun ρ ↦ α_c * (|2 * (a + 1) * k * ρ ^ (2 * (a + 1) - 1)| • g (radMap ρ)))
      (Ioi (0 : ℝ)) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := mem_Ioi.mp hρ
    have habs : |2 * (a + 1) * k * ρ ^ (2 * (a + 1) - 1)| = 2 * (a + 1) * k * ρ ^ (2 * a + 1) := by
      rw [abs_of_pos (by positivity), show 2 * (a + 1) - 1 = 2 * a + 1 by ring]
    have hφd : (radMap ρ) ^ d = k ^ d * ρ ^ (2 * s) := by
      dsimp [radMap, radialScaleMap, d]
      rw [Real.mul_rpow hk.le (Real.rpow_pos_of_pos hρ_pos _).le, ← Real.rpow_mul hρ_pos.le]
      congr 2
      calc 2 * (a + 1) * (s / (a + 1)) = 2 * (s * ((a + 1) / (a + 1))) := by ring
        _ = 2 * s := by rw [div_self ha1.ne', mul_one]
    have hk_d1 : k * k ^ d = k ^ (d + 1) := by
      rw [add_comm d 1, Real.rpow_add hk, Real.rpow_one]
    have hρ_pow : ρ ^ (a + s) * ρ ^ (a + s) * ρ = ρ ^ (2 * a + 1) * ρ ^ (2 * s) := by
      have h1 : ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      conv_lhs => rhs; rw [h1]
      rw [← Real.rpow_add hρ_pos, ← Real.rpow_add hρ_pos]
      conv_rhs => rw [← Real.rpow_add hρ_pos]
      congr 1; ring
    have hexp : Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) *
        ρ ^ (2 * (a + 1)))) *
        Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) =
        Real.exp (-radMap ρ) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [radMap, radialScaleMap, k]
      have ha_eq : (2 : ℝ) / (2 * (a + 1)) = 1 / (a + 1) := by
        simpa using mul_div_mul_left (1 : ℝ) (a + 1) (by norm_num : (2 : ℝ) ≠ 0)
      calc -((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1))) +
            -((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))
          = -((2 : ℝ) / (2 * (a + 1)) *
              ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) := by ring
        _ = -(1 / (a + 1) * ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) := by
            rw [ha_eq]
        _ = -((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1))) := by ring
    have hden_ne : 2 * (a + 1) * k ^ (d + 1) ≠ 0 := by positivity
    dsimp only
    rw [radialLaguerreFn_def, radialLaguerreFn_def]
    dsimp only [g, α_c]
    rw [smul_eq_mul, habs, hφd]
    calc Cn n * ρ ^ (a + s) *
          Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
          (Polynomial.genLaguerre ℝ d n).eval (radMap ρ) *
          (Cn n' * ρ ^ (a + s) *
            Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
            (Polynomial.genLaguerre ℝ d n').eval (radMap ρ)) * ρ
        = Cn n * Cn n' * (ρ ^ (a + s) * ρ ^ (a + s) * ρ) *
            (Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) *
              ρ ^ (2 * (a + 1)))) *
              Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) *
                ρ ^ (2 * (a + 1))))) *
            ((Polynomial.genLaguerre ℝ d n).eval (radMap ρ) *
              (Polynomial.genLaguerre ℝ d n').eval (radMap ρ)) := by ring
      _ = Cn n * Cn n' / (2 * (a + 1) * k ^ (d + 1)) *
            (2 * (a + 1) * k * ρ ^ (2 * a + 1) *
              ((Polynomial.genLaguerre ℝ d n).eval (radMap ρ) *
                (Polynomial.genLaguerre ℝ d n').eval (radMap ρ) *
                (k ^ d * ρ ^ (2 * s) * Real.exp (-radMap ρ)))) := by
          rw [hρ_pow, hexp]
          have h_swap : 2 * (a + 1) * k * ρ ^ (2 * a + 1) *
              ((Polynomial.genLaguerre ℝ d n).eval (radMap ρ) *
                (Polynomial.genLaguerre ℝ d n').eval (radMap ρ) *
                (k ^ d * ρ ^ (2 * s) * Real.exp (-radMap ρ))) =
              2 * (a + 1) * (k * k ^ d) * (ρ ^ (2 * a + 1) * ρ ^ (2 * s)) *
                Real.exp (-radMap ρ) *
                ((Polynomial.genLaguerre ℝ d n).eval (radMap ρ) *
                  (Polynomial.genLaguerre ℝ d n').eval (radMap ρ)) := by ring
          rw [h_swap, hk_d1]; field_simp [hden_ne]
  have h_int_mul : IntegrableOn
      (fun ρ ↦ α_c * (|2 * (a + 1) * k * ρ ^ (2 * (a + 1) - 1)| • g (radMap ρ)))
      (Ioi (0 : ℝ)) :=
    Integrable.const_mul h_pull_int α_c
  refine ⟨h_int_mul.congr_fun h_ptwise.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h_ptwise, integral_const_mul, h_pull_val]
  split_ifs with h
  · subst h
    dsimp [α_c, Cn, k, d]
    have hlam_pow : ((lambda0 m₀ ω ℏ) ^ (a + s + 1)) ^ 2 =
        ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1))) ^ (s / (a + 1) + 1) := by
      rw [sq, ← Real.rpow_add hlam_pos, ← Real.rpow_mul hlam_pos.le]
      congr 1; field_simp [ha1.ne']; ring
    have ha_pow : ((a + 1) ^ (-(s / (2 * (a + 1))))) ^ 2 *
        (a + 1) ^ (s / (a + 1) + 1) = a + 1 := by
      rw [sq, ← Real.rpow_add ha1, ← Real.rpow_add ha1,
        show -(s / (2 * (a + 1))) + -(s / (2 * (a + 1))) + (s / (a + 1) + 1) = 1 by
          field_simp [ha1.ne']; ring,
        Real.rpow_one]
    have hgam_pos : 0 < Real.Gamma ((n : ℝ) + s / (a + 1) + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hrad_nn : 0 ≤ 2 * (n ! : ℝ) / Real.Gamma ((n : ℝ) + s / (a + 1) + 1) := by positivity
    rw [Real.div_rpow (Real.rpow_pos_of_pos hlam_pos _).le ha1.le, ← hlam_pow,
      show s / (a + 1) + (n : ℝ) + 1 = (n : ℝ) + s / (a + 1) + 1 by ring]
    have h_cn_sq : ((lambda0 m₀ ω ℏ) ^ (a + s + 1) * (a + 1) ^ (-(s / (2 * (a + 1)))) *
          Real.sqrt (2 * (n ! : ℝ) / Real.Gamma ((n : ℝ) + s / (a + 1) + 1))) *
        ((lambda0 m₀ ω ℏ) ^ (a + s + 1) * (a + 1) ^ (-(s / (2 * (a + 1)))) *
          Real.sqrt (2 * (n ! : ℝ) / Real.Gamma ((n : ℝ) + s / (a + 1) + 1))) =
        ((lambda0 m₀ ω ℏ) ^ (a + s + 1)) ^ 2 * ((a + 1) ^ (-(s / (2 * (a + 1))))) ^ 2 *
          (2 * (n ! : ℝ) / Real.Gamma ((n : ℝ) + s / (a + 1) + 1)) := by
      calc _ = ((lambda0 m₀ ω ℏ) ^ (a + s + 1)) ^ 2 * ((a + 1) ^ (-(s / (2 * (a + 1))))) ^ 2 *
              (Real.sqrt (2 * (n ! : ℝ) / Real.Gamma ((n : ℝ) + s / (a + 1) + 1))) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hrad_nn]
    rw [h_cn_sq]
    exact radial_norm_alg (((lambda0 m₀ ω ℏ) ^ (a + s + 1)) ^ 2)
      (((a + 1) ^ (-(s / (2 * (a + 1))))) ^ 2) ((a + 1) ^ (s / (a + 1) + 1))
      (Real.Gamma ((n : ℝ) + s / (a + 1) + 1)) (n ! : ℝ) (a + 1)
      ha1.ne' (by positivity) (by positivity) hgam_pos.ne'
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero) ha_pow
  · simp

/-- Radial `L²((0, \infty), \rho\,d\rho)` orthonormality of `nonCanonicalEvenRadialWavefn`
(`L614`). -/
theorem integral_nonCanonicalEvenRadialWavefn_mul {m₀ ω ℏ a γ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (n n' m : ℕ) :
    ∫ ρ in Ioi (0 : ℝ),
        nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m ρ *
          nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n' m ρ * ρ =
      if n = n' then 1 else 0 := by
  have h_eq : ∀ j, nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ j m =
      radialLaguerreFn m₀ ω ℏ a (nonCanonicalEvenRadNorm m₀ ω ℏ a γ j m)
        (nonCanonicalEvenRadExponent a γ m) j := fun j ↦ by
    ext r; rw [nonCanonicalEvenRadialWavefn_def, radialLaguerreFn_def]
  simp_rw [h_eq, nonCanonicalEvenRadNorm_def]
  exact (integral_radialLaguerreFn_mul hm₀ hω hℏ ha (nonCanonicalEvenRadExponent_nonneg a γ m)
    n n').2

/-- Radial `L²((0, \infty), \rho\,d\rho)` orthonormality of `nonCanonicalOddRadialWavefn`
(`L614`). -/
theorem integral_nonCanonicalOddRadialWavefn_mul {m₀ ω ℏ a γ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (n n' m : ℕ) :
    ∫ ρ in Ioi (0 : ℝ),
        nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m ρ *
          nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n' m ρ * ρ =
      if n = n' then 1 else 0 := by
  have h_eq : ∀ j, nonCanonicalOddRadialWavefn m₀ ω ℏ a γ j m =
      radialLaguerreFn m₀ ω ℏ a (nonCanonicalOddRadNorm m₀ ω ℏ a γ j m)
        (nonCanonicalOddRadExponent a γ m) j := fun j ↦ by
    ext r; rw [nonCanonicalOddRadialWavefn_def, radialLaguerreFn_def]
  simp_rw [h_eq, nonCanonicalOddRadNorm_def]
  exact (integral_radialLaguerreFn_mul hm₀ hω hℏ ha (nonCanonicalOddRadExponent_nonneg a γ m)
    n n').2

private lemma integral_polar_cart_product {ψ₁ ψ₂ : ℝ × ℝ → ℂ} {P₁ P₂ Φ₁ Φ₂ : ℝ → ℝ}
    (h_pol : ∀ {r : ℝ}, 0 < r → ∀ θ : ℝ,
      ψ₁ (r * Real.cos θ, r * Real.sin θ) = ((P₁ r * Φ₁ θ : ℝ) : ℂ) ∧
      ψ₂ (r * Real.cos θ, r * Real.sin θ) = ((P₂ r * Φ₂ θ : ℝ) : ℂ))
    (h_per : Function.Periodic (fun θ ↦ Φ₁ θ * Φ₂ θ) (2 * Real.pi)) :
    ∫ p : ℝ × ℝ, star (ψ₁ p) * ψ₂ p =
      (((∫ r in Ioi (0 : ℝ), P₁ r * P₂ r * r) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Φ₁ θ * Φ₂ θ) : ℝ) : ℂ) := by
  rw [← integral_comp_polarCoord_symm]
  have h_congr : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (star (ψ₁ (polarCoord.symm p)) * ψ₂ (polarCoord.symm p)))
      (fun p : ℝ × ℝ ↦ ((P₁ p.1 * P₂ p.1 * p.1 : ℝ) : ℂ) * ((Φ₁ p.2 * Φ₂ p.2 : ℝ) : ℂ))
      polarCoord.target := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    obtain ⟨h1, h2⟩ := h_pol hr p.2
    simp only [polarCoord_symm_apply, h1, h2, Complex.star_def, Complex.conj_ofReal,
      Complex.real_smul]
    push_cast; ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h_congr, polarCoord_target,
    Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ ↦ ((P₁ r * P₂ r * r : ℝ) : ℂ))
      (fun θ : ℝ ↦ ((Φ₁ θ * Φ₂ θ : ℝ) : ℂ))
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)]
  have h_rad : (∫ r : ℝ in Ioi (0 : ℝ), ((P₁ r * P₂ r * r : ℝ) : ℂ)) =
      ((∫ r : ℝ in Ioi (0 : ℝ), P₁ r * P₂ r * r : ℝ) : ℂ) := integral_ofReal
  have h_ang : (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, ((Φ₁ θ * Φ₂ θ : ℝ) : ℂ)) =
      ((∫ θ : ℝ in Ioo (-Real.pi) Real.pi, Φ₁ θ * Φ₂ θ : ℝ) : ℂ) := integral_ofReal
  rw [h_rad, h_ang, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h_shift := h_per.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h_shift
  rw [h_shift]; push_cast; rfl

/-- Full 2D Cartesian `L²(\mathbb{R}^2)` orthonormality of `nonCanonicalEvenWavefn2DCart`
for `1/2 < \gamma` (`L614`). -/
theorem integral_nonCanonicalEvenWavefn2DCart_mul {m₀ ω ℏ a γ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hγ : 1 / 2 < γ)
    (n n' m m' : ℕ) :
    ∫ p : ℝ × ℝ,
        star (nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m p) *
          nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n' m' p =
      if n = n' ∧ m = m' then 1 else 0 := by
  have h_per : Function.Periodic (fun θ ↦ nonCanonicalEvenAngularWavefn γ m θ *
      nonCanonicalEvenAngularWavefn γ m' θ) (2 * Real.pi) := fun θ ↦ by
    simp [nonCanonicalEvenAngularWavefn_add_two_pi]
  rw [integral_polar_cart_product (fun hr θ ↦ ⟨by
      rw [nonCanonicalEvenWavefn2DCart_polar m₀ ω ℏ a γ n m hr θ, nonCanonicalEvenWavefn2D_def],
      by rw [nonCanonicalEvenWavefn2DCart_polar m₀ ω ℏ a γ n' m' hr θ,
        nonCanonicalEvenWavefn2D_def]⟩) h_per,
    integral_nonCanonicalEvenAngularWavefn_mul hγ m m']
  by_cases hm : m = m'
  · subst hm
    simp only [↓reduceIte, and_true, mul_one]
    rw [integral_nonCanonicalEvenRadialWavefn_mul hm₀ hω hℏ ha n n' m]
    split_ifs <;> simp
  · simp [hm]

/-- Full 2D Cartesian `L²(\mathbb{R}^2)` orthonormality of `nonCanonicalOddWavefn2DCart`
for `1/2 \le \gamma` (`L614`). -/
theorem integral_nonCanonicalOddWavefn2DCart_mul {m₀ ω ℏ a γ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hγ : 1 / 2 ≤ γ)
    (n n' m m' : ℕ) :
    ∫ p : ℝ × ℝ,
        star (nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m p) *
          nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n' m' p =
      if n = n' ∧ m = m' then 1 else 0 := by
  have h_per : Function.Periodic (fun θ ↦ nonCanonicalOddAngularWavefn γ m θ *
      nonCanonicalOddAngularWavefn γ m' θ) (2 * Real.pi) := fun θ ↦ by
    simp [nonCanonicalOddAngularWavefn_add_two_pi]
  rw [integral_polar_cart_product (fun hr θ ↦ ⟨by
      rw [nonCanonicalOddWavefn2DCart_polar m₀ ω ℏ a γ n m hr θ, nonCanonicalOddWavefn2D_def],
      by rw [nonCanonicalOddWavefn2DCart_polar m₀ ω ℏ a γ n' m' hr θ,
        nonCanonicalOddWavefn2D_def]⟩) h_per,
    integral_nonCanonicalOddAngularWavefn_mul hγ m m']
  by_cases hm : m = m'
  · subst hm
    simp only [↓reduceIte, and_true, mul_one]
    rw [integral_nonCanonicalOddRadialWavefn_mul hm₀ hω hℏ ha n n' m]
    split_ifs <;> simp
  · simp [hm]

/-- Full 2D Cartesian `L²(\mathbb{R}^2)` cross-sector orthogonality between even and odd
non-canonical wavefunctions for `1/2 < \gamma` (`L614`). -/
theorem integral_nonCanonicalEvenWavefn2DCart_mul_odd {m₀ ω ℏ a γ : ℝ}
    (hγ : 1 / 2 < γ) (n n' m m' : ℕ) :
    ∫ p : ℝ × ℝ,
        star (nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m p) *
          nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n' m' p = 0 := by
  have h_per : Function.Periodic (fun θ ↦ nonCanonicalEvenAngularWavefn γ m θ *
      nonCanonicalOddAngularWavefn γ m' θ) (2 * Real.pi) := fun θ ↦ by
    simp [nonCanonicalEvenAngularWavefn_add_two_pi, nonCanonicalOddAngularWavefn_add_two_pi]
  rw [integral_polar_cart_product (fun hr θ ↦ ⟨by
      rw [nonCanonicalEvenWavefn2DCart_polar m₀ ω ℏ a γ n m hr θ, nonCanonicalEvenWavefn2D_def],
      by rw [nonCanonicalOddWavefn2DCart_polar m₀ ω ℏ a γ n' m' hr θ,
        nonCanonicalOddWavefn2D_def]⟩) h_per,
    integral_nonCanonicalEvenAngularWavefn_mul_odd hγ m m', mul_zero, Complex.ofReal_zero]

/-- Full 3D `[0, L]`-box orthonormality of non-canonical even wavefunctions (`L614`). -/
theorem integral_nonCanonicalEvenWavefn3DBox_mul {m₀ ω ℏ a γ L : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hγ : 1 / 2 < γ)
    (hL : 0 < L) (n n' m m' : ℕ) (k k' : ℤ) :
    (∫ p : ℝ × ℝ,
      star (nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m p) *
        nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n' m' p) *
      (∫ z in (0 : ℝ)..L, star (axialBoxWavefn L k z) * axialBoxWavefn L k' z) =
      if n = n' ∧ m = m' ∧ k = k' then 1 else 0 := by
  rw [integral_nonCanonicalEvenWavefn2DCart_mul hm₀ hω hℏ ha hγ n n' m m',
    integral_axialBoxWavefn_mul hL k k']
  by_cases hnm : n = n' ∧ m = m' <;> by_cases hk : k = k' <;> simp [hnm, hk]

/-- Full 3D `[0, L]`-box orthonormality of non-canonical odd wavefunctions (`L614`). -/
theorem integral_nonCanonicalOddWavefn3DBox_mul {m₀ ω ℏ a γ L : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hγ : 1 / 2 ≤ γ)
    (hL : 0 < L) (n n' m m' : ℕ) (k k' : ℤ) :
    (∫ p : ℝ × ℝ,
      star (nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m p) *
        nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n' m' p) *
      (∫ z in (0 : ℝ)..L, star (axialBoxWavefn L k z) * axialBoxWavefn L k' z) =
      if n = n' ∧ m = m' ∧ k = k' then 1 else 0 := by
  rw [integral_nonCanonicalOddWavefn2DCart_mul hm₀ hω hℏ ha hγ n n' m m',
    integral_axialBoxWavefn_mul hL k k']
  by_cases hnm : n = n' ∧ m = m' <;> by_cases hk : k = k' <;> simp [hnm, hk]

/-- Full 3D `[0, L]`-box cross-sector orthogonality between even and odd non-canonical
wavefunctions (`L614`). -/
theorem integral_nonCanonicalEvenWavefn3DBox_mul_odd {m₀ ω ℏ a γ L : ℝ}
    (hγ : 1 / 2 < γ) (n n' m m' : ℕ) (k k' : ℤ) :
    (∫ p : ℝ × ℝ,
      star (nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m p) *
        nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n' m' p) *
      (∫ z in (0 : ℝ)..L, star (axialBoxWavefn L k z) * axialBoxWavefn L k' z) = 0 := by
  rw [integral_nonCanonicalEvenWavefn2DCart_mul_odd hγ n n' m m', zero_mul]

end NonCanonicalOrthogonality

end Papers.arxiv_2605_08986
