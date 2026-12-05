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

public import Papers.arxiv_2605_08986.NonCanonicalPolar
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Non-Canonical Radial Wavefunctions and Exact Radial ODEs

Formalization of the Section 4 generalized Laguerre radial wavefunctions, exponent and
normalization identities, smoothness properties, and exact radial differential equation
verifications of `arXiv:2605.08986v1`, under standard Lean axioms.

## Source correspondence

* `eij-smn-jvdj-qw-pdm-epjp-final.tex` (`arXiv:2605.08986v1`),
  Section 4 (lines 575–605): `\label{r-even-03}`, `\label{e-odd}`.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Set Filter
open scoped Nat Topology

section NonCanonicalRadialSolutions

private lemma evenRadRadicand_eq (a γ : ℝ) (m : ℕ) :
    nonCanonicalEvenQuantumNum γ m ^ 2 + a ^ 2 / 4 - (2 * γ - 1) * a =
      ((2 * γ - 1) - a / 2) ^ 2 + 4 * (m : ℝ) * (2 * γ - 1) + 4 * (m : ℝ) ^ 2 := by
  rw [nonCanonicalEvenQuantumNum_def]; ring

private lemma oddRadRadicand_eq (a γ : ℝ) (m : ℕ) :
    nonCanonicalOddQuantumNum γ m ^ 2 + a ^ 2 / 4 + (2 * γ - 1) * a =
      ((2 * γ - 1) + a / 2) ^ 2 + 4 * ((m : ℝ) + 1) * (2 * γ - 1) + 4 * ((m : ℝ) + 1) ^ 2 := by
  rw [nonCanonicalOddQuantumNum_def]; ring

/-- Nonnegativity of `nonCanonicalEvenRadExponent` (`\ref{r-even-03}`). -/
theorem nonCanonicalEvenRadExponent_nonneg (a γ : ℝ) (m : ℕ) :
    0 ≤ nonCanonicalEvenRadExponent a γ m := by
  rw [nonCanonicalEvenRadExponent_def]; exact Real.sqrt_nonneg _

/-- Nonnegativity of `nonCanonicalOddRadExponent` (`\ref{r-odd-03}`). -/
theorem nonCanonicalOddRadExponent_nonneg (a γ : ℝ) (m : ℕ) :
    0 ≤ nonCanonicalOddRadExponent a γ m := by
  rw [nonCanonicalOddRadExponent_def]; exact Real.sqrt_nonneg _

/-- Positivity of `nonCanonicalEvenRadExponent` for `1/2 \le \gamma` whenever
`m \ne 0 \lor a \ne 2(2\gamma - 1)` (`\ref{r-even-03}`). -/
theorem nonCanonicalEvenRadExponent_pos {a γ : ℝ} (hγ : 1 / 2 ≤ γ) {m : ℕ}
    (hne : m ≠ 0 ∨ a ≠ 2 * (2 * γ - 1)) :
    0 < nonCanonicalEvenRadExponent a γ m := by
  rw [nonCanonicalEvenRadExponent_def, evenRadRadicand_eq, Real.sqrt_pos]
  have hγ_nn : 0 ≤ 2 * γ - 1 := by linarith
  have h1 : 0 ≤ ((2 * γ - 1) - a / 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 4 * (m : ℝ) * (2 * γ - 1) := by positivity
  have h3 : 0 ≤ 4 * (m : ℝ) ^ 2 := by positivity
  rcases hne with hm | ha
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm); nlinarith
  · have hsq_pos : 0 < ((2 * γ - 1) - a / 2) ^ 2 :=
      sq_pos_of_ne_zero (by intro h0; apply ha; linarith)
    linarith

/-- Unconditional positivity of `nonCanonicalOddRadExponent` for all `1/2 \le \gamma`. -/
theorem nonCanonicalOddRadExponent_pos {a γ : ℝ} (hγ : 1 / 2 ≤ γ) (m : ℕ) :
    0 < nonCanonicalOddRadExponent a γ m := by
  rw [nonCanonicalOddRadExponent_def, oddRadRadicand_eq, Real.sqrt_pos]
  have hγ_nn : 0 ≤ 2 * γ - 1 := by linarith
  have h1 : 0 ≤ ((2 * γ - 1) + a / 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 4 * ((m : ℝ) + 1) * (2 * γ - 1) := by positivity
  have h3 : 4 ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  linarith

/-- Square identity `(nonCanonicalEvenRadExponent a γ m)^2` for `1/2 \le \gamma`. -/
theorem nonCanonicalEvenRadExponent_sq {a γ : ℝ} (hγ : 1 / 2 ≤ γ) (m : ℕ) :
    nonCanonicalEvenRadExponent a γ m ^ 2 =
      nonCanonicalEvenQuantumNum γ m ^ 2 + a ^ 2 / 4 - (2 * γ - 1) * a := by
  rw [nonCanonicalEvenRadExponent_def, Real.sq_sqrt]
  rw [evenRadRadicand_eq]; have hγ_nn : 0 ≤ 2 * γ - 1 := by linarith
  positivity

/-- Square identity `(nonCanonicalOddRadExponent a γ m)^2` for `1/2 \le \gamma`. -/
theorem nonCanonicalOddRadExponent_sq {a γ : ℝ} (hγ : 1 / 2 ≤ γ) (m : ℕ) :
    nonCanonicalOddRadExponent a γ m ^ 2 =
      nonCanonicalOddQuantumNum γ m ^ 2 + a ^ 2 / 4 + (2 * γ - 1) * a := by
  rw [nonCanonicalOddRadExponent_def, Real.sq_sqrt]
  rw [oddRadRadicand_eq]; have hγ_nn : 0 ≤ 2 * γ - 1 := by linarith
  positivity

/-- Positivity of `nonCanonicalEvenRadNorm` (`\ref{c-even}`). -/
theorem nonCanonicalEvenRadNorm_pos {m₀ ω ℏ a γ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    (ha : -1 < a) (n m : ℕ) :
    0 < nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m := by
  rw [nonCanonicalEvenRadNorm_def]
  have hd : 0 ≤ nonCanonicalEvenRadExponent a γ m / (a + 1) :=
    div_nonneg (nonCanonicalEvenRadExponent_nonneg a γ m) (by linarith)
  have hgam : 0 < Real.Gamma ((n : ℝ) + nonCanonicalEvenRadExponent a γ m / (a + 1) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (lambda0_pos hm₀ hω hℏ) _)
    (Real.rpow_pos_of_pos (by linarith) _))
    (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))) hgam))

/-- Positivity of `nonCanonicalOddRadNorm` (`\ref{c-odd}`). -/
theorem nonCanonicalOddRadNorm_pos {m₀ ω ℏ a γ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ)
    (ha : -1 < a) (n m : ℕ) :
    0 < nonCanonicalOddRadNorm m₀ ω ℏ a γ n m := by
  rw [nonCanonicalOddRadNorm_def]
  have hd : 0 ≤ nonCanonicalOddRadExponent a γ m / (a + 1) :=
    div_nonneg (nonCanonicalOddRadExponent_nonneg a γ m) (by linarith)
  have hgam : 0 < Real.Gamma ((n : ℝ) + nonCanonicalOddRadExponent a γ m / (a + 1) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (lambda0_pos hm₀ hω hℏ) _)
    (Real.rpow_pos_of_pos (by linarith) _))
    (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))) hgam))

/-- Generic generalized Laguerre radial wavefunction `C \rho^{a+s} e^{-\xi(\rho)^2/2}
L_n^{(s/(a+1))}(\xi(\rho)^2)` shared between the even and odd non-canonical sectors. -/
noncomputable def radialLaguerreFn (m₀ ω ℏ a C s : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  C * ρ ^ (a + s) *
    Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
    (Polynomial.genLaguerre ℝ (s / (a + 1)) n).eval
      ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1)))

/-- Definitional expansion of `radialLaguerreFn`. -/
theorem radialLaguerreFn_def (m₀ ω ℏ a C s : ℝ) (n : ℕ) (ρ : ℝ) :
    radialLaguerreFn m₀ ω ℏ a C s n ρ =
      C * ρ ^ (a + s) *
        Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
        (Polynomial.genLaguerre ℝ (s / (a + 1)) n).eval
          ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1))) := by rfl

/-- `C^2` smoothness of `t ↦ p.eval t` for any real polynomial `p`. -/
theorem contDiffAt_polynomial_eval (p : Polynomial ℝ) (x : ℝ) :
    ContDiffAt ℝ 2 (fun t ↦ p.eval t) x := by
  have heq : (fun t ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i := by
    ext t; exact p.eval_eq_sum_range t
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)

/-- `C^2` smoothness of `radialLaguerreFn` on positive radii `\rho > 0`. -/
theorem contDiffAt_radialLaguerreFn (m₀ ω ℏ a C s : ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 (radialLaguerreFn m₀ ω ℏ a C s n) ρ := by
  have hfun : radialLaguerreFn m₀ ω ℏ a C s n = fun r : ℝ ↦
      C * r ^ (a + s) *
        Real.exp (-((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * r ^ (2 * (a + 1)))) *
        (Polynomial.genLaguerre ℝ (s / (a + 1)) n).eval
          ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1) * r ^ (2 * (a + 1))) := by
    ext r; exact radialLaguerreFn_def m₀ ω ℏ a C s n r
  rw [hfun]
  have hpow2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (2 * (a + 1))) ρ :=
    contDiffAt_id.rpow_const_of_ne hρ.ne'
  exact ((contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hρ.ne')).mul
    ((contDiffAt_const.mul hpow2).neg).exp).mul
    ((contDiffAt_polynomial_eval _ _).comp ρ (contDiffAt_const.mul hpow2))

/-- Generic radial ODE satisfied by `radialLaguerreFn` for any angular separation constant
`C_ang` with `s^2 = C_ang + a^2/4`. -/
theorem radialLaguerreFn_ode {m₀ ω ℏ a C s C_ang ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hρ : 0 < ρ)
    (hs_sq : s ^ 2 = C_ang + a ^ 2 / 4) (n : ℕ) :
    let E := ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + s / (a + 1))
    deriv (deriv (radialLaguerreFn m₀ ω ℏ a C s n)) ρ +
        (1 - 2 * a) * (1 / ρ) * deriv (radialLaguerreFn m₀ ω ℏ a C s n) ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          (C_ang - 3 / 4 * a ^ 2) / ρ ^ 2) * radialLaguerreFn m₀ ω ℏ a C s n ρ = 0 := by
  intro E
  have ha1 : a + 1 ≠ 0 := by linarith
  have hlam_pos := lambda0_pos hm₀ hω hℏ
  set k : ℝ := (lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) / (a + 1)
  set d : ℝ := s / (a + 1)
  set L : Polynomial ℝ := Polynomial.genLaguerre ℝ d n
  let x : ℝ → ℝ := fun r ↦ k * r ^ (2 * (a + 1))
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u / 2) * L.eval u
  have hfn : radialLaguerreFn m₀ ω ℏ a C s n = fun r ↦ C * r ^ (a + s) * g (x r) := by
    ext r; rw [radialLaguerreFn_def]; dsimp only [g, x, k, d, L]
    rw [mul_assoc (C * r ^ (a + s))]
    congr 2; exact congrArg Real.exp (by field_simp [ha1])
  have hdx : ∀ {r : ℝ}, 0 < r → HasDerivAt x (2 * (a + 1) * k * r ^ (2 * a + 1)) r := by
    intro r hr
    have hr' := (Real.hasDerivAt_rpow_const (p := 2 * (a + 1)) (Or.inl hr.ne')).const_mul k
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by ring] at hr'
    exact hr'.congr_deriv (by ring)
  have hdg : ∀ u : ℝ, HasDerivAt g (Real.exp (-u / 2) * (L.derivative.eval u -
    1 / 2 * L.eval u)) u := by
    intro u
    have he1 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) u := by
      simpa using (hasDerivAt_id' u).neg.div_const 2
    have he2 : HasDerivAt (fun t ↦ Real.exp (-t / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
      he1.exp
    exact (he2.fun_mul (L.hasDerivAt u)).congr_deriv (by ring)
  have hdg2 : HasDerivAt (deriv g)
      (Real.exp (-x ρ / 2) *
        (L.derivative.derivative.eval (x ρ) - L.derivative.eval (x ρ) + 1 / 4 * L.eval (x ρ)))
      (x ρ) := by
    have heq : deriv g = fun u ↦ Real.exp (-u / 2) * (L.derivative.eval u - 1 / 2 * L.eval u) := by
      ext u; exact (hdg u).deriv
    rw [heq]
    have he1 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) (x ρ) := by
      simpa using (hasDerivAt_id' (x ρ)).neg.div_const 2
    have he : HasDerivAt (fun t ↦ Real.exp (-t / 2)) (Real.exp (-x ρ / 2) * (-1 / 2)) (x ρ) :=
      he1.exp
    have hp : HasDerivAt (fun t ↦ L.derivative.eval t - 1 / 2 * L.eval t)
        (L.derivative.derivative.eval (x ρ) - 1 / 2 * L.derivative.eval (x ρ)) (x ρ) :=
      (L.derivative.hasDerivAt (x ρ)).sub ((L.hasDerivAt (x ρ)).const_mul _)
    exact (he.fun_mul hp).congr_deriv (by ring)
  have hd_pow_as : ∀ {r : ℝ}, 0 < r → HasDerivAt (fun t ↦ C * t ^ (a + s))
      (C * ((a + s) * r ^ (a + s - 1))) r := fun {r} hr ↦
    (Real.hasDerivAt_rpow_const (p := a + s) (Or.inl hr.ne')).const_mul C
  have hd1_ev : deriv (radialLaguerreFn m₀ ω ℏ a C s n) =ᶠ[𝓝 ρ]
      fun r ↦ C * ((a + s) * r ^ (a + s - 1)) * g (x r) +
        C * r ^ (a + s) * (deriv g (x r) * (2 * (a + 1) * k * r ^ (2 * a + 1))) := by
    filter_upwards [eventually_gt_nhds hρ] with r hr
    rw [hfn]
    have hcomp := (hdg (x r)).comp r (hdx hr)
    rw [← (hdg (x r)).deriv] at hcomp
    exact ((hd_pow_as hr).fun_mul hcomp).deriv
  have hd_t1 : HasDerivAt (fun r ↦ C * ((a + s) * r ^ (a + s - 1)) * g (x r))
      (C * ((a + s) * ((a + s - 1) * ρ ^ (a + s - 2))) * g (x ρ) +
        C * ((a + s) * ρ ^ (a + s - 1)) * (deriv g (x ρ) * (2 * (a + 1) * k * ρ ^ (2 * a + 1))))
      ρ := by
    have h1 : HasDerivAt (fun r ↦ C * ((a + s) * r ^ (a + s - 1)))
        (C * ((a + s) * ((a + s - 1) * ρ ^ (a + s - 2)))) ρ := by
      have h1' := ((Real.hasDerivAt_rpow_const (p := a + s - 1)
        (Or.inl hρ.ne')).const_mul (a + s)).const_mul C
      rwa [show a + s - 1 - 1 = a + s - 2 by ring] at h1'
    have h2 := (hdg (x ρ)).comp ρ (hdx hρ)
    rw [← (hdg (x ρ)).deriv] at h2
    exact h1.fun_mul h2
  have hd_t2 : HasDerivAt
      (fun r ↦ C * r ^ (a + s) * (deriv g (x r) * (2 * (a + 1) * k * r ^ (2 * a + 1))))
      (C * ((a + s) * ρ ^ (a + s - 1)) * (deriv g (x ρ) * (2 * (a + 1) * k * ρ ^ (2 * a + 1))) +
        C * ρ ^ (a + s) *
          (deriv (deriv g) (x ρ) * (2 * (a + 1) * k * ρ ^ (2 * a + 1)) *
              (2 * (a + 1) * k * ρ ^ (2 * a + 1)) +
            deriv g (x ρ) * (2 * (a + 1) * k * ((2 * a + 1) * ρ ^ (2 * a))))) ρ := by
    have h_dx_deriv : HasDerivAt (fun r ↦ 2 * (a + 1) * k * r ^ (2 * a + 1))
        (2 * (a + 1) * k * ((2 * a + 1) * ρ ^ (2 * a))) ρ := by
      have h' := (Real.hasDerivAt_rpow_const (p := 2 * a + 1)
        (Or.inl hρ.ne')).const_mul (2 * (a + 1) * k)
      rwa [show 2 * a + 1 - 1 = 2 * a by ring] at h'
    have hdg_x : HasDerivAt (fun r ↦ deriv g (x r))
        (deriv (deriv g) (x ρ) * (2 * (a + 1) * k * ρ ^ (2 * a + 1))) ρ := by
      have hc := hdg2.comp ρ (hdx hρ)
      rw [← hdg2.deriv] at hc
      exact hc
    exact (hd_pow_as hρ).fun_mul ((hdg_x.fun_mul h_dx_deriv).congr_deriv (by ring))
  rw [hd1_ev.deriv_eq, (hd_t1.fun_add hd_t2).deriv, hd1_ev.eq_of_nhds, hfn]
  dsimp only
  rw [(hdg (x ρ)).deriv, hdg2.deriv]
  have hρ_m1 : ρ ^ (a + s - 1) = ρ ^ (a + s) / ρ := by rw [Real.rpow_sub hρ, Real.rpow_one]
  have hρ_m2 : ρ ^ (a + s - 2) = ρ ^ (a + s) / ρ ^ 2 := by
    rw [show a + s - 2 = a + s + (-2) by ring, Real.rpow_add hρ, Real.rpow_neg hρ.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have hρ_2a1 : ρ ^ (2 * a + 1) = ρ ^ (2 * a + 2) / ρ := by
    rw [show 2 * a + 1 = (2 * a + 2) - 1 by ring, Real.rpow_sub hρ, Real.rpow_one]
  have hρ_2a : ρ ^ (2 * a) = ρ ^ (2 * a + 2) / ρ ^ 2 := by
    conv_lhs => rw [show 2 * a = (2 * a + 2) + (-2) by ring]
    rw [Real.rpow_add hρ, Real.rpow_neg hρ.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have hode := congrArg (Polynomial.eval (x ρ)) (Polynomial.genLaguerre_ode ℝ d n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hode
  have hs_d : s = (a + 1) * d := by dsimp [d]; field_simp [ha1]
  have hx_eq : k * ρ ^ (2 * a + 2) = x ρ := by
    dsimp [x]; rw [show 2 * (a + 1) = 2 * a + 2 by ring]
  have hE_eq : (2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) =
      2 * (a + 1) ^ 2 * (2 * (n : ℝ) + 1 + d) * x ρ / ρ ^ 2 := by
    have hlam_sq : m₀ * ω / ℏ = (lambda0 m₀ ω ℏ) ^ 2 := (lambda0_sq hm₀.le hω.le hℏ.le).symm
    have hlam_add : (lambda0 m₀ ω ℏ) ^ 2 * (lambda0 m₀ ω ℏ) ^ (2 * a) =
        (lambda0 m₀ ω ℏ) ^ (2 * (a + 1)) := by
      rw [← Real.rpow_natCast (lambda0 m₀ ω ℏ) 2,
        ← Real.rpow_add hlam_pos]; congr 1; push_cast; ring
    dsimp [E, d, x, k]; rw [hρ_2a, show 2 * (a + 1) = 2 * a + 2 by ring]
    calc (2 * m₀ * (ℏ * ω * (a + 1) * (2 * (n : ℝ) + 1 + s / (a + 1))) / ℏ ^ 2) *
          (lambda0 m₀ ω ℏ) ^ (2 * a) * (ρ ^ (2 * a + 2) / ρ ^ 2)
        = 2 * (m₀ * ω / ℏ) * (lambda0 m₀ ω ℏ) ^ (2 * a) * (a + 1) *
            (2 * (n : ℝ) + 1 + s / (a + 1)) * (ρ ^ (2 * a + 2) / ρ ^ 2) := by field_simp [hℏ.ne']
      _ = 2 * ((lambda0 m₀ ω ℏ) ^ 2 * (lambda0 m₀ ω ℏ) ^ (2 * a)) * (a + 1) *
            (2 * (n : ℝ) + 1 + s / (a + 1)) * (ρ ^ (2 * a + 2) / ρ ^ 2) := by rw [hlam_sq]; ring
      _ = 2 * (a + 1) ^ 2 * (2 * (n : ℝ) + 1 + s / (a + 1)) *
            ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) / (a + 1) * ρ ^ (2 * a + 2)) / ρ ^ 2 := by
          rw [hlam_add, show 2 * (a + 1) = 2 * a + 2 by ring]; field_simp [ha1]
  have hw_eq : (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) =
      (a + 1) ^ 2 * x ρ ^ 2 / ρ ^ 2 := by
    dsimp [x, k]
    have hlam_add : ((lambda0 m₀ ω ℏ) ^ (2 * (a + 1))) ^ 2 = (lambda0 m₀ ω ℏ) ^ (4 * a + 4) := by
      rw [sq, ← Real.rpow_add hlam_pos]; congr 1; ring
    have hρ_add : (ρ ^ (2 * a + 2)) ^ 2 = ρ ^ (4 * a + 2) * ρ ^ 2 := by
      rw [sq, ← Real.rpow_add hρ, ← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ]
      congr 1; push_cast; ring
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, mul_pow, div_pow,
      show (lambda0 m₀ ω ℏ ^ (2 * a + 2)) ^ 2 = (lambda0 m₀ ω ℏ) ^ (4 * a + 4) by
        rw [← show 2 * (a + 1) = 2 * a + 2 by ring, hlam_add],
      hρ_add]
    field_simp [ha1, hρ.ne']
  rw [hE_eq, hw_eq, hρ_m1, hρ_m2, hρ_2a1, hρ_2a,
    show C_ang - 3 / 4 * a ^ 2 = s ^ 2 - a ^ 2 / 4 - 3 / 4 * a ^ 2 by linear_combination -hs_sq]
  have h_alg :
      C * ((a + s) * ((a + s - 1) * (ρ ^ (a + s) / ρ ^ 2))) *
            (Real.exp (-x ρ / 2) * L.eval (x ρ)) +
          C * ((a + s) * (ρ ^ (a + s) / ρ)) *
            (Real.exp (-x ρ / 2) * (L.derivative.eval (x ρ) - 1 / 2 * L.eval (x ρ)) *
              (2 * (a + 1) * k * (ρ ^ (2 * a + 2) / ρ))) +
          (C * ((a + s) * (ρ ^ (a + s) / ρ)) *
              (Real.exp (-x ρ / 2) * (L.derivative.eval (x ρ) - 1 / 2 * L.eval (x ρ)) *
                (2 * (a + 1) * k * (ρ ^ (2 * a + 2) / ρ))) +
            C * ρ ^ (a + s) *
              (Real.exp (-x ρ / 2) *
                  (L.derivative.derivative.eval (x ρ) - L.derivative.eval (x ρ) +
                    1 / 4 * L.eval (x ρ)) *
                  (2 * (a + 1) * k * (ρ ^ (2 * a + 2) / ρ)) *
                  (2 * (a + 1) * k * (ρ ^ (2 * a + 2) / ρ)) +
                Real.exp (-x ρ / 2) * (L.derivative.eval (x ρ) - 1 / 2 * L.eval (x ρ)) *
                  (2 * (a + 1) * k * ((2 * a + 1) * (ρ ^ (2 * a + 2) / ρ ^ 2))))) +
        (1 - 2 * a) * (1 / ρ) *
          (C * ((a + s) * (ρ ^ (a + s) / ρ)) * (Real.exp (-x ρ / 2) * L.eval (x ρ)) +
            C * ρ ^ (a + s) *
              (Real.exp (-x ρ / 2) * (L.derivative.eval (x ρ) - 1 / 2 * L.eval (x ρ)) *
                (2 * (a + 1) * k * (ρ ^ (2 * a + 2) / ρ)))) +
        (2 * (a + 1) ^ 2 * (2 * (n : ℝ) + 1 + d) * x ρ / ρ ^ 2 -
            (a + 1) ^ 2 * x ρ ^ 2 / ρ ^ 2 -
            (s ^ 2 - a ^ 2 / 4 - 3 / 4 * a ^ 2) / ρ ^ 2) *
          (C * ρ ^ (a + s) * (Real.exp (-x ρ / 2) * L.eval (x ρ))) =
      (4 * (a + 1) ^ 2 * C * ρ ^ (a + s) * Real.exp (-x ρ / 2) * x ρ / ρ ^ 2) *
        (x ρ * L.derivative.derivative.eval (x ρ) + (d + 1 - x ρ) * L.derivative.eval (x ρ) +
          (n : ℝ) * L.eval (x ρ)) := by
    rw [hs_d]
    have h1 : 2 * (a + 1) * k * (ρ ^ (2 * a + 2) / ρ) = 2 * (a + 1) * x ρ / ρ := by
      rw [← hx_eq]; ring
    have h2 : 2 * (a + 1) * k * ((2 * a + 1) * (ρ ^ (2 * a + 2) / ρ ^ 2)) =
        2 * (a + 1) * (2 * a + 1) * x ρ / ρ ^ 2 := by
      rw [← hx_eq]; ring
    rw [h1, h2]
    field_simp [hρ.ne']; ring
  dsimp only [g]
  rw [h_alg, hode, mul_zero]

/-- Exact radial ODE verification for `nonCanonicalEvenRadialWavefn` (`\ref{r-even-03}`,
`\ref{scheq-16-m}`, `\ref{e-even}`). -/
theorem nonCanonicalEvenRadialWavefn_ode {m₀ ω ℏ a γ ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hγ : 1 / 2 ≤ γ) (hρ : 0 < ρ)
    (n m : ℕ) :
    let P := nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m
    let E := nonCanonicalEvenEnergy ω ℏ a γ n m
    deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          (nonCanonicalEvenQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 - (2 * γ - 1) * a) / ρ ^ 2) *
          P ρ = 0 := by
  have h_eq : nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m =
      radialLaguerreFn m₀ ω ℏ a (nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m)
        (nonCanonicalEvenRadExponent a γ m) n := by
    ext r; rw [nonCanonicalEvenRadialWavefn_def, radialLaguerreFn_def]
  have hs_sq : nonCanonicalEvenRadExponent a γ m ^ 2 =
      (nonCanonicalEvenQuantumNum γ m ^ 2 - (2 * γ - 1) * a) + a ^ 2 / 4 := by
    rw [nonCanonicalEvenRadExponent_sq hγ m]; ring
  have h := radialLaguerreFn_ode (C :=
    nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m) hm₀ hω hℏ ha hρ hs_sq n
  dsimp only at h ⊢
  rw [h_eq, nonCanonicalEvenEnergy_def]
  convert h using 4; ring

/-- Exact radial ODE verification for `nonCanonicalOddRadialWavefn` (`\ref{r-odd-03}`,
`\ref{scheq-17-m}`, `\ref{e-odd}`). -/
theorem nonCanonicalOddRadialWavefn_ode {m₀ ω ℏ a γ ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hγ : 1 / 2 ≤ γ) (hρ : 0 < ρ)
    (n m : ℕ) :
    let P := nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m
    let E := nonCanonicalOddEnergy ω ℏ a γ n m
    deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          (nonCanonicalOddQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 + (2 * γ - 1) * a) / ρ ^ 2) *
          P ρ = 0 := by
  have h_eq : nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m =
      radialLaguerreFn m₀ ω ℏ a (nonCanonicalOddRadNorm m₀ ω ℏ a γ n m)
        (nonCanonicalOddRadExponent a γ m) n := by
    ext r; rw [nonCanonicalOddRadialWavefn_def, radialLaguerreFn_def]
  have hs_sq : nonCanonicalOddRadExponent a γ m ^ 2 =
      (nonCanonicalOddQuantumNum γ m ^ 2 + (2 * γ - 1) * a) + a ^ 2 / 4 := by
    rw [nonCanonicalOddRadExponent_sq hγ m]; ring
  have h := radialLaguerreFn_ode (C :=
    nonCanonicalOddRadNorm m₀ ω ℏ a γ n m) hm₀ hω hℏ ha hρ hs_sq n
  dsimp only at h ⊢
  rw [h_eq, nonCanonicalOddEnergy_def]
  convert h using 4; ring

end NonCanonicalRadialSolutions

end Papers.arxiv_2605_08986
