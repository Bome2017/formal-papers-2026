module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Gourab Kumar Sar,
   Timoteo Carletti, "The role of asymmetric time delay and its structure in 1D swarmalators",
   arXiv:2605.11713 (v1), https://arxiv.org/abs/2605.11713. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstantDelay
public import Papers.arxiv_2605_11713.Model
public import Papers.arxiv_2605_11713.PhaseWaveStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Stability Analysis for the Cosine-Delayed Asymmetric 1D Swarmalator Model

Formalization of Appendix A (*"Another variant of asymmetric delay"*, Eqs. (A1)–(A39)) of
Tchinda Djeudjo, Sar, and Carletti (2026), *"The role of asymmetric time delay
and its structure in 1D swarmalators"* (`arXiv:2605.11713v1`), under standard Lean axioms:

1. **Asynchronous state (Section A.1, Eqs. (A3)–(A13))**: continuum linearized operators
   `cosineAsyncLinOpU`, `cosineAsyncLinOpV`, Fourier mode selection (`|m| = |n| = 1`),
   characteristic quasipolynomial `cosineAsyncCharPoly`, absence of purely imaginary Hopf roots
   (`cosineAsync_no_hopf`), zero-eigenvalue multiplicity curve $2J + 2K - \tau JK = 0$, and
   real-root instability in the first quadrant $J > 0, K > 0$.
2. **Phase wave state (Section A.2, Eqs. (A14)–(A30))**: steady-state property
   `cosinePhaseWaveState_steady`, Fréchet linearization `hasFDerivAt_cosineDelayRHS_phaseWaveState`,
   modal decomposition, mode $k = 0$ oscillatory crossings $\omega_c = \sqrt{-JK}$ and
   multiplicity curve $JK\tau^2 = 4$, and modes $k = 2, N - 2$ cubic Hopf equation and branch
   delays $\tau_{c,n}^{(2)}$.
3. **$\pi$ states (Section A.3, Eqs. (A31)–(A39))**: proof that every two-cluster $\pi$-state
   trajectory has $\omega_x = \omega_\theta = 0$ (`cosineTwoClusterTrajectory_isGlobalSol_iff`,
   absence of active $\pi$ states), Fréchet linearization around static $\pi$ states, and
   nonuniform-mode stability criterion $J > 0, K > 0$ (`cosineStaticPi_nonuniform_stable_iff`).

## Source correspondence

- Appendix A (`\label{appA}`, Eqs. (A1)–(A39)): all declarations in this module.

## Formalization Notes

- In Section A.1 Eq. (A9) ($\tau = 0$), $\Delta(\lambda) = \lambda(\lambda - (J+K)/4)$ has a
  double root at $\lambda = 0$ when $J + K = 0$ ($\Delta'(0) = 0$), so characterizing nonzero
  eigenvalues requires $J + K \neq 0$ (`cosineAsync_tau_zero_stable_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2605_11713

/-! ### 1. Asynchronous State under Cosine Delay (Section A.1) -/

section CosineAsync

/-- Linearized integro-differential operator acting on spatial perturbations $u$ around the
uniform asynchronous state under cosine-channel delay $\tau$ (Eq. (A3)). -/
noncomputable def cosineAsyncLinOpU (J : ℝ) (u_cur v_del : ℝ → ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((J : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
    ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
      (u_cur a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        v_del a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ))

/-- Definitional unfolding of `cosineAsyncLinOpU`. -/
theorem cosineAsyncLinOpU_def (J : ℝ) (u_cur v_del : ℝ → ℝ → ℂ) (a b : ℝ) :
    cosineAsyncLinOpU J u_cur v_del a b =
      ((J : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
        ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
          (u_cur a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
            v_del a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ)) := rfl

/-- Linearized integro-differential operator acting on phase perturbations $v$ around the
uniform asynchronous state under cosine-channel delay $\tau$ (Eq. (A4)). -/
noncomputable def cosineAsyncLinOpV (K : ℝ) (v_cur u_del : ℝ → ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((K : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
    ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
      (v_cur a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        u_del a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ))

/-- Definitional unfolding of `cosineAsyncLinOpV`. -/
theorem cosineAsyncLinOpV_def (K : ℝ) (v_cur u_del : ℝ → ℝ → ℂ) (a b : ℝ) :
    cosineAsyncLinOpV K v_cur u_del a b =
      ((K : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
        ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
          (v_cur a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
            u_del a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ)) := rfl

private lemma integral_exp_int_mul_I' (k : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * x)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [Complex.real_smul]
  · have hne : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne]
    have hexp : Complex.exp ((k : ℂ) * Complex.I * (2 * Real.pi : ℝ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 2; push_cast; ring
    rw [hexp]; simp

private lemma integral_exp_pm_one_comb' (m : ℤ) (c₁ c₂ : ℂ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (c₁ * Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) +
        c₂ * Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x))) =
      if m = -1 then c₁ * (2 * Real.pi : ℂ) else if m = 1 then c₂ * (2 * Real.pi : ℂ) else 0 := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_int_mul_I' (m + 1), integral_exp_int_mul_I' (m - 1)]
  by_cases hm1 : m = -1
  · subst hm1; simp
  · by_cases hm2 : m = 1
    · subst hm2; simp
    · simp [hm1, hm2, show m + 1 ≠ 0 by omega, show m - 1 ≠ 0 by omega]

private lemma exp_neg_mul_I' (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.cos θ - Complex.sin θ * Complex.I := by
  have harg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring

private lemma ofReal_cos_eq_exp' (θ : ℝ) :
    ((Real.cos θ : ℝ) : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
  rw [Complex.ofReal_cos, Complex.exp_mul_I, exp_neg_mul_I']; ring

private lemma ofReal_sin_eq_exp' (θ : ℝ) :
    ((Real.sin θ : ℝ) : ℂ) =
      (-Complex.I / 2) *
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
  rw [Complex.ofReal_sin, Complex.exp_mul_I, exp_neg_mul_I']; ring_nf; rw [Complex.I_sq]; ring

private lemma exp_mode_mul_exp_sub' (m : ℤ) (a x : ℝ) :
    Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (((x - a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-Complex.I * a) * Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_mode_mul_exp_neg_sub' (m : ℤ) (a x : ℝ) :
    Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (-(((x - a : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * a) * Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma integral_exp_mul_cos_sub' (m : ℤ) (a : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m : ℝ) * x)) * ((Real.cos (x - a) : ℝ) : ℂ)) =
      (Real.pi : ℂ) * (if |m| = 1 then 1 else 0) * Complex.exp (Complex.I * ((m : ℝ) * a)) := by
  have hrew : ∀ x : ℝ,
      Complex.exp (Complex.I * ((m : ℝ) * x)) * ((Real.cos (x - a) : ℝ) : ℂ) =
        ((1 / 2 : ℂ) * Complex.exp (-Complex.I * a)) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) +
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * a)) *
            Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x) := by
    intro x
    rw [ofReal_cos_eq_exp', ← mul_div_assoc, mul_add, add_div,
      exp_mode_mul_exp_sub' m a x, exp_mode_mul_exp_neg_sub' m a x]; ring
  simp_rw [hrew]
  rw [integral_exp_pm_one_comb']
  by_cases hm1 : m = -1
  · subst hm1
    have hexp : Complex.exp (Complex.I * (((-1 : ℤ) : ℝ) * (a : ℂ))) =
        Complex.exp (-Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
    rw [hexp]; simp [show |(-1 : ℤ)| = 1 by decide]; ring
  · by_cases hm2 : m = 1
    · subst hm2
      have hexp : Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (a : ℂ))) =
          Complex.exp (Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
      rw [hexp]; simp [show |(1 : ℤ)| = 1 by decide]; ring
    · have habs : |m| ≠ 1 := by rw [ne_eq, abs_eq zero_le_one]; push Not; exact ⟨hm2, hm1⟩
      simp [hm1, hm2, habs]

private lemma integral_exp_mul_sin_sub' (m : ℤ) (a : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m : ℝ) * x)) * ((Real.sin (x - a) : ℝ) : ℂ)) =
      (Real.pi : ℂ) * Complex.I * (m : ℂ) * (if |m| = 1 then 1 else 0) *
        Complex.exp (Complex.I * ((m : ℝ) * a)) := by
  have hrew : ∀ x : ℝ,
      Complex.exp (Complex.I * ((m : ℝ) * x)) * ((Real.sin (x - a) : ℝ) : ℂ) =
        ((-Complex.I / 2) * Complex.exp (-Complex.I * a)) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) +
          (-((-Complex.I / 2) * Complex.exp (Complex.I * a))) *
            Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x) := by
    intro x
    rw [ofReal_sin_eq_exp', mul_left_comm, mul_sub, exp_mode_mul_exp_sub' m a x,
      mul_assoc _ (Complex.exp _) (Complex.exp _), exp_mode_mul_exp_neg_sub' m a x]; ring
  simp_rw [hrew]
  rw [integral_exp_pm_one_comb']
  by_cases hm1 : m = -1
  · subst hm1
    have hexp : Complex.exp (Complex.I * (((-1 : ℤ) : ℝ) * (a : ℂ))) =
        Complex.exp (-Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
    rw [hexp]; simp [show |(-1 : ℤ)| = 1 by decide]; ring
  · by_cases hm2 : m = 1
    · subst hm2
      have hexp : Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (a : ℂ))) =
          Complex.exp (Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
      rw [hexp]; simp [show |(1 : ℤ)| = 1 by decide]; ring
    · have habs : |m| ≠ 1 := by rw [ne_eq, abs_eq zero_le_one]; push Not; exact ⟨hm2, hm1⟩
      simp [hm1, hm2, habs]

private lemma integral_torus_prod' (f g : ℝ → ℂ) :
    (∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi), f a' * g b') =
      (∫ a' in (0 : ℝ)..(2 * Real.pi), f a') * (∫ b' in (0 : ℝ)..(2 * Real.pi), g b') := by
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Fourier mode decoupling for `cosineAsyncLinOpU` (Eq. (A5)): only modes with
$(|m|, |n|) = (1, 1)$ are active. -/
theorem cosineAsyncLinOpU_torusFourierMode (J : ℝ) (m n : ℤ) (U V_del : ℂ) (a b : ℝ) :
    cosineAsyncLinOpU J (fun a' b' ↦ U * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')))
      (fun a' b' ↦ V_del * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b'))) a b =
      ((J : ℂ) / 4 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (U + ((m * n : ℤ) : ℂ) * V_del)) *
        Complex.exp (Complex.I * ((m : ℝ) * a + (n : ℝ) * b)) := by
  rw [cosineAsyncLinOpU_def]
  have hmode : ∀ x y : ℝ, Complex.exp (Complex.I * ((m : ℝ) * x + (n : ℝ) * y)) =
      Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (Complex.I * ((n : ℝ) * y)) := by
    intro x y; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsplit : ∀ a' b' : ℝ,
      U * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')) *
          ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        V_del * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')) *
          ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ) =
        (U * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ)) -
          (V_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ)) := by
    intro a' b'; rw [hmode a' b']; push_cast; ring
  simp_rw [hsplit]
  have hinner : ∀ a' : ℝ,
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        ((U * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ)) -
          (V_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ)))) =
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        (U * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ))) -
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        (V_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ))) := fun a' ↦
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_torus_prod', integral_torus_prod',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_cos_sub' m a, integral_exp_mul_cos_sub' n b,
    integral_exp_mul_sin_sub' m a, integral_exp_mul_sin_sub' n b, hmode a b]
  have hkron : (if |m| = 1 then (1 : ℂ) else 0) * (if |n| = 1 then (1 : ℂ) else 0) =
      if |m| = 1 ∧ |n| = 1 then 1 else 0 := by split_ifs <;> simp_all
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hfac :
      U * ((Real.pi : ℂ) * (if |m| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((m : ℝ) * a))) *
        ((Real.pi : ℂ) * (if |n| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((n : ℝ) * b))) -
      V_del * ((Real.pi : ℂ) * Complex.I * (m : ℂ) * (if |m| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((m : ℝ) * a))) *
        ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (if |n| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((n : ℝ) * b))) =
      (Real.pi : ℂ) ^ 2 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (U + ((m * n : ℤ) : ℂ) * V_del) *
        (Complex.exp (Complex.I * ((m : ℝ) * a)) * Complex.exp (Complex.I * ((n : ℝ) * b))) := by
    rw [← hkron]; push_cast
    linear_combination -(V_del * (Real.pi : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) *
      (if |m| = 1 then (1 : ℂ) else 0) * (if |n| = 1 then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * ((m : ℝ) * a)) * Complex.exp (Complex.I * ((n : ℝ) * b))) * hI2
  rw [hfac]; field_simp [hpi]

/-- Fourier mode decoupling for `cosineAsyncLinOpV` (Eq. (A6)). -/
theorem cosineAsyncLinOpV_torusFourierMode (K : ℝ) (m n : ℤ) (V U_del : ℂ) (a b : ℝ) :
    cosineAsyncLinOpV K (fun a' b' ↦ V * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')))
      (fun a' b' ↦ U_del * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b'))) a b =
      ((K : ℂ) / 4 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (V + ((m * n : ℤ) : ℂ) * U_del)) *
        Complex.exp (Complex.I * ((m : ℝ) * a + (n : ℝ) * b)) :=
  cosineAsyncLinOpU_torusFourierMode K m n V U_del a b

/-- Characteristic quasipolynomial
$\Delta_{\mathrm{cos}}(\lambda) = (\lambda - \frac{J}{4})(\lambda - \frac{K}{4}) -
\frac{JK}{16} e^{-2\lambda\tau}$ for the asynchronous state under cosine delay (Eq. (A7)). -/
noncomputable def cosineAsyncCharPoly (J K τ : ℝ) (z : ℂ) : ℂ :=
  (z - (J : ℂ) / 4) * (z - (K : ℂ) / 4) - ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * z * τ)

/-- Definitional unfolding of `cosineAsyncCharPoly`. -/
theorem cosineAsyncCharPoly_def (J K τ : ℝ) (z : ℂ) :
    cosineAsyncCharPoly J K τ z =
      (z - (J : ℂ) / 4) * (z - (K : ℂ) / 4) -
        ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * z * τ) := rfl

/-- Expanded form of `cosineAsyncCharPoly`. -/
theorem cosineAsyncCharPoly_eq_expanded (J K τ : ℝ) (z : ℂ) :
    cosineAsyncCharPoly J K τ z =
      z ^ 2 - ((J + K : ℝ) : ℂ) / 4 * z +
        ((J * K : ℝ) : ℂ) / 16 * (1 - Complex.exp (-2 * z * τ)) := by
  rw [cosineAsyncCharPoly_def]; push_cast; ring

/-- $\lambda = 0$ is always a root of `cosineAsyncCharPoly`. -/
@[simp] theorem cosineAsyncCharPoly_zero (J K τ : ℝ) : cosineAsyncCharPoly J K τ 0 = 0 := by
  rw [cosineAsyncCharPoly_def]; simp; ring

/-- Complex derivative $\Delta_{\mathrm{cos}}'(\lambda) = 2\lambda - \frac{J+K}{4} +
\frac{\tau JK}{8} e^{-2\lambda\tau}$ of `cosineAsyncCharPoly`. -/
noncomputable def cosineAsyncCharPolyDeriv (J K τ : ℝ) (z : ℂ) : ℂ :=
  2 * z - ((J + K : ℝ) : ℂ) / 4 + ((τ * J * K : ℝ) : ℂ) / 8 * Complex.exp (-2 * z * τ)

/-- Definitional unfolding of `cosineAsyncCharPolyDeriv`. -/
theorem cosineAsyncCharPolyDeriv_def (J K τ : ℝ) (z : ℂ) :
    cosineAsyncCharPolyDeriv J K τ z =
      2 * z - ((J + K : ℝ) : ℂ) / 4 +
        ((τ * J * K : ℝ) : ℂ) / 8 * Complex.exp (-2 * z * τ) := rfl

/-- Complex differentiability of `cosineAsyncCharPoly`. -/
theorem hasDerivAt_cosineAsyncCharPoly (J K τ : ℝ) (z : ℂ) :
    HasDerivAt (cosineAsyncCharPoly J K τ) (cosineAsyncCharPolyDeriv J K τ z) z := by
  have hfun : cosineAsyncCharPoly J K τ = fun w : ℂ ↦
      w ^ 2 - ((J + K : ℝ) : ℂ) / 4 * w + ((J * K : ℝ) : ℂ) / 16 -
        ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * w * τ) := by
    funext w; rw [cosineAsyncCharPoly_eq_expanded]; ring
  rw [hfun]
  have hd1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z :=
    (hasDerivAt_pow 2 z).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun w : ℂ ↦ ((J + K : ℝ) : ℂ) / 4 * w) (((J + K : ℝ) : ℂ) / 4) z := by
    simpa using (hasDerivAt_id z).const_mul (((J + K : ℝ) : ℂ) / 4)
  have hd3 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * w * (τ : ℂ)))
      (Complex.exp (-2 * z * (τ : ℂ)) * (-2 * (τ : ℂ))) z :=
    (Complex.hasDerivAt_exp (-2 * z * (τ : ℂ))).comp z
      ((((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const (τ : ℂ)).congr_deriv (by ring))
  exact (((hd1.sub hd2).add_const (((J * K : ℝ) : ℂ) / 16)).sub
    (hd3.const_mul (((J * K : ℝ) : ℂ) / 16))).congr_deriv
      (by rw [cosineAsyncCharPolyDeriv_def]; push_cast; ring)

/-- Zero-eigenvalue multiplicity curve $\Delta_{\mathrm{cos}}'(0) = 0 \iff 2J + 2K - \tau JK = 0$
(Eqs. (A12)–(A13)). -/
theorem cosineAsyncCharPolyDeriv_zero_eq_zero_iff (J K τ : ℝ) :
    cosineAsyncCharPolyDeriv J K τ 0 = 0 ↔ 2 * J + 2 * K - τ * J * K = 0 := by
  rw [cosineAsyncCharPolyDeriv_def]
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_sub]
  have heq : -(((J + K : ℝ) : ℂ) / 4) + ((τ * J * K : ℝ) : ℂ) / 8 =
      ((-(2 * J + 2 * K - τ * J * K) / 8 : ℝ) : ℂ) := by push_cast; ring
  change -(((J + K : ℝ) : ℂ) / 4) + ((τ * J * K : ℝ) : ℂ) / 8 = 0 ↔ _
  rw [heq, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- At $\tau = 0$, `cosineAsyncCharPoly` factors as $\lambda(\lambda - (J+K)/4)$ (Eq. (A8)). -/
@[simp] theorem cosineAsyncCharPoly_zero_delay (J K : ℝ) (z : ℂ) :
    cosineAsyncCharPoly J K 0 z = z * (z - ((J + K : ℝ) : ℂ) / 4) := by
  rw [cosineAsyncCharPoly_eq_expanded]; simp; ring

/-- Non-delayed linear stability criterion with simple neutral zero mode ($J + K \neq 0$)
(Eq. (A9)). -/
theorem cosineAsync_tau_zero_stable_iff (J K : ℝ) :
    ((∀ z : ℂ, cosineAsyncCharPoly J K 0 z = 0 → z ≠ 0 → z.re < 0) ∧
      cosineAsyncCharPolyDeriv J K 0 0 ≠ 0) ↔ J + K < 0 := by
  have hderiv : cosineAsyncCharPolyDeriv J K 0 0 = -(((J + K) / 4 : ℝ) : ℂ) := by
    rw [cosineAsyncCharPolyDeriv_def]; simp
  constructor
  · rintro ⟨hroots, hne⟩
    have hJK : J + K ≠ 0 := fun h0 ↦ hne (by simp [hderiv, h0])
    let z₀ : ℂ := ((J + K : ℝ) : ℂ) / 4
    have hroot : cosineAsyncCharPoly J K 0 z₀ = 0 := by
      rw [cosineAsyncCharPoly_zero_delay]; simp [z₀]
    have hz₀ : z₀ ≠ 0 := by
      simp only [ne_eq, z₀, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]; exact_mod_cast hJK
    have hre : z₀.re < 0 := hroots z₀ hroot hz₀
    have hre_eq : z₀.re = (J + K) / 4 := by simp [z₀]
    linarith
  · intro hlt
    have hJK : J + K ≠ 0 := ne_of_lt hlt
    refine ⟨?_, ?_⟩
    · intro z hroot hz
      rw [cosineAsyncCharPoly_zero_delay, mul_eq_zero] at hroot
      have hzeq : z = ((J + K : ℝ) : ℂ) / 4 := sub_eq_zero.mp (hroot.resolve_left hz)
      rw [hzeq]; simp only [Complex.div_ofNat, Complex.ofReal_re]; linarith
    · intro h0; rw [hderiv, neg_eq_zero, Complex.ofReal_eq_zero] at h0; linarith

/-- Real and imaginary parts of $\Delta_{\mathrm{cos}}(\iota\omega) = 0$ (Eq. (A10)):
$\omega^2 = \frac{JK}{8}\sin^2(\omega\tau)$ and
$\frac{J+K}{4}\omega = \frac{JK}{16}\sin(2\omega\tau)$. -/
theorem cosineAsyncCharPoly_I_mul_eq_zero_iff (J K τ ω : ℝ) :
    cosineAsyncCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      ω ^ 2 = J * K / 8 * Real.sin (ω * τ) ^ 2 ∧
        (J + K) / 4 * ω = J * K / 16 * Real.sin (2 * (ω * τ)) := by
  have hexp_eq :
      cosineAsyncCharPoly J K τ (Complex.I * (ω : ℂ)) =
        -((ω ^ 2 : ℝ) : ℂ) - (((J + K) / 4 : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) +
          (((J * K) / 16 : ℝ) : ℂ) -
          (((J * K) / 16 : ℝ) : ℂ) *
            ((Real.cos (2 * (ω * τ)) : ℂ) - (Real.sin (2 * (ω * τ)) : ℂ) * Complex.I) := by
    rw [cosineAsyncCharPoly_eq_expanded]
    have he2 : Complex.exp (-2 * (Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        (Real.cos (2 * (ω * τ)) : ℂ) - (Real.sin (2 * (ω * τ)) : ℂ) * Complex.I := by
      have harg : -2 * (Complex.I * (ω : ℂ)) * (τ : ℂ) =
          -(((2 * (ω * τ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, exp_neg_mul_I', Complex.ofReal_cos, Complex.ofReal_sin]
    have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
      calc (Complex.I * (ω : ℂ)) ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
        _ = -((ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hjk1 : ((J + K : ℝ) : ℂ) / 4 = (((J + K) / 4 : ℝ) : ℂ) := by push_cast; ring
    have hjk2 : ((J * K : ℝ) : ℂ) / 16 = (((J * K) / 16 : ℝ) : ℂ) := by push_cast; ring
    rw [hI2, he2, hjk1, hjk2]; ring
  have hcos2 : Real.cos (2 * (ω * τ)) = 1 - 2 * Real.sin (ω * τ) ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination 2 * Real.cos_sq_add_sin_sq (ω * τ)
  rw [Complex.ext_iff, hexp_eq]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, sub_zero, mul_one, zero_sub, zero_add,
    neg_zero]
  rw [hcos2]
  constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Absence of Hopf bifurcation for the cosine-delayed async state (Eq. (A11))**:
no purely imaginary eigenvalue $\lambda = \iota\omega$ with $\omega > 0$ exists for any
$J, K, \tau \in \mathbb{R}$. -/
theorem cosineAsync_no_hopf (J K τ ω : ℝ) (hω : 0 < ω) :
    cosineAsyncCharPoly J K τ (Complex.I * (ω : ℂ)) ≠ 0 := by
  intro hzero
  obtain ⟨hRe, hIm⟩ := (cosineAsyncCharPoly_I_mul_eq_zero_iff J K τ ω).mp hzero
  have hcos2 : Real.cos (2 * (ω * τ)) = 1 - 2 * Real.sin (ω * τ) ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination 2 * Real.cos_sq_add_sin_sq (ω * τ)
  have hJKcos : J * K * Real.cos (2 * (ω * τ)) = J * K - 16 * ω ^ 2 := by
    rw [hcos2]; linarith
  have hJKsin : J * K * Real.sin (2 * (ω * τ)) = 4 * (J + K) * ω := by linarith
  have hpyth : (J * K * Real.cos (2 * (ω * τ))) ^ 2 + (J * K * Real.sin (2 * (ω * τ))) ^ 2 =
      (J * K) ^ 2 := by
    calc (J * K * Real.cos (2 * (ω * τ))) ^ 2 + (J * K * Real.sin (2 * (ω * τ))) ^ 2
        = (J * K) ^ 2 * (Real.cos (2 * (ω * τ)) ^ 2 + Real.sin (2 * (ω * τ)) ^ 2) := by ring
      _ = (J * K) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hJKcos, hJKsin] at hpyth
  have hsum : 16 * ω ^ 2 * (16 * ω ^ 2 + J ^ 2 + K ^ 2) = 0 := by linarith
  have hpos : 0 < 16 * ω ^ 2 * (16 * ω ^ 2 + J ^ 2 + K ^ 2) := by positivity
  linarith

/-- Real-root instability beyond $2J + 2K - \tau JK = 0$ for $\tau \ge 0$ (Eq. (A13)). -/
theorem exists_pos_root_cosineAsyncCharPoly_of_pos {J K τ : ℝ} (hτ : 0 ≤ τ)
    (h : 0 < 2 * J + 2 * K - τ * J * K) :
    ∃ r : ℝ, 0 < r ∧ cosineAsyncCharPoly J K τ (r : ℂ) = 0 := by
  let f : ℝ → ℝ := fun r ↦ (r - J / 4) * (r - K / 4) - J * K / 16 * Real.exp (-2 * r * τ)
  have hf_eq : ∀ r : ℝ, ((f r : ℝ) : ℂ) = cosineAsyncCharPoly J K τ (r : ℂ) := by
    intro r; rw [cosineAsyncCharPoly_def]; simp only [f]; push_cast; ring
  have hf_zero : f 0 = 0 := by simp [f]; ring
  have hℝ_raw := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_cosineAsyncCharPoly J K τ 0).comp_ofReal
  have hderiv_val : (cosineAsyncCharPolyDeriv J K τ 0).re = -(2 * J + 2 * K - τ * J * K) / 8 := by
    rw [cosineAsyncCharPolyDeriv_def]
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_sub, Complex.add_re,
      Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    ring
  have hf_deriv : HasDerivAt f (-(2 * J + 2 * K - τ * J * K) / 8) 0 := by
    convert hℝ_raw using 1
    · funext r; simp only [Function.comp_apply, Complex.reCLM_apply]
      rw [← hf_eq r, Complex.ofReal_re]
    · exact hderiv_val.symm
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r⁻¹ * (f (0 + r) - f 0) < 0 :=
    hf_deriv.tendsto_slope_zero_right (Iio_mem_nhds (by linarith))
  obtain ⟨r₁, hr₁_pos, hr₁_slope⟩ :=
    (@Filter.Eventually.exists _ _ _ (nhdsWithin_Ioi_neBot le_rfl)
      (Filter.Eventually.and self_mem_nhdsWithin hev))
  have hr₁_neg : f r₁ < 0 := by
    rw [zero_add, hf_zero, sub_zero] at hr₁_slope
    by_contra hge; push Not at hge
    exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hr₁_pos.le) hge) hr₁_slope
  let r₂ : ℝ := max (r₁ + 1) (|J| / 4 + |K| / 4 + |J * K| / 16 + 2)
  have hr₁₂ : r₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hexp_le : Real.exp (-2 * r₂ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [lt_trans hr₁_pos hr₁₂])
  have hr₂_ge : |J| / 4 + |K| / 4 + |J * K| / 16 + 2 ≤ r₂ := le_max_right _ _
  have hf₁ : 1 + |J * K| / 16 ≤ r₂ - J / 4 := by
    have := le_abs_self J; have := abs_nonneg K; linarith
  have hf₂ : 1 ≤ r₂ - K / 4 := by
    have := le_abs_self K; have := abs_nonneg J; have := abs_nonneg (J * K); linarith
  have hprod_ge : 1 + |J * K| / 16 ≤ (r₂ - J / 4) * (r₂ - K / 4) := by
    calc 1 + |J * K| / 16 = (1 + |J * K| / 16) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hf₁ hf₂ zero_le_one (by have := abs_nonneg (J * K); linarith)
  have hexp_bound : J * K / 16 * Real.exp (-2 * r₂ * τ) ≤ |J * K| / 16 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (J * K)) (Real.exp_nonneg (-2 * r₂ * τ))
    have h2 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg (J * K))
    linarith
  have hr₂_pos_val : 0 < f r₂ := by simp only [f]; linarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc hr₁₂.le
    (by unfold f; fun_prop : ContinuousOn f (Set.Icc r₁ r₂)) ⟨hr₁_neg.le, hr₂_pos_val.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_pos hr_mem.1, by rw [← hf_eq r, hr_root, Complex.ofReal_zero]⟩

/-- In the first quadrant ($J > 0, K > 0$) with $\tau \ge 0$, a strictly positive real unstable
eigenvalue always exists even where $2J + 2K - \tau JK \le 0$ (Section A.1 concluding remark). -/
theorem exists_pos_root_cosineAsyncCharPoly_of_pos_couplings {J K τ : ℝ}
    (hJ : 0 < J) (hK : 0 < K) (hτ : 0 ≤ τ) :
    ∃ r : ℝ, 0 < r ∧ cosineAsyncCharPoly J K τ (r : ℂ) = 0 := by
  let f : ℝ → ℝ := fun r ↦ (r - J / 4) * (r - K / 4) - J * K / 16 * Real.exp (-2 * r * τ)
  have hf_eq : ∀ r : ℝ, ((f r : ℝ) : ℂ) = cosineAsyncCharPoly J K τ (r : ℂ) := by
    intro r; rw [cosineAsyncCharPoly_def]; simp only [f]; push_cast; ring
  have hr₁_pos : 0 < J / 4 := by positivity
  have hr₁_neg : f (J / 4) < 0 := by
    simp only [f, sub_self, zero_mul, zero_sub]
    have hJK : 0 < J * K := mul_pos hJ hK
    have hexp := Real.exp_pos (-2 * (J / 4) * τ)
    nlinarith
  let r₂ : ℝ := max (J / 4 + 1) (J / 4 + K / 4 + J * K / 16 + 2)
  have hr₁₂ : J / 4 < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hexp_le : Real.exp (-2 * r₂ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [lt_trans hr₁_pos hr₁₂])
  have hr₂_ge : J / 4 + K / 4 + J * K / 16 + 2 ≤ r₂ := le_max_right _ _
  have hf₁ : 1 + J * K / 16 ≤ r₂ - J / 4 := by linarith
  have hf₂ : 1 ≤ r₂ - K / 4 := by
    have := mul_pos hJ hK; linarith
  have hprod_ge : 1 + J * K / 16 ≤ (r₂ - J / 4) * (r₂ - K / 4) := by
    have hJK : 0 < J * K := mul_pos hJ hK
    calc 1 + J * K / 16 = (1 + J * K / 16) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hf₁ hf₂ zero_le_one (by linarith)
  have hexp_bound : J * K / 16 * Real.exp (-2 * r₂ * τ) ≤ J * K / 16 :=
    mul_le_of_le_one_right (by positivity) hexp_le
  have hr₂_pos_val : 0 < f r₂ := by simp only [f]; linarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc hr₁₂.le
    (by unfold f; fun_prop : ContinuousOn f (Set.Icc (J / 4) r₂)) ⟨hr₁_neg.le, hr₂_pos_val.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_pos hr_mem.1, by rw [← hf_eq r, hr_root, Complex.ofReal_zero]⟩

end CosineAsync

/-! ### 2. Phase Wave under Cosine Delay (Section A.2) -/

section CosinePhaseWave

/-- The phase wave $x_i^{(0)} = \theta_i^{(0)} = 2\pi i / N$ is a steady state of
`cosineDelayRHS N J K` for all $N$ (Eq. (A14)). -/
theorem cosinePhaseWaveState_steady (N : ℕ) (J K : ℝ) :
    cosineDelayRHS N J K (phaseWaveState N) (phaseWaveState N) = 0 := by
  have heq : cosineDelayRHS N J K (phaseWaveState N) (phaseWaveState N) =
      sineDelayZeroFreqRHS N J K (phaseWaveState N) (phaseWaveState N) := by
    ext i <;> simp [cosineDelayRHS_fst, cosineDelayRHS_snd]
  rw [heq]; exact phaseWaveState_steady N J K

/-- Linearized discrete operator around `phaseWaveState N` for `cosineDelayRHS`
(Eqs. (A15)–(A16)). -/
noncomputable def cosinePhaseWaveLinOp (N : ℕ) (J K : ℝ)
    (dcur ddel : SwarmState N) : SwarmState N :=
  (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N,
     (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i) -
      Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i)),
   fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N,
     (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i) -
      Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i)))

/-- Definitional unfolding of `cosinePhaseWaveLinOp`. -/
theorem cosinePhaseWaveLinOp_def (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    cosinePhaseWaveLinOp N J K dcur ddel =
      ((fun i : Fin N ↦ (J / (N : ℝ)) * ∑ j : Fin N,
         (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i) -
          Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i)),
        fun i : Fin N ↦ (K / (N : ℝ)) * ∑ j : Fin N,
         (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i) -
          Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i))) :
        SwarmState N) := rfl

/-- Spatial component of `cosinePhaseWaveLinOp`. -/
@[simp] theorem cosinePhaseWaveLinOp_fst (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (cosinePhaseWaveLinOp N J K dcur ddel).1 i = (J / (N : ℝ)) * ∑ j : Fin N,
      (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.1 j - dcur.1 i) -
       Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.2 j - dcur.2 i)) := rfl

/-- Phase component of `cosinePhaseWaveLinOp`. -/
@[simp] theorem cosinePhaseWaveLinOp_snd (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (cosinePhaseWaveLinOp N J K dcur ddel).2 i = (K / (N : ℝ)) * ∑ j : Fin N,
      (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (dcur.2 j - dcur.2 i) -
       Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (ddel.1 j - dcur.1 i)) := rfl

/-- Continuous linear map packaging `cosinePhaseWaveLinOp N J K`. -/
noncomputable def cosinePhaseWaveLinCLM (N : ℕ) (J K : ℝ) :
    SwarmState N × SwarmState N →L[ℝ] SwarmState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ cosinePhaseWaveLinOp N J K p.1 p.2
      map_add' := fun p q ↦ by
        ext i <;> simp only [cosinePhaseWaveLinOp_fst, cosinePhaseWaveLinOp_snd, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add] <;>
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r p ↦ by
        ext i <;> simp only [cosinePhaseWaveLinOp_fst, cosinePhaseWaveLinOp_snd, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] <;>
          refine Finset.sum_congr rfl fun j _ ↦ by ring }

private lemma hasFDerivAt_sin_mul_cos_coord' {N : ℕ}
    (L₁ L₂ : SwarmState N × SwarmState N →L[ℝ] ℝ) (x₀ : SwarmState N × SwarmState N)
    (α : ℝ) (h₁ : L₁ x₀ = α) (h₂ : L₂ x₀ = α) :
    HasFDerivAt (fun p ↦ Real.sin (L₁ p) * Real.cos (L₂ p))
      ((Real.cos α ^ 2) • L₁ - (Real.sin α ^ 2) • L₂) x₀ := by
  have hd₁ : HasFDerivAt (fun p ↦ Real.sin (L₁ p)) (Real.cos α • L₁) x₀ := by
    have h := (L₁.hasFDerivAt (x := x₀)).sin; rwa [h₁] at h
  have hd₂ : HasFDerivAt (fun p ↦ Real.cos (L₂ p)) ((-Real.sin α) • L₂) x₀ := by
    have h := (L₂.hasFDerivAt (x := x₀)).cos; rwa [h₂] at h
  refine (hd₁.mul hd₂).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [h₁, h₂, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_cosinePhaseWaveComp {N : ℕ} (c : ℝ)
    (P Q₁ Q₂ D : SwarmState N × SwarmState N →L[ℝ] (Fin N → ℝ))
    (x₀ : SwarmState N × SwarmState N)
    (hP : ∀ j : Fin N, P x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hQ₁ : ∀ j : Fin N, Q₁ x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hQ₂ : ∀ j : Fin N, Q₂ x₀ j = 2 * Real.pi * (j : ℝ) / (N : ℝ))
    (hD : ∀ (v : SwarmState N × SwarmState N) (i : Fin N),
      D v i = (c / (N : ℝ)) * ∑ j : Fin N,
        (Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (P v j - P v i) -
         Real.sin (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ)) ^ 2 * (Q₂ v j - Q₁ v i))) :
    HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦ fun i : Fin N ↦
        (c / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (P p j - P p i) * Real.cos (Q₂ p j - Q₁ p i)) D x₀ := by
  refine ((hasFDerivAt_pi (𝕜 := ℝ)
    (φ := fun (i : Fin N) (p : SwarmState N × SwarmState N) ↦
      (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (P p j - P p i) * Real.cos (Q₂ p j - Q₁ p i))
    (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp D)).mpr fun i ↦ ?_).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    hasFDerivAt_sin_mul_cos_coord'
      ((ContinuousLinearMap.proj j).comp P - (ContinuousLinearMap.proj i).comp P)
      ((ContinuousLinearMap.proj j).comp Q₂ - (ContinuousLinearMap.proj i).comp Q₁)
      x₀ (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / (N : ℝ))
      (by simp [hP j, hP i]; ring) (by simp [hQ₂ j, hQ₁ i]; ring)
  convert (hsum.const_mul (c / (N : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_) using 1
  · ext p; simp
  · simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hD]

/-- The total Fréchet derivative of `cosineDelayRHS N J K` at
`(phaseWaveState N, phaseWaveState N)` is `cosinePhaseWaveLinCLM N J K`
(Eqs. (A15)–(A16)). -/
theorem hasFDerivAt_cosineDelayRHS_phaseWaveState (N : ℕ) (J K : ℝ) :
    HasFDerivAt (fun p : SwarmState N × SwarmState N ↦ cosineDelayRHS N J K p.1 p.2)
      (cosinePhaseWaveLinCLM N J K) (phaseWaveState N, phaseWaveState N) := by
  let x₀ : SwarmState N × SwarmState N := (phaseWaveState N, phaseWaveState N)
  let fstN := ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)
  let sndN := ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)
  let fstS := ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)
  let sndS := ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)
  have hf1 := hasFDerivAt_cosinePhaseWaveComp J (fstN.comp fstS) (sndN.comp fstS) (sndN.comp sndS)
    (fstN.comp (cosinePhaseWaveLinCLM N J K)) x₀ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v i ↦ by
      change (cosinePhaseWaveLinOp N J K v.1 v.2).1 i = _; rw [cosinePhaseWaveLinOp_fst]; rfl)
  have hf2 := hasFDerivAt_cosinePhaseWaveComp K (sndN.comp fstS) (fstN.comp fstS) (fstN.comp sndS)
    (sndN.comp (cosinePhaseWaveLinCLM N J K)) x₀ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v i ↦ by
      change (cosinePhaseWaveLinOp N J K v.1 v.2).2 i = _; rw [cosinePhaseWaveLinOp_snd]; rfl)
  have hfun : (fun p : SwarmState N × SwarmState N ↦ cosineDelayRHS N J K p.1 p.2) =
      fun p ↦ (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)),
        fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i))) := by
    ext p i <;> simp [cosineDelayRHS_fst, cosineDelayRHS_snd, fstN, sndN, fstS, sndS]
  rw [hfun]; exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Characteristic quasipolynomial for mode $k = 0$ of the cosine-delayed phase wave
$\Delta_{0,\mathrm{cos}}(\lambda) = \lambda^2 - \frac{JK}{4}(1 - e^{-\lambda\tau})^2$
(Eq. (A22)). -/
noncomputable def cosinePhaseWaveModeZeroCharPoly (J K τ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - ((J * K : ℝ) : ℂ) / 4 * (1 - Complex.exp (-z * τ)) ^ 2

/-- Definitional unfolding of `cosinePhaseWaveModeZeroCharPoly`. -/
theorem cosinePhaseWaveModeZeroCharPoly_def (J K τ : ℝ) (z : ℂ) :
    cosinePhaseWaveModeZeroCharPoly J K τ z =
      z ^ 2 - ((J * K : ℝ) : ℂ) / 4 * (1 - Complex.exp (-z * τ)) ^ 2 := rfl

/-- $\lambda = 0$ is always a root of `cosinePhaseWaveModeZeroCharPoly`. -/
@[simp] theorem cosinePhaseWaveModeZeroCharPoly_zero (J K τ : ℝ) :
    cosinePhaseWaveModeZeroCharPoly J K τ 0 = 0 := by
  simp [cosinePhaseWaveModeZeroCharPoly_def]

/-- Mode $k = 0$ Hopf crossings for $JK < 0$, $\omega > 0$, and $\tau > 0$ (Eq. (A23)):
$\Delta_{0,\mathrm{cos}}(\iota\omega) = 0$ holds if and only if $\omega = \sqrt{-JK}$ and
$\tau = \frac{(2n + 1)\pi}{\sqrt{-JK}}$ for some $n \in \mathbb{N}$. -/
theorem cosinePhaseWaveModeZero_hopf_iff {J K τ ω : ℝ} (hJK : J * K < 0)
    (hω : 0 < ω) (hτ : 0 < τ) :
    cosinePhaseWaveModeZeroCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      ω = Real.sqrt (-J * K) ∧ ∃ n : ℕ, τ = (2 * (n : ℝ) + 1) * Real.pi / Real.sqrt (-J * K) := by
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = -(((ω * τ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, exp_neg_mul_I', Complex.ofReal_cos, Complex.ofReal_sin]
  have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
    calc (Complex.I * (ω : ℂ)) ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
      _ = -((ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have h1sub : (1 : ℂ) - ((Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I) =
      ((1 - Real.cos (ω * τ) : ℝ) : ℂ) + (Real.sin (ω * τ) : ℂ) * Complex.I := by
    push_cast; ring
  have hre_val : (cosinePhaseWaveModeZeroCharPoly J K τ (Complex.I * (ω : ℂ))).re =
      -ω ^ 2 - J * K / 4 * ((1 - Real.cos (ω * τ)) ^ 2 - Real.sin (ω * τ) ^ 2) := by
    rw [cosinePhaseWaveModeZeroCharPoly_def, hI2, hexp, h1sub]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.neg_re,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him_val : (cosinePhaseWaveModeZeroCharPoly J K τ (Complex.I * (ω : ℂ))).im =
      -J * K / 2 * (1 - Real.cos (ω * τ)) * Real.sin (ω * τ) := by
    rw [cosinePhaseWaveModeZeroCharPoly_def, hI2, hexp, h1sub]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_im :
      cosinePhaseWaveModeZeroCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
        -ω ^ 2 - J * K / 4 * ((1 - Real.cos (ω * τ)) ^ 2 - Real.sin (ω * τ) ^ 2) = 0 ∧
          -J * K / 2 * (1 - Real.cos (ω * τ)) * Real.sin (ω * τ) = 0 := by
    rw [Complex.ext_iff, hre_val, him_val, Complex.zero_re, Complex.zero_im]
  rw [hre_im]
  have hsqrt_pos : 0 < Real.sqrt (-J * K) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (-J * K) ^ 2 = -J * K := Real.sq_sqrt (by linarith)
  constructor
  · rintro ⟨hre, him⟩
    have hJK_ne : J * K ≠ 0 := hJK.ne
    have hprod : (1 - Real.cos (ω * τ)) * Real.sin (ω * τ) = 0 := by
      have : (J * K / 2) * ((1 - Real.cos (ω * τ)) * Real.sin (ω * τ)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity [hJK_ne])
    rcases mul_eq_zero.mp hprod with hc1 | hs0
    · have hcos1 : Real.cos (ω * τ) = 1 := by linarith
      have hsin0 : Real.sin (ω * τ) = 0 := by
        have := Real.cos_sq_add_sin_sq (ω * τ); rw [hcos1] at this
        nlinarith [sq_nonneg (Real.sin (ω * τ))]
      rw [hcos1, hsin0] at hre; norm_num at hre; nlinarith
    · have hcos_cases : Real.cos (ω * τ) = 1 ∨ Real.cos (ω * τ) = -1 := by
        have := Real.cos_sq_add_sin_sq (ω * τ); rw [hs0] at this
        have h1 : (Real.cos (ω * τ) - 1) * (Real.cos (ω * τ) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      rcases hcos_cases with hcos1 | hcos_neg1
      · rw [hcos1, hs0] at hre; norm_num at hre; nlinarith
      · rw [hcos_neg1, hs0] at hre
        have hω_sq : ω ^ 2 = -J * K := by linarith
        have hω_eq : ω = Real.sqrt (-J * K) := by
          rw [← hω_sq, Real.sqrt_sq hω.le]
        obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.mp hcos_neg1
        have hm_nonneg : 0 ≤ m := by
          by_contra hlt; push Not at hlt
          have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          have : 0 < ω * τ := mul_pos hω hτ
          nlinarith [Real.pi_pos]
        refine ⟨hω_eq, m.toNat, ?_⟩
        have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nonneg
        rw [hω_eq] at hm
        have hdiv : (Real.pi + (m : ℝ) * (2 * Real.pi)) / Real.sqrt (-J * K) = τ :=
          (div_eq_iff hsqrt_pos.ne').mpr (by linarith)
        rw [← hdiv, hm_cast]; ring
  · rintro ⟨rfl, n, rfl⟩
    have hωτ : Real.sqrt (-J * K) * ((2 * (n : ℝ) + 1) * Real.pi / Real.sqrt (-J * K)) =
        Real.pi + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [mul_div_cancel₀ _ hsqrt_pos.ne']; push_cast; ring
    rw [hωτ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_pi, Real.sin_pi]
    constructor <;> linarith

/-- Zero-root multiplicity boundary for mode $k = 0$ when $JK > 0$ (Eq. (A24)): the second
derivative $\Delta_{0,\mathrm{cos}}''(0) = 2 - \frac{1}{2}JK\tau^2$ vanishes if and only if
$JK\tau^2 = 4$, and when $JK\tau^2 > 4$ ($\tau > 0$) there exists a strictly positive real
unstable root $r > 0$. -/
theorem exists_pos_root_cosinePhaseWaveModeZero_of_gt_four {J K τ : ℝ}
    (hJK : 0 < J * K) (hτ : 0 < τ) (hgt : 4 < J * K * τ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ cosinePhaseWaveModeZeroCharPoly J K τ (r : ℂ) = 0 := by
  let f : ℝ → ℝ := fun r ↦ r ^ 2 - J * K / 4 * (1 - Real.exp (-r * τ)) ^ 2
  have hf_eq : ∀ r : ℝ, ((f r : ℝ) : ℂ) = cosinePhaseWaveModeZeroCharPoly J K τ (r : ℂ) := by
    intro r; rw [cosinePhaseWaveModeZeroCharPoly_def]; simp only [f]; push_cast; ring
  set c : ℝ := Real.sqrt (4 / (J * K * τ ^ 2))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_lt_one : c < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr hgt)
  have hc_sq : c ^ 2 = 4 / (J * K * τ ^ 2) := Real.sq_sqrt (by positivity)
  have hlim : Filter.Tendsto (fun r : ℝ ↦ (Real.exp (-r * τ) - 1) / r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-τ)) := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * τ)) (-τ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const τ).exp
    convert hd.tendsto_slope_zero_right using 1
    ext r; simp; ring
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), (Real.exp (-r * τ) - 1) / r < -c * τ :=
    hlim (Iio_mem_nhds (by nlinarith))
  obtain ⟨r₁, hr₁_pos, hr₁_ineq⟩ :=
    (@Filter.Eventually.exists _ _ _ (nhdsWithin_Ioi_neBot le_rfl)
      (Filter.Eventually.and self_mem_nhdsWithin hev))
  have h1_sub : c * r₁ * τ < 1 - Real.exp (-r₁ * τ) := by
    have hmul := (div_lt_iff₀ hr₁_pos).mp hr₁_ineq
    linarith
  have hr₁_neg : f r₁ < 0 := by
    have hsq1 : (c * r₁ * τ) ^ 2 < (1 - Real.exp (-r₁ * τ)) ^ 2 := by
      nlinarith [mul_pos (mul_pos hc_pos hr₁_pos) hτ]
    have h4 : J * K / 4 * (c * r₁ * τ) ^ 2 = r₁ ^ 2 := by
      have hJKτ_ne : J * K * τ ^ 2 ≠ 0 := by positivity
      calc J * K / 4 * (c * r₁ * τ) ^ 2
          = (J * K * τ ^ 2 * c ^ 2) / 4 * r₁ ^ 2 := by ring
        _ = (J * K * τ ^ 2 * (4 / (J * K * τ ^ 2))) / 4 * r₁ ^ 2 := by rw [hc_sq]
        _ = r₁ ^ 2 := by rw [mul_div_cancel₀ _ hJKτ_ne]; ring
    simp only [f]; nlinarith
  let r₂ : ℝ := max (r₁ + 1) (Real.sqrt (J * K) + 2)
  have hr₁₂ : r₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hexp_nonneg : 0 ≤ Real.exp (-r₂ * τ) := Real.exp_nonneg _
  have hexp_le_one : Real.exp (-r₂ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [lt_trans hr₁_pos hr₁₂])
  have hsq_le : (1 - Real.exp (-r₂ * τ)) ^ 2 ≤ 1 := by nlinarith
  have hr₂_ge : Real.sqrt (J * K) + 2 ≤ r₂ := le_max_right _ _
  have hr₂_sq : J * K < r₂ ^ 2 := by
    have hsq_JK : Real.sqrt (J * K) ^ 2 = J * K := Real.sq_sqrt hJK.le
    have hsp : 0 ≤ Real.sqrt (J * K) := Real.sqrt_nonneg _
    nlinarith
  have hr₂_pos_val : 0 < f r₂ := by simp only [f]; nlinarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc hr₁₂.le
    (by unfold f; fun_prop : ContinuousOn f (Set.Icc r₁ r₂)) ⟨hr₁_neg.le, hr₂_pos_val.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_pos hr_mem.1, by rw [← hf_eq r, hr_root, Complex.ofReal_zero]⟩

/-- Characteristic quasipolynomial for modes $k = 2$ and $k = N - 2$ of the cosine-delayed
phase wave: $(\lambda + \frac{J}{4})(\lambda + \frac{K}{4}) -
JK(\frac{1}{2} + \frac{1}{4}e^{-\lambda\tau})^2$ (Eq. (A26)). -/
noncomputable def cosinePhaseWaveMode2CharPoly (J K τ : ℝ) (z : ℂ) : ℂ :=
  (z + (J : ℂ) / 4) * (z + (K : ℂ) / 4) -
    ((J * K : ℝ) : ℂ) * (1 / 2 + Complex.exp (-z * τ) / 4) ^ 2

/-- Definitional unfolding of `cosinePhaseWaveMode2CharPoly`. -/
theorem cosinePhaseWaveMode2CharPoly_def (J K τ : ℝ) (z : ℂ) :
    cosinePhaseWaveMode2CharPoly J K τ z =
      (z + (J : ℂ) / 4) * (z + (K : ℂ) / 4) -
        ((J * K : ℝ) : ℂ) * (1 / 2 + Complex.exp (-z * τ) / 4) ^ 2 := rfl

/-- At $\tau = 0$, `cosinePhaseWaveMode2CharPoly` reduces to
$\lambda^2 + \frac{J+K}{4}\lambda - \frac{JK}{2}$ (Eq. (A27)). -/
@[simp] theorem cosinePhaseWaveMode2CharPoly_zero_delay (J K : ℝ) (z : ℂ) :
    cosinePhaseWaveMode2CharPoly J K 0 z =
      z ^ 2 + (((J + K : ℝ) / 4 : ℝ) : ℂ) * z - (((J * K : ℝ) / 2 : ℝ) : ℂ) := by
  rw [cosinePhaseWaveMode2CharPoly_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; push_cast; ring

/-- Non-delayed stability criterion for modes $k = 2, N - 2$ under cosine delay (Eq. (A28)):
$J + K > 0$ and $JK < 0$. -/
theorem cosinePhaseWaveMode2_tau_zero_stable_iff (J K : ℝ) :
    (∀ z : ℂ, cosinePhaseWaveMode2CharPoly J K 0 z = 0 → z.re < 0) ↔ 0 < J + K ∧ J * K < 0 := by
  simp only [cosinePhaseWaveMode2CharPoly_zero_delay, ← phaseWaveMode2CharPoly_zero_delay]
  exact phaseWaveMode2_tau_zero_stable_iff J K

/-- Cubic polynomial in $u_c = \omega_c^2$ governing Hopf crossings of modes $k = 2, N - 2$
under cosine delay (Eq. (A29)). -/
def cosinePhaseWaveMode2HopfCubic (J K u : ℝ) : ℝ :=
  256 * u ^ 3 + 32 * (J ^ 2 + 8 * J * K + K ^ 2) * u ^ 2 +
    (J ^ 4 + 16 * J ^ 3 * K + 66 * J ^ 2 * K ^ 2 + 16 * J * K ^ 3 + K ^ 4) * u +
    2 * J ^ 3 * K ^ 3

/-- Critical cosine $c_c = -1 + \sqrt{-8u_c / (JK)}$ for modes $k = 2, N - 2$ (Eq. (A30)). -/
noncomputable def cosinePhaseWaveMode2HopfCos (J K uc : ℝ) : ℝ :=
  -1 + Real.sqrt (-8 * uc / (J * K))

/-- Critical sine $s_c = -\frac{2(J + K)\omega_c}{JK(2 + c_c)}$ for modes $k = 2, N - 2$
(Eq. (A30)). -/
noncomputable def cosinePhaseWaveMode2HopfSin (J K ωc : ℝ) : ℝ :=
  -(2 * (J + K) * ωc) / (J * K * (2 + cosinePhaseWaveMode2HopfCos J K (ωc ^ 2)))

/-- Real and imaginary separation of $\Delta_{2,\mathrm{cos}}(\iota\omega) = 0$. -/
theorem cosinePhaseWaveMode2CharPoly_I_mul_eq_zero_iff (J K τ ω : ℝ) :
    cosinePhaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      -ω ^ 2 - J * K / 8 * (Real.cos (ω * τ) + 1) ^ 2 = 0 ∧
        (J + K) / 4 * ω + J * K / 8 * (2 + Real.cos (ω * τ)) * Real.sin (ω * τ) = 0 := by
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = -(((ω * τ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, exp_neg_mul_I', Complex.ofReal_cos, Complex.ofReal_sin]
  have hre_im :
      cosinePhaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
        -ω ^ 2 + J * K / 16 -
          J * K / 16 * ((2 + Real.cos (ω * τ)) ^ 2 - Real.sin (ω * τ) ^ 2) = 0 ∧
        (J + K) / 4 * ω +
          J * K / 8 * (2 + Real.cos (ω * τ)) * Real.sin (ω * τ) = 0 := by
    rw [Complex.ext_iff, cosinePhaseWaveMode2CharPoly_def, hexp]
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im]
    norm_num; constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hre_im]
  have hpyth : Real.sin (ω * τ) ^ 2 = 1 - Real.cos (ω * τ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ω * τ)]
  rw [hpyth]
  constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, him⟩

/-- **Hopf crossing necessity for modes $k = 2, N - 2$ (Eqs. (A29)–(A30))**: any purely
imaginary root $\lambda = \iota\omega$ ($\omega > 0$, $JK \neq 0$) requires $JK < 0$,
$u_c = \omega^2$ to be a positive root of `cosinePhaseWaveMode2HopfCubic`,
$\cos(\omega\tau) = c_c$, $\sin(\omega\tau) = s_c$, and
$\tau = (\mathrm{Arg}(c_c + \iota s_c) + 2\pi n) / \omega$ for some $n \in \mathbb{Z}$. -/
theorem cosinePhaseWaveMode2_hopf_necessary {J K τ ω : ℝ} (hJK : J * K ≠ 0) (hω : 0 < ω)
    (hzero : cosinePhaseWaveMode2CharPoly J K τ (Complex.I * (ω : ℂ)) = 0) :
    let uc := ω ^ 2
    let cc := cosinePhaseWaveMode2HopfCos J K uc
    let sc := cosinePhaseWaveMode2HopfSin J K ω
    J * K < 0 ∧
      cosinePhaseWaveMode2HopfCubic J K uc = 0 ∧
      0 < 16 * uc + J ^ 2 + 8 * J * K + K ^ 2 ∧
      Real.cos (ω * τ) = cc ∧
      Real.sin (ω * τ) = sc ∧
      ∃ n : ℤ, τ = (Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) + 2 * Real.pi * (n : ℝ)) / ω := by
  intro uc cc sc
  obtain ⟨hRe, hIm⟩ := (cosinePhaseWaveMode2CharPoly_I_mul_eq_zero_iff J K τ ω).mp hzero
  have hc1_nonneg : 0 ≤ Real.cos (ω * τ) + 1 := by linarith [Real.neg_one_le_cos (ω * τ)]
  have hc1_ne : Real.cos (ω * τ) + 1 ≠ 0 := by
    intro h0; rw [h0] at hRe; norm_num at hRe; nlinarith
  have hJK_neg : J * K < 0 := by
    have hsq_pos : 0 < (Real.cos (ω * τ) + 1) ^ 2 := sq_pos_of_ne_zero hc1_ne
    nlinarith
  have hr_sq : (Real.cos (ω * τ) + 1) ^ 2 = -8 * uc / (J * K) := by
    have h1 : (Real.cos (ω * τ) + 1) ^ 2 * (J * K) = -8 * uc := by
      dsimp only [uc]; linarith
    rw [eq_div_iff hJK, h1]
  have hcos_eq : Real.cos (ω * τ) = cc := by
    dsimp only [cc, cosinePhaseWaveMode2HopfCos]
    rw [← hr_sq, Real.sqrt_sq hc1_nonneg]; ring
  have hc2_pos : 0 < 2 + cc := by
    have : 0 ≤ Real.sqrt (-8 * uc / (J * K)) := Real.sqrt_nonneg _
    dsimp only [cc, cosinePhaseWaveMode2HopfCos]; linarith
  have hsin_eq : Real.sin (ω * τ) = sc := by
    dsimp only [sc, cosinePhaseWaveMode2HopfSin]
    change Real.sin (ω * τ) = -(2 * (J + K) * ω) / (J * K * (2 + cc))
    have h1 : Real.sin (ω * τ) * (J * K * (2 + cc)) = -(2 * (J + K) * ω) := by
      rw [← hcos_eq]; linarith
    rw [eq_div_iff (mul_ne_zero hJK hc2_pos.ne'), h1]
  have hunit : cc ^ 2 + sc ^ 2 = 1 := by
    rw [← hcos_eq, ← hsin_eq]; exact Real.cos_sq_add_sin_sq (ω * τ)
  set r : ℝ := Real.sqrt (-8 * uc / (J * K))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq' : r ^ 2 = -8 * uc / (J * K) :=
    Real.sq_sqrt (div_nonneg_iff.mpr (Or.inr ⟨by dsimp only [uc]; nlinarith, hJK_neg.le⟩))
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK; have hK : K ≠ 0 := right_ne_zero_of_mul hJK
  have hlin_r : 2 * J ^ 2 * K ^ 2 * r = 64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc := by
    have hu_clean : ((-1 + r) ^ 2 - 1) * (J ^ 2 * K ^ 2 * (1 + r) ^ 2) +
        4 * (J + K) ^ 2 * uc = 0 := by
      have hu1 := hunit
      change (-1 + r) ^ 2 + (-(2 * (J + K) * ω) / (J * K * (2 + (-1 + r)))) ^ 2 = 1 at hu1
      have h2r : 2 + (-1 + r) = 1 + r := by ring
      rw [h2r] at hu1
      field_simp [hJK, show 1 + r ≠ 0 by linarith] at hu1
      dsimp only [uc]; linarith
    have hr3 : r ^ 3 = (-8 * uc / (J * K)) * r := by
      calc r ^ 3 = r ^ 2 * r := by ring
        _ = (-8 * uc / (J * K)) * r := by rw [hr_sq']
    have hr4 : r ^ 4 = (-8 * uc / (J * K)) ^ 2 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (-8 * uc / (J * K)) ^ 2 := by rw [hr_sq']
    have hexp_poly : ((-1 + r) ^ 2 - 1) * (J ^ 2 * K ^ 2 * (1 + r) ^ 2) =
        J ^ 2 * K ^ 2 * (r ^ 4 - 3 * r ^ 2 - 2 * r) := by ring
    rw [hexp_poly, hr4, hr_sq'] at hu_clean
    field_simp [hJ, hK] at hu_clean ⊢; linarith
  have hbranch_pos : 0 < 16 * uc + J ^ 2 + 8 * J * K + K ^ 2 := by
    have huc_pos : 0 < uc := by dsimp only [uc]; positivity
    have hr_pos : 0 < r := by
      by_contra h0; push Not at h0
      have hr0 : r = 0 := le_antisymm h0 hr_nonneg
      rw [hr0] at hr_sq'; field_simp [hJK] at hr_sq'; linarith
    have hlhs_pos : 0 < 2 * J ^ 2 * K ^ 2 * r := by positivity
    nlinarith
  have hcubic : cosinePhaseWaveMode2HopfCubic J K uc = 0 := by
    have hsq_both : (2 * J ^ 2 * K ^ 2 * r) ^ 2 =
        (64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc) ^ 2 := by rw [hlin_r]
    have hlhs_sq : (2 * J ^ 2 * K ^ 2 * r) ^ 2 = -32 * J ^ 3 * K ^ 3 * uc := by
      calc (2 * J ^ 2 * K ^ 2 * r) ^ 2 = 4 * J ^ 4 * K ^ 4 * r ^ 2 := by ring
        _ = 4 * J ^ 4 * K ^ 4 * (-8 * uc / (J * K)) := by rw [hr_sq']
        _ = -32 * J ^ 3 * K ^ 3 * uc := by field_simp [hJ, hK]; ring
    rw [hlhs_sq] at hsq_both
    have huc_ne : uc ≠ 0 := by dsimp only [uc]; positivity
    have hfac : 16 * uc * cosinePhaseWaveMode2HopfCubic J K uc = 0 := by
      rw [cosinePhaseWaveMode2HopfCubic]; linarith
    exact (mul_eq_zero.mp hfac).resolve_left (by positivity)
  have hnorm : ‖(cc : ℂ) + Complex.I * (sc : ℂ)‖ = 1 := by
    have hsq : ‖(cc : ℂ) + Complex.I * (sc : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply]; linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg ((cc : ℂ) + Complex.I * (sc : ℂ))])
  have hexp_arg : (cc : ℂ) + Complex.I * (sc : ℂ) =
      Complex.exp (Complex.I * ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℝ) : ℂ)) := by
    have h0 := Complex.norm_mul_exp_arg_mul_I ((cc : ℂ) + Complex.I * (sc : ℂ))
    rw [hnorm, Complex.ofReal_one, one_mul] at h0
    calc (cc : ℂ) + Complex.I * (sc : ℂ)
        = Complex.exp ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℂ) * Complex.I) := h0.symm
      _ = Complex.exp (Complex.I * ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℝ) : ℂ)) := by
          ring_nf
  have hexp_eq : Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) : ℝ) : ℂ)) := by
    rw [← hexp_arg, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hcos_eq, hsin_eq]; ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hm_eq : Complex.I * ((ω * τ : ℝ) : ℂ) =
      Complex.I * (((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) +
        2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) := by
    rw [hm]; push_cast; ring
  have hm_real : ω * τ = Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) + 2 * Real.pi * (m : ℝ) :=
    Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hm_eq)
  exact ⟨hJK_neg, hcubic, hbranch_pos, hcos_eq, hsin_eq, m, (eq_div_iff hω.ne').mpr (by linarith)⟩

/-- **Hopf crossing sufficiency for modes $k = 2, N - 2$ (Eq. (A30))**: whenever $JK < 0$,
$\omega_c > 0$ satisfies `cosinePhaseWaveMode2HopfCubic J K (ωc ^ 2) = 0` on the positive branch
$16\omega_c^2 + J^2 + 8JK + K^2 > 0$, every delay
$\tau_{c,n}^{(2)} = (\mathrm{Arg}(c_c + \iota s_c) + 2\pi n) / \omega_c$ ($n \in \mathbb{Z}$)
gives $\Delta_{2,\mathrm{cos}}(\iota\omega_c) = 0$. -/
theorem cosinePhaseWaveMode2_hopf_branch_eq_zero {J K ωc : ℝ} (hJK : J * K < 0) (hωc : 0 < ωc)
    (hcubic : cosinePhaseWaveMode2HopfCubic J K (ωc ^ 2) = 0)
    (hbranch : 0 < 16 * ωc ^ 2 + J ^ 2 + 8 * J * K + K ^ 2) (n : ℤ) :
    let cc := cosinePhaseWaveMode2HopfCos J K (ωc ^ 2)
    let sc := cosinePhaseWaveMode2HopfSin J K ωc
    cosinePhaseWaveMode2CharPoly J K
      ((Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ)) + 2 * Real.pi * (n : ℝ)) / ωc)
      (Complex.I * (ωc : ℂ)) = 0 := by
  intro cc sc
  have hJK_ne : J * K ≠ 0 := hJK.ne
  have hJ : J ≠ 0 := left_ne_zero_of_mul hJK_ne; have hK : K ≠ 0 := right_ne_zero_of_mul hJK_ne
  set uc : ℝ := ωc ^ 2
  set r : ℝ := Real.sqrt (-8 * uc / (J * K))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = -8 * uc / (J * K) :=
    Real.sq_sqrt (div_nonneg_iff.mpr (Or.inr ⟨by dsimp only [uc]; nlinarith, hJK.le⟩))
  have hsq_eq : (2 * J ^ 2 * K ^ 2 * r) ^ 2 =
      (64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc) ^ 2 := by
    have hlhs : (2 * J ^ 2 * K ^ 2 * r) ^ 2 = -32 * J ^ 3 * K ^ 3 * uc := by
      calc (2 * J ^ 2 * K ^ 2 * r) ^ 2 = 4 * J ^ 4 * K ^ 4 * r ^ 2 := by ring
        _ = 4 * J ^ 4 * K ^ 4 * (-8 * uc / (J * K)) := by rw [hr_sq]
        _ = -32 * J ^ 3 * K ^ 3 * uc := by field_simp [hJ, hK]; ring
    rw [hlhs]
    have hfac : 16 * uc * cosinePhaseWaveMode2HopfCubic J K uc = 0 := by rw [hcubic, mul_zero]
    rw [cosinePhaseWaveMode2HopfCubic] at hfac; dsimp only [uc] at hfac ⊢; linarith
  have hlin_r : 2 * J ^ 2 * K ^ 2 * r = 64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc := by
    have h1 : 0 ≤ 2 * J ^ 2 * K ^ 2 * r := by positivity
    have h2 : 0 ≤ 64 * uc ^ 2 + 4 * (J ^ 2 + 8 * J * K + K ^ 2) * uc := by
      have hpos_br : 0 < 16 * uc + J ^ 2 + 8 * J * K + K ^ 2 := hbranch
      have hpos_uc : 0 < uc := sq_pos_of_pos hωc
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · exact heq
    · linarith
  have hc2_pos : 0 < 2 + cc := by dsimp only [cc, cosinePhaseWaveMode2HopfCos]; linarith
  have hunit : cc ^ 2 + sc ^ 2 = 1 := by
    dsimp only [cc, sc, cosinePhaseWaveMode2HopfCos, cosinePhaseWaveMode2HopfSin]
    have h2r : 2 + (-1 + r) = 1 + r := by ring
    change (-1 + r) ^ 2 + (-(2 * (J + K) * ωc) / (J * K * (2 + (-1 + r)))) ^ 2 = 1
    rw [h2r]
    have hr3 : r ^ 3 = (-8 * uc / (J * K)) * r := by
      calc r ^ 3 = r ^ 2 * r := by ring
        _ = (-8 * uc / (J * K)) * r := by rw [hr_sq]
    have hr4 : r ^ 4 = (-8 * uc / (J * K)) ^ 2 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (-8 * uc / (J * K)) ^ 2 := by rw [hr_sq]
    have hnum : ((-1 + r) ^ 2 - 1) * (J ^ 2 * K ^ 2 * (1 + r) ^ 2) + 4 * (J + K) ^ 2 * uc = 0 := by
      have hexp_poly : ((-1 + r) ^ 2 - 1) * (J ^ 2 * K ^ 2 * (1 + r) ^ 2) =
          J ^ 2 * K ^ 2 * (r ^ 4 - 3 * r ^ 2 - 2 * r) := by ring
      rw [hexp_poly, hr4, hr_sq]; field_simp [hJ, hK] at hlin_r ⊢; linarith
    field_simp [hJ, hK, show 1 + r ≠ 0 by linarith]; dsimp only [uc] at hnum; linarith
  set θ : ℝ := Complex.arg ((cc : ℂ) + Complex.I * (sc : ℂ))
  set τn : ℝ := (θ + 2 * Real.pi * (n : ℝ)) / ωc
  have hnorm : ‖(cc : ℂ) + Complex.I * (sc : ℂ)‖ = 1 := by
    have hsq : ‖(cc : ℂ) + Complex.I * (sc : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply]; linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg ((cc : ℂ) + Complex.I * (sc : ℂ))])
  have hexp_arg : (cc : ℂ) + Complex.I * (sc : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I ((cc : ℂ) + Complex.I * (sc : ℂ))
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    calc (cc : ℂ) + Complex.I * (sc : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := h.symm
      _ = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
  have hωτ : ωc * τn = θ + (n : ℝ) * (2 * Real.pi) := by
    dsimp only [τn]; rw [mul_div_cancel₀ _ hωc.ne']; ring
  have hcos_n : Real.cos (ωc * τn) = cc := by
    rw [hωτ, Real.cos_add_int_mul_two_pi]; have hre := congrArg Complex.re hexp_arg
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre; linarith
  have hsin_n : Real.sin (ωc * τn) = sc := by
    rw [hωτ, Real.sin_add_int_mul_two_pi]; have him := congrArg Complex.im hexp_arg
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him; linarith
  rw [cosinePhaseWaveMode2CharPoly_I_mul_eq_zero_iff, hcos_n, hsin_n]
  refine ⟨?_, ?_⟩
  · dsimp only [cc, cosinePhaseWaveMode2HopfCos]
    have h1 : -1 + r + 1 = r := by ring
    change -ωc ^ 2 - J * K / 8 * (-1 + r + 1) ^ 2 = 0
    rw [h1, hr_sq]; dsimp only [uc]; field_simp [hJK]; ring
  · dsimp only [sc, cosinePhaseWaveMode2HopfSin]
    change (J + K) / 4 * ωc + J * K / 8 * (2 + cc) * (-(2 * (J + K) * ωc) / (J * K * (2 + cc))) = 0
    field_simp [hJK, hc2_pos.ne']; ring

end CosinePhaseWave

/-! ### 3. $\pi$ States under Cosine Delay (Section A.3) -/

section CosinePiStates

private lemma sin_sub_twoCluster_eq_zero {a b : ℝ} (ha : a = 0 ∨ a = Real.pi)
    (hb : b = 0 ∨ b = Real.pi) : Real.sin (b - a) = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- Along any two-cluster $\pi$-state trajectory with $\chi_i \in \{0, \pi\}$, `cosineDelayRHS`
vanishes identically (Eq. (A34)). -/
theorem cosineDelayRHS_twoClusterTrajectory (N : ℕ) (J K xs θs ωx ωθ t τ : ℝ)
    (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    cosineDelayRHS N J K
      (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ)
      (twoClusterState N (xs + ωx * (t - τ)) (θs + ωθ * (t - τ)) χ) = 0 := by
  ext i
  · simp only [cosineDelayRHS_fst, Prod.fst_zero, Pi.zero_apply, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hd : (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ).1 j -
        (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ).1 i = χ j - χ i := by
      simp [twoClusterState_fst]
    rw [hd, sin_sub_twoCluster_eq_zero (hχ i) (hχ j), zero_mul]
  · simp only [cosineDelayRHS_snd, Prod.snd_zero, Pi.zero_apply, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hd : (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ).2 j -
        (twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ).2 i = χ j - χ i := by
      simp [twoClusterState_snd]
    rw [hd, sin_sub_twoCluster_eq_zero (hχ i) (hχ j), zero_mul]

/-- **Absence of active two-cluster $\pi$ states under cosine delay (Eqs. (A34)–(A35))**:
for $N \ge 1$, $\tau > 0$, and $\chi_i \in \{0, \pi\}$, a rotating two-cluster trajectory is a
global classical solution of `cosineDelayRHS N J K` if and only if $\omega_x = 0$ and
$\omega_\theta = 0$. -/
theorem cosineTwoClusterTrajectory_isGlobalSol_iff {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (_hτ : 0 < τ)
    (J K xs θs ωx ωθ : ℝ) (χ : Fin N → ℝ) (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    ODE.IsGlobalConstantDelaySol τ (fun _ cur del ↦ cosineDelayRHS N J K cur del)
      (fun t ↦ twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ)
      (fun t ↦ twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ) ↔
      ωx = 0 ∧ ωθ = 0 := by
  let traj : ℝ → SwarmState N := fun t ↦ twoClusterState N (xs + ωx * t) (θs + ωθ * t) χ
  have hcont : Continuous traj := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;> fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt traj (fun _ ↦ ωx, fun _ ↦ ωθ) t := by
    intro t
    refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun i ↦ ?_) (hasDerivAt_pi.mpr fun i ↦ ?_)
    · simpa [traj] using (((hasDerivAt_id' t).const_mul ωx).const_add xs).add_const (χ i)
    · simpa [traj] using (((hasDerivAt_id' t).const_mul ωθ).const_add θs).add_const (χ i)
  let i₀ : Fin N := ⟨0, hN⟩
  constructor
  · intro hsol
    have hd1 := hsol.hasDerivAt (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    have hd2 := hderiv 1
    have heq := hd2.unique hd1
    change (fun _ ↦ ωx, fun _ ↦ ωθ) = cosineDelayRHS N J K (traj 1) (traj (1 - τ)) at heq
    rw [cosineDelayRHS_twoClusterTrajectory N J K xs θs ωx ωθ 1 τ χ hχ] at heq
    exact ⟨congrFun (congrArg Prod.fst heq) i₀, congrFun (congrArg Prod.snd heq) i₀⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨Set.eqOn_refl _ _, hcont.continuousOn, fun t _ ↦ ?_⟩
    convert hderiv t using 1
    dsimp only
    rw [cosineDelayRHS_twoClusterTrajectory N J K xs θs 0 0 t τ χ hχ]; rfl

/-- Linearized discrete operator around a static two-cluster $\pi$ equilibrium
$x_i^* = x_s + \chi_i$, $\theta_i^* = \theta_s + \chi_i$ ($\chi_i \in \{0, \pi\}$) for
`cosineDelayRHS` (Eq. (A37)). -/
noncomputable def cosineStaticPiLinOp (N : ℕ) (J K : ℝ) (dcur _ddel : SwarmState N) :
    SwarmState N :=
  (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N, (dcur.1 j - dcur.1 i),
   fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N, (dcur.2 j - dcur.2 i))

/-- Definitional unfolding of `cosineStaticPiLinOp`. -/
theorem cosineStaticPiLinOp_def (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) :
    cosineStaticPiLinOp N J K dcur ddel =
      (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N, (dcur.1 j - dcur.1 i),
       fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N, (dcur.2 j - dcur.2 i)) := rfl

/-- Spatial component of `cosineStaticPiLinOp`. -/
@[simp] theorem cosineStaticPiLinOp_fst (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (cosineStaticPiLinOp N J K dcur ddel).1 i =
      (J / (N : ℝ)) * ∑ j : Fin N, (dcur.1 j - dcur.1 i) := rfl

/-- Phase component of `cosineStaticPiLinOp`. -/
@[simp] theorem cosineStaticPiLinOp_snd (N : ℕ) (J K : ℝ) (dcur ddel : SwarmState N) (i : Fin N) :
    (cosineStaticPiLinOp N J K dcur ddel).2 i =
      (K / (N : ℝ)) * ∑ j : Fin N, (dcur.2 j - dcur.2 i) := rfl

/-- Continuous linear map packaging `cosineStaticPiLinOp N J K`. -/
noncomputable def cosineStaticPiLinCLM (N : ℕ) (J K : ℝ) :
    SwarmState N × SwarmState N →L[ℝ] SwarmState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ cosineStaticPiLinOp N J K p.1 p.2
      map_add' := fun p q ↦ by
        ext i <;> simp only [cosineStaticPiLinOp_fst, cosineStaticPiLinOp_snd, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add] <;>
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r p ↦ by
        ext i <;> simp only [cosineStaticPiLinOp_fst, cosineStaticPiLinOp_snd, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] <;>
          refine Finset.sum_congr rfl fun j _ ↦ by ring }

private lemma cos_sq_twoCluster_diff {a b : ℝ} (ha : a = 0 ∨ a = Real.pi)
    (hb : b = 0 ∨ b = Real.pi) : Real.cos (b - a) ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma sin_sq_twoCluster_diff {a b : ℝ} (ha : a = 0 ∨ a = Real.pi)
    (hb : b = 0 ∨ b = Real.pi) : Real.sin (b - a) ^ 2 = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The total Fréchet derivative of `cosineDelayRHS N J K` at any static two-cluster $\pi$
equilibrium `(twoClusterState N xs θs χ, twoClusterState N xs θs χ)` is
`cosineStaticPiLinCLM N J K` (Eq. (A37)). -/
theorem hasFDerivAt_cosineDelayRHS_staticPi (N : ℕ) (J K xs θs : ℝ) (χ : Fin N → ℝ)
    (hχ : ∀ i : Fin N, χ i = 0 ∨ χ i = Real.pi) :
    HasFDerivAt (fun p : SwarmState N × SwarmState N ↦ cosineDelayRHS N J K p.1 p.2)
      (cosineStaticPiLinCLM N J K)
      (twoClusterState N xs θs χ, twoClusterState N xs θs χ) := by
  let x₀ := (twoClusterState N xs θs χ, twoClusterState N xs θs χ)
  let fstN := ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)
  let sndN := ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)
  let fstS := ContinuousLinearMap.fst ℝ (SwarmState N) (SwarmState N)
  let sndS := ContinuousLinearMap.snd ℝ (SwarmState N) (SwarmState N)
  have hf1 : HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦ fun i : Fin N ↦
        (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)))
      ((fstN.comp (cosineStaticPiLinCLM N J K))) x₀ := by
    refine ((hasFDerivAt_pi (𝕜 := ℝ)
      (φ := fun (i : Fin N) (p : SwarmState N × SwarmState N) ↦
        (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)))
      (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp
        (fstN.comp (cosineStaticPiLinCLM N J K)))).mpr fun i ↦ ?_).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      hasFDerivAt_sin_mul_cos_coord'
        ((ContinuousLinearMap.proj j).comp (fstN.comp fstS) -
          (ContinuousLinearMap.proj i).comp (fstN.comp fstS))
        ((ContinuousLinearMap.proj j).comp (sndN.comp sndS) -
          (ContinuousLinearMap.proj i).comp (sndN.comp fstS))
        x₀ (χ j - χ i)
        (by simp [x₀, fstN, fstS, twoClusterState_fst])
        (by simp [x₀, sndN, fstS, sndS, twoClusterState_snd])
    convert (hsum.const_mul (J / (N : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      using 1
    · ext p; simp
    · simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, cos_sq_twoCluster_diff (hχ i) (hχ _),
        sin_sq_twoCluster_diff (hχ i) (hχ _), one_mul, zero_mul, sub_zero]
      change _ = (cosineStaticPiLinOp N J K v.1 v.2).1 i; rw [cosineStaticPiLinOp_fst]; rfl
  have hf2 : HasFDerivAt
      (fun p : SwarmState N × SwarmState N ↦ fun i : Fin N ↦
        (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i)))
      ((sndN.comp (cosineStaticPiLinCLM N J K))) x₀ := by
    refine ((hasFDerivAt_pi (𝕜 := ℝ)
      (φ := fun (i : Fin N) (p : SwarmState N × SwarmState N) ↦
        (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i)))
      (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp
        (sndN.comp (cosineStaticPiLinCLM N J K)))).mpr fun i ↦ ?_).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      hasFDerivAt_sin_mul_cos_coord'
        ((ContinuousLinearMap.proj j).comp (sndN.comp fstS) -
          (ContinuousLinearMap.proj i).comp (sndN.comp fstS))
        ((ContinuousLinearMap.proj j).comp (fstN.comp sndS) -
          (ContinuousLinearMap.proj i).comp (fstN.comp fstS))
        x₀ (χ j - χ i)
        (by simp [x₀, sndN, fstS, twoClusterState_snd])
        (by simp [x₀, fstN, fstS, sndS, twoClusterState_fst])
    convert (hsum.const_mul (K / (N : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      using 1
    · ext p; simp
    · simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, cos_sq_twoCluster_diff (hχ i) (hχ _),
        sin_sq_twoCluster_diff (hχ i) (hχ _), one_mul, zero_mul, sub_zero]
      change _ = (cosineStaticPiLinOp N J K v.1 v.2).2 i; rw [cosineStaticPiLinOp_snd]; rfl
  have hfun : (fun p : SwarmState N × SwarmState N ↦ cosineDelayRHS N J K p.1 p.2) =
      fun p ↦ (fun i ↦ (J / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((fstN.comp fstS) p j) - ((fstN.comp fstS) p i)) *
            Real.cos (((sndN.comp sndS) p j) - ((sndN.comp fstS) p i)),
        fun i ↦ (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (((sndN.comp fstS) p j) - ((sndN.comp fstS) p i)) *
            Real.cos (((fstN.comp sndS) p j) - ((fstN.comp fstS) p i))) := by
    ext p i <;> simp [cosineDelayRHS_fst, cosineDelayRHS_snd, fstN, sndN, fstS, sndS]
  rw [hfun]; exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Nonuniform-mode reduction for `cosineStaticPiLinOp` (Eqs. (A38)–(A39)): on zero-mean
perturbations ($\sum_j \xi_j = 0$, $\sum_j \eta_j = 0$) with $N \ge 1$, the eigenvalues are
$\lambda_x = -J$ and $\lambda_\theta = -K$. -/
theorem cosineStaticPiLinOp_nonuniform {N : ℕ} (hN : 1 ≤ N) (J K : ℝ) (dcur ddel : SwarmState N)
    (hcur1 : ∑ j : Fin N, dcur.1 j = 0) (hcur2 : ∑ j : Fin N, dcur.2 j = 0) :
    cosineStaticPiLinOp N J K dcur ddel =
      (fun i ↦ -J * dcur.1 i, fun i ↦ -K * dcur.2 i) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i
  · simp only [cosineStaticPiLinOp_fst, Finset.sum_sub_distrib, hcur1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
    calc (J / (N : ℝ)) * -((N : ℝ) * dcur.1 i)
        = -(((N : ℝ) * J / (N : ℝ)) * dcur.1 i) := by ring
      _ = -J * dcur.1 i := by rw [mul_div_cancel_left₀ _ hN_ne]; ring
  · simp only [cosineStaticPiLinOp_snd, Finset.sum_sub_distrib, hcur2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
    calc (K / (N : ℝ)) * -((N : ℝ) * dcur.2 i)
        = -(((N : ℝ) * K / (N : ℝ)) * dcur.2 i) := by ring
      _ = -K * dcur.2 i := by rw [mul_div_cancel_left₀ _ hN_ne]; ring

/-- Linear stability criterion for the static $\pi$ state under cosine delay (Eq. (A39)):
for $N \ge 1$, the nonuniform eigenvalues $\lambda_x = -J$ and $\lambda_\theta = -K$ of
`cosineStaticPiLinOp` satisfy $\lambda_x < 0$ and $\lambda_\theta < 0$ if and only if
$J > 0$ and $K > 0$. -/
theorem cosineStaticPi_nonuniform_stable_iff {N : ℕ} (hN : 1 ≤ N) (J K : ℝ) :
    (∀ dcur ddel : SwarmState N,
      (∑ j : Fin N, dcur.1 j = 0) → (∑ j : Fin N, dcur.2 j = 0) →
      cosineStaticPiLinOp N J K dcur ddel =
        (fun i ↦ -J * dcur.1 i, fun i ↦ -K * dcur.2 i)) ∧
      (-J < 0 ∧ -K < 0) ↔ 0 < J ∧ 0 < K := by
  refine ⟨fun ⟨_, h⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hJ, hK⟩ ↦ ?_⟩
  exact ⟨fun dcur ddel h1 h2 ↦ cosineStaticPiLinOp_nonuniform hN J K dcur ddel h1 h2,
    ⟨by linarith, by linarith⟩⟩

end CosinePiStates

end Papers.arxiv_2605_11713
