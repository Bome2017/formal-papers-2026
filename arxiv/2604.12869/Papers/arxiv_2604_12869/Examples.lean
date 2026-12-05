module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Consonni, Luca Magri, "Precursors
   of extreme events and critical transitions", arXiv:2604.12869 (v1),
   https://arxiv.org/abs/2604.12869v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Van der Pol Spectrum and Fast-Slow Benchmark Systems

This module formalizes the analytical fast-slow Van der Pol example and the three numerical
benchmark fast-slow systems from Riccardo Consonni and Luca Magri, *Precursors of extreme events
and critical transitions* (`arXiv:2604.12869v1`), working over standard Lean axioms.

## Main declarations

- **Fast-slow Van der Pol oscillator**: `vdpFastField`, `vdpSlowField`, `vdpCriticalManifold`,
  `vdpFastField_zero_iff`, `vdpFastJacobian`, `vdpFastJacobian_det`, `vdpFastJacobian_trace`,
  `vdpFastJacobian_charpoly`, exact eigenvalues `vdpEig1`, `vdpEig2`, exact eigenvectors
  `vdpEigvec`, spectral behavior across the slow, transition, and critical regimes
  (`vdp_slow_regime_spectrum`, `vdpEig2_eq_star_vdpEig1_of_transition`,
  `vdp_critical_regime_spectrum`), and $\mathcal{O}(\varepsilon)$ asymptotics as
  $\varepsilon \to 0$ (`vdpEig1_re_sub_isBigO`, `vdpEig2_re_isBigO`,
  `vdpFastEigvec_snd_isBigO`, `vdpSlowEigvec_fst_isBigO`).
- **Bistable Rössler system**: `bistableRosslerFastField`, `bistableRosslerCriticalManifold`,
  and branch decomposition `mem_bistableRosslerCriticalManifold_iff`.
- **Coupled FitzHugh–Nagumo units**: `fhnFastField`, `fhnMeanFastState`, and symmetric
  coupling cancellation `fhnCoupling_sum_eq_zero_of_isSymm`.
- **Multiscale Lorenz 96 system**: `lorenz96Energy`, `lorenz96Energy_nonneg`,
  `multiscaleLorenz96SlowField`, `multiscaleLorenz96FastField`, and quadratic advection
  energy conservation `lorenz96_slow_advection_sum_eq_zero`.

## Source correspondence

- `\label{subsection: vanderpol}`, `\label{slow_vdp}`: Fast-slow Van der Pol oscillator, critical
  manifold $y = x^3/3 - x$, Jacobian eigenvalues
  $\sigma_{1,2} = (\xi \mp \sqrt{\xi^2 - 4\varepsilon})/2$, eigenvectors
  $\mathbf{v}_{1,2} = (-\sigma_{1,2}, \varepsilon)^T$, $\mathcal{O}(\varepsilon)$ expansions
  around $\varepsilon = 0$, and slow / transition / critical regimes.
- `\label{sec:b_rossler}`, `\label{skew-rossler}`: Bistable Rössler fast-slow system and
  critical manifold branches $z = \pm 1$ and $z = 1 - x$.
- `\label{sec:fhn}`, `\label{eq:fhn10}`: Coupled fast-slow FitzHugh–Nagumo network and mean fast
  state $\bar{x} = \frac{1}{n}\sum_{i=1}^n x_i$.
- `\label{sec:l96}`, `\label{eq: multiscale_lorenz96}`: Multiscale Lorenz 96 system on periodic
  lattices `ZMod K` and `ZMod J × ZMod K` with quadratic energy $E(X, Y)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_12869

open ComplexOrder
open scoped Matrix

/-! ### Fast-Slow Van der Pol Oscillator -/

/-- Fast-time vector field of the Van der Pol oscillator with time-scale separation parameter
`ε` on state `(x, y) : Fin 2 → ℝ`. -/
noncomputable def vdpFastField (ε : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 1 - z 0 ^ 3 / 3 + z 0, -ε * z 0]

@[simp]
lemma vdpFastField_zero (ε : ℝ) (z : Fin 2 → ℝ) :
    vdpFastField ε z 0 = z 1 - z 0 ^ 3 / 3 + z 0 := rfl

@[simp]
lemma vdpFastField_one (ε : ℝ) (z : Fin 2 → ℝ) :
    vdpFastField ε z 1 = -ε * z 0 := rfl

/-- Slow-time vector field of the Van der Pol oscillator with time-scale separation parameter
`ε` on state `(x, y) : Fin 2 → ℝ`. -/
noncomputable def vdpSlowField (ε : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![ε⁻¹ * (z 1 - z 0 ^ 3 / 3 + z 0), -z 0]

@[simp]
lemma vdpSlowField_zero (ε : ℝ) (z : Fin 2 → ℝ) :
    vdpSlowField ε z 0 = ε⁻¹ * (z 1 - z 0 ^ 3 / 3 + z 0) := rfl

@[simp]
lemma vdpSlowField_one (ε : ℝ) (z : Fin 2 → ℝ) :
    vdpSlowField ε z 1 = -z 0 := rfl

/-- For `ε ≠ 0`, the fast-time Van der Pol vector field equals `ε` times the slow-time vector
field. -/
theorem vdpFastField_eq_smul_vdpSlowField {ε : ℝ} (hε : ε ≠ 0) (z : Fin 2 → ℝ) :
    vdpFastField ε z = ε • vdpSlowField ε z := by
  ext i
  fin_cases i
  · simp [mul_inv_cancel_left₀ hε]
  · simp

/-- The critical manifold $y = x^3 / 3 - x$ of the fast-slow Van der Pol oscillator. -/
def vdpCriticalManifold : Set (Fin 2 → ℝ) :=
  {z | z 1 = z 0 ^ 3 / 3 - z 0}

/-- Membership characterization for `vdpCriticalManifold`. -/
theorem mem_vdpCriticalManifold_iff (z : Fin 2 → ℝ) :
    z ∈ vdpCriticalManifold ↔ z 1 = z 0 ^ 3 / 3 - z 0 := Iff.rfl

/-- Equilibria of the critical-limit (`ε = 0`) fast Van der Pol subsystem coincide with the
critical manifold $y = x^3 / 3 - x$. -/
theorem vdpFastField_zero_iff (z : Fin 2 → ℝ) :
    vdpFastField 0 z = 0 ↔ z ∈ vdpCriticalManifold := by
  rw [mem_vdpCriticalManifold_iff]
  constructor
  · intro h
    have h0 := congr_fun h 0
    simp only [vdpFastField_zero, Pi.zero_apply] at h0
    linarith
  · intro hz
    ext i
    fin_cases i
    · simp [hz]
    · simp

/-- Jacobian matrix of the fast-time Van der Pol vector field at fast state `x` and
time-scale parameter `ε`. -/
def vdpFastJacobian (x ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - x ^ 2, 1], ![-ε, 0]]

/-- The determinant of the fast-time Van der Pol Jacobian equals `ε`. -/
theorem vdpFastJacobian_det (x ε : ℝ) :
    Matrix.det (vdpFastJacobian x ε) = ε := by
  rw [vdpFastJacobian, Matrix.det_fin_two]
  simp

/-- The trace of the fast-time Van der Pol Jacobian equals `1 - x ^ 2`. -/
theorem vdpFastJacobian_trace (x ε : ℝ) :
    Matrix.trace (vdpFastJacobian x ε) = 1 - x ^ 2 := by
  simp [vdpFastJacobian, Matrix.trace, Fin.sum_univ_two]

/-- Characteristic polynomial $\det(\sigma I - J_f) = \sigma^2 - (1 - x^2)\sigma + \varepsilon$
of the fast-time Van der Pol Jacobian over `ℝ`. -/
theorem vdpFastJacobian_charpoly_real (x ε σ : ℝ) :
    Matrix.det (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - vdpFastJacobian x ε) =
      σ ^ 2 - (1 - x ^ 2) * σ + ε := by
  rw [Matrix.det_fin_two]
  simp [vdpFastJacobian]
  ring

/-- Characteristic polynomial $\det(\sigma I - J_f) = \sigma^2 - (1 - x^2)\sigma + \varepsilon$
of the fast-time Van der Pol Jacobian over `ℂ`. -/
theorem vdpFastJacobian_charpoly (x ε : ℝ) (σ : ℂ) :
    Matrix.det (σ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.map (vdpFastJacobian x ε) (algebraMap ℝ ℂ)) =
      σ ^ 2 - ((1 - x ^ 2 : ℝ) : ℂ) * σ + (ε : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [vdpFastJacobian]
  ring

/-- First Jacobian eigenvalue $\sigma_1 = (\xi - \sqrt{\xi^2 - 4\varepsilon}) / 2$ over `ℂ`,
where $\xi = 1 - x^2$. -/
noncomputable def vdpEig1 (ξ ε : ℝ) : ℂ :=
  ((ξ : ℂ) - Complex.sqrt ((ξ ^ 2 - 4 * ε : ℝ) : ℂ)) / 2

/-- Second Jacobian eigenvalue $\sigma_2 = (\xi + \sqrt{\xi^2 - 4\varepsilon}) / 2$ over `ℂ`,
where $\xi = 1 - x^2$. -/
noncomputable def vdpEig2 (ξ ε : ℝ) : ℂ :=
  ((ξ : ℂ) + Complex.sqrt ((ξ ^ 2 - 4 * ε : ℝ) : ℂ)) / 2

private lemma complex_sqrt_ofReal_nonneg {d : ℝ} (hd : 0 ≤ d) :
    Complex.sqrt (d : ℂ) = (Real.sqrt d : ℂ) := by
  have h : (0 : ℂ) ≤ (d : ℂ) := by simpa
  rw [Complex.sqrt_of_nonneg h, Complex.ofReal_re]

private lemma complex_sqrt_ofReal_neg {d : ℝ} (hd : d < 0) :
    Complex.sqrt (d : ℂ) = Complex.I * (Real.sqrt (-d) : ℂ) := by
  have hnd : 0 ≤ -d := by linarith
  have heq : (d : ℂ) = -((-d : ℝ) : ℂ) := by simp
  rw [heq, Complex.sqrt_neg_of_nonneg (by exact_mod_cast hnd), complex_sqrt_ofReal_nonneg hnd]

private lemma sq_complex_sqrt_ofReal (d : ℝ) :
    Complex.sqrt (d : ℂ) ^ 2 = (d : ℂ) := by
  by_cases hd : 0 ≤ d
  · rw [complex_sqrt_ofReal_nonneg hd, ← Complex.ofReal_pow, Real.sq_sqrt hd]
  · push Not at hd
    rw [complex_sqrt_ofReal_neg hd, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
    simp

/-- The sum of the two Van der Pol Jacobian eigenvalues equals $\xi$. -/
theorem vdpEig1_add_vdpEig2 (ξ ε : ℝ) :
    vdpEig1 ξ ε + vdpEig2 ξ ε = (ξ : ℂ) := by
  simp only [vdpEig1, vdpEig2]
  ring

/-- The product of the two Van der Pol Jacobian eigenvalues equals $\varepsilon$. -/
theorem vdpEig1_mul_vdpEig2 (ξ ε : ℝ) :
    vdpEig1 ξ ε * vdpEig2 ξ ε = (ε : ℂ) := by
  simp only [vdpEig1, vdpEig2]
  have hsq := sq_complex_sqrt_ofReal (ξ ^ 2 - 4 * ε)
  calc
    (((ξ : ℂ) - Complex.sqrt ((ξ ^ 2 - 4 * ε : ℝ) : ℂ)) / 2) *
        (((ξ : ℂ) + Complex.sqrt ((ξ ^ 2 - 4 * ε : ℝ) : ℂ)) / 2)
      = ((ξ : ℂ) ^ 2 - Complex.sqrt ((ξ ^ 2 - 4 * ε : ℝ) : ℂ) ^ 2) / 4 := by ring
    _ = ((ξ : ℂ) ^ 2 - ((ξ ^ 2 - 4 * ε : ℝ) : ℂ)) / 4 := by rw [hsq]
    _ = (ε : ℂ) := by push_cast; ring

/-- `vdpEig1 ξ ε` satisfies the characteristic quadratic equation
$\sigma^2 - \xi\sigma + \varepsilon = 0$. -/
theorem vdpEig1_quadratic (ξ ε : ℝ) :
    vdpEig1 ξ ε ^ 2 - (ξ : ℂ) * vdpEig1 ξ ε + (ε : ℂ) = 0 := by
  have hsum := vdpEig1_add_vdpEig2 ξ ε
  have hmul := vdpEig1_mul_vdpEig2 ξ ε
  linear_combination vdpEig1 ξ ε * hsum - hmul

/-- `vdpEig2 ξ ε` satisfies the characteristic quadratic equation
$\sigma^2 - \xi\sigma + \varepsilon = 0$. -/
theorem vdpEig2_quadratic (ξ ε : ℝ) :
    vdpEig2 ξ ε ^ 2 - (ξ : ℂ) * vdpEig2 ξ ε + (ε : ℂ) = 0 := by
  have hsum := vdpEig1_add_vdpEig2 ξ ε
  have hmul := vdpEig1_mul_vdpEig2 ξ ε
  linear_combination vdpEig2 ξ ε * hsum - hmul

/-- Eigenvector candidate $\mathbf{v}(\sigma) = (-\sigma, \varepsilon)^T$ associated with a
characteristic root $\sigma$ of the fast-time Van der Pol Jacobian. -/
noncomputable def vdpEigvec (σ : ℂ) (ε : ℝ) : Fin 2 → ℂ :=
  ![-σ, (ε : ℂ)]

/-- `vdpEigvec (vdpEig1 (1 - x^2) ε) ε` is an eigenvector of the fast-time Van der Pol Jacobian
with eigenvalue `vdpEig1 (1 - x^2) ε`. -/
theorem vdpFastJacobian_mulVec_vdpEigvec1 (x ε : ℝ) :
    Matrix.map (vdpFastJacobian x ε) (algebraMap ℝ ℂ) *ᵥ
        vdpEigvec (vdpEig1 (1 - x ^ 2) ε) ε =
      vdpEig1 (1 - x ^ 2) ε • vdpEigvec (vdpEig1 (1 - x ^ 2) ε) ε := by
  have hq := vdpEig1_quadratic (1 - x ^ 2) ε
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vdpFastJacobian, vdpEigvec,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.map_apply, Complex.coe_algebraMap, Fin.zero_eta, Fin.isValue, Pi.smul_apply,
      smul_eq_mul]
    push_cast at hq ⊢
    linear_combination hq
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vdpFastJacobian, vdpEigvec, mul_comm]

/-- `vdpEigvec (vdpEig2 (1 - x^2) ε) ε` is an eigenvector of the fast-time Van der Pol Jacobian
with eigenvalue `vdpEig2 (1 - x^2) ε`. -/
theorem vdpFastJacobian_mulVec_vdpEigvec2 (x ε : ℝ) :
    Matrix.map (vdpFastJacobian x ε) (algebraMap ℝ ℂ) *ᵥ
        vdpEigvec (vdpEig2 (1 - x ^ 2) ε) ε =
      vdpEig2 (1 - x ^ 2) ε • vdpEigvec (vdpEig2 (1 - x ^ 2) ε) ε := by
  have hq := vdpEig2_quadratic (1 - x ^ 2) ε
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vdpFastJacobian, vdpEigvec,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.map_apply, Complex.coe_algebraMap, Fin.zero_eta, Fin.isValue, Pi.smul_apply,
      smul_eq_mul]
    push_cast at hq ⊢
    linear_combination hq
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vdpFastJacobian, vdpEigvec, mul_comm]

/-- For `ε ≠ 0`, `vdpEigvec σ ε` is nonzero. -/
theorem vdpEigvec_ne_zero (σ : ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    vdpEigvec σ ε ≠ 0 := by
  intro h
  have h1 := congr_fun h 1
  simp only [vdpEigvec, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
    Complex.ofReal_eq_zero] at h1
  exact hε h1

/-! #### Dynamical Regimes of the Fast-Slow Van der Pol Oscillator -/

/-- Inside the open transition interval `-2√ε < ξ < 2√ε` (with `ε > 0`), the discriminant
$\xi^2 - 4\varepsilon$ is strictly negative. -/
theorem vdp_discriminant_neg_of_transition {ξ ε : ℝ} (hε : 0 < ε)
    (hlo : -2 * Real.sqrt ε < ξ) (hhi : ξ < 2 * Real.sqrt ε) :
    ξ ^ 2 - 4 * ε < 0 := by
  have hsq : ξ ^ 2 < (2 * Real.sqrt ε) ^ 2 := by nlinarith
  have hs : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  linarith

/-- In the transition regime `-2√ε < ξ < 2√ε`, the real part of `vdpEig1` equals `ξ / 2`. -/
theorem vdpEig1_re_of_transition {ξ ε : ℝ} (hε : 0 < ε)
    (hlo : -2 * Real.sqrt ε < ξ) (hhi : ξ < 2 * Real.sqrt ε) :
    (vdpEig1 ξ ε).re = ξ / 2 := by
  have hd := vdp_discriminant_neg_of_transition hε hlo hhi
  simp only [vdpEig1, complex_sqrt_ofReal_neg hd]
  simp

/-- In the transition regime `-2√ε < ξ < 2√ε`, the two eigenvalues are complex conjugates:
$\sigma_2 = \overline{\sigma_1}$. -/
theorem vdpEig2_eq_star_vdpEig1_of_transition {ξ ε : ℝ} (hε : 0 < ε)
    (hlo : -2 * Real.sqrt ε < ξ) (hhi : ξ < 2 * Real.sqrt ε) :
    vdpEig2 ξ ε = star (vdpEig1 ξ ε) := by
  have hd := vdp_discriminant_neg_of_transition hε hlo hhi
  simp only [vdpEig1, vdpEig2, complex_sqrt_ofReal_neg hd]
  apply Complex.ext <;> simp

/-- In the open transition regime `-2√ε < ξ < 2√ε`, `vdpEig1 ξ ε` has nonzero imaginary part. -/
theorem vdpEig1_im_ne_zero_of_transition {ξ ε : ℝ} (hε : 0 < ε)
    (hlo : -2 * Real.sqrt ε < ξ) (hhi : ξ < 2 * Real.sqrt ε) :
    (vdpEig1 ξ ε).im ≠ 0 := by
  have hd := vdp_discriminant_neg_of_transition hε hlo hhi
  have hpos : 0 < -(ξ ^ 2 - 4 * ε) := by linarith
  simp only [vdpEig1, complex_sqrt_ofReal_neg hd, Complex.div_ofNat_im, Complex.sub_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    zero_mul, one_mul, zero_add, zero_sub]
  have hsqpos : 0 < Real.sqrt (-(ξ ^ 2 - 4 * ε)) := Real.sqrt_pos.mpr hpos
  linarith

/-- In the slow regime (`ξ < 0`, `0 < ε`, `4 * ε < ξ ^ 2`), both eigenvalues are real and
strictly negative with $\sigma_1 < \sigma_2 < 0$. -/
theorem vdp_slow_regime_spectrum {ξ ε : ℝ} (hξ : ξ < 0) (hε : 0 < ε) (hdisc : 4 * ε < ξ ^ 2) :
    (vdpEig1 ξ ε).im = 0 ∧ (vdpEig2 ξ ε).im = 0 ∧
      (vdpEig1 ξ ε).re < (vdpEig2 ξ ε).re ∧ (vdpEig2 ξ ε).re < 0 := by
  have hd : 0 < ξ ^ 2 - 4 * ε := by linarith
  have hs_pos : 0 < Real.sqrt (ξ ^ 2 - 4 * ε) := Real.sqrt_pos.mpr hd
  have hs_lt : Real.sqrt (ξ ^ 2 - 4 * ε) < -ξ := by
    have h1 : Real.sqrt (ξ ^ 2 - 4 * ε) < Real.sqrt (ξ ^ 2) :=
      Real.sqrt_lt_sqrt hd.le (by linarith)
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hξ] at h1
    exact h1
  have h1 : vdpEig1 ξ ε = (((ξ - Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 : ℝ) : ℂ) := by
    simp only [vdpEig1, complex_sqrt_ofReal_nonneg hd.le]
    push_cast
    ring
  have h2 : vdpEig2 ξ ε = (((ξ + Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 : ℝ) : ℂ) := by
    simp only [vdpEig2, complex_sqrt_ofReal_nonneg hd.le]
    push_cast
    ring
  rw [h1, h2]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  constructor <;> linarith

/-- In the critical regime (`0 < ξ`, `0 < ε`, `4 * ε < ξ ^ 2`), both eigenvalues are real and
strictly positive with $0 < \sigma_1 < \sigma_2$. -/
theorem vdp_critical_regime_spectrum {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (hdisc : 4 * ε < ξ ^ 2) :
    (vdpEig1 ξ ε).im = 0 ∧ (vdpEig2 ξ ε).im = 0 ∧
      0 < (vdpEig1 ξ ε).re ∧ (vdpEig1 ξ ε).re < (vdpEig2 ξ ε).re := by
  have hd : 0 < ξ ^ 2 - 4 * ε := by linarith
  have hs_pos : 0 < Real.sqrt (ξ ^ 2 - 4 * ε) := Real.sqrt_pos.mpr hd
  have hs_lt : Real.sqrt (ξ ^ 2 - 4 * ε) < ξ := by
    have h1 : Real.sqrt (ξ ^ 2 - 4 * ε) < Real.sqrt (ξ ^ 2) :=
      Real.sqrt_lt_sqrt hd.le (by linarith)
    rw [Real.sqrt_sq hξ.le] at h1
    exact h1
  have h1 : vdpEig1 ξ ε = (((ξ - Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 : ℝ) : ℂ) := by
    simp only [vdpEig1, complex_sqrt_ofReal_nonneg hd.le]
    push_cast
    ring
  have h2 : vdpEig2 ξ ε = (((ξ + Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 : ℝ) : ℂ) := by
    simp only [vdpEig2, complex_sqrt_ofReal_nonneg hd.le]
    push_cast
    ring
  rw [h1, h2]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  constructor <;> linarith

/-! #### Asymptotic $\mathcal{O}(\varepsilon)$ Expansions as $\varepsilon \to 0$ -/

private lemma vdp_sqrt_disc_bound {ξ ε : ℝ} (hξ : ξ < 0) (hε : |ε| < ξ ^ 2 / 8) :
    |Real.sqrt (ξ ^ 2 - 4 * ε) + ξ| ≤ (4 / (-ξ)) * |ε| := by
  have hneg : 0 < -ξ := by linarith
  have hε_bounds := abs_lt.mp hε
  have hd : 0 < ξ ^ 2 - 4 * ε := by nlinarith
  have hs_nonneg : 0 ≤ Real.sqrt (ξ ^ 2 - 4 * ε) := Real.sqrt_nonneg _
  have hdenom : 0 < Real.sqrt (ξ ^ 2 - 4 * ε) - ξ := by linarith
  have hsq : Real.sqrt (ξ ^ 2 - 4 * ε) ^ 2 = ξ ^ 2 - 4 * ε := Real.sq_sqrt hd.le
  have hid : Real.sqrt (ξ ^ 2 - 4 * ε) + ξ =
      (-4 * ε) / (Real.sqrt (ξ ^ 2 - 4 * ε) - ξ) := by
    rw [eq_div_iff hdenom.ne']
    nlinarith
  rw [hid, abs_div, abs_of_pos hdenom, abs_mul]
  have habs4 : |(-4 : ℝ)| = 4 := by norm_num
  rw [habs4, div_le_iff₀ hdenom]
  have hrw : (4 / (-ξ)) * |ε| * (Real.sqrt (ξ ^ 2 - 4 * ε) - ξ) =
      (4 * |ε| * (Real.sqrt (ξ ^ 2 - 4 * ε) - ξ)) / (-ξ) := by ring
  rw [hrw, le_div_iff₀ hneg]
  nlinarith [abs_nonneg ε]

private lemma vdpEig1_re_eq_of_small {ξ ε : ℝ} (hε : |ε| < ξ ^ 2 / 8) :
    (vdpEig1 ξ ε).re = (ξ - Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 := by
  have hε_bounds := abs_lt.mp hε
  have hd : 0 ≤ ξ ^ 2 - 4 * ε := by nlinarith
  simp only [vdpEig1, complex_sqrt_ofReal_nonneg hd]
  norm_num

private lemma vdpEig2_re_eq_of_small {ξ ε : ℝ} (hε : |ε| < ξ ^ 2 / 8) :
    (vdpEig2 ξ ε).re = (ξ + Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 := by
  have hε_bounds := abs_lt.mp hε
  have hd : 0 ≤ ξ ^ 2 - 4 * ε := by nlinarith
  simp only [vdpEig2, complex_sqrt_ofReal_nonneg hd]
  norm_num

private lemma quarter_ξ_sq_pos {ξ : ℝ} (hξ : ξ < 0) : 0 < ξ ^ 2 / 8 := by
  have hsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ.ne
  linarith

/-- For $\xi < 0$, the fast eigenvalue satisfies
$\mathrm{Re}(\sigma_1) = \xi + \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0$. -/
theorem vdpEig1_re_sub_isBigO {ξ : ℝ} (hξ : ξ < 0) :
    (fun ε ↦ (vdpEig1 ξ ε).re - ξ) =O[nhds 0] (fun ε ↦ ε) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / (-ξ), Metric.eventually_nhds_iff.mpr ⟨ξ ^ 2 / 8, quarter_ξ_sq_pos hξ, ?_⟩⟩
  intro ε hε
  rw [Real.dist_eq, sub_zero] at hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, vdpEig1_re_eq_of_small hε]
  have heq : (ξ - Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 - ξ =
      -(Real.sqrt (ξ ^ 2 - 4 * ε) + ξ) / 2 := by ring
  rw [heq, abs_div, abs_neg, Nat.abs_ofNat]
  have hb := vdp_sqrt_disc_bound hξ hε
  have hhalf : (4 / (-ξ)) * |ε| / 2 = (2 / (-ξ)) * |ε| := by ring
  linarith

/-- For $\xi < 0$, the slow eigenvalue satisfies
$\mathrm{Re}(\sigma_2) = \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0$. -/
theorem vdpEig2_re_isBigO {ξ : ℝ} (hξ : ξ < 0) :
    (fun ε ↦ (vdpEig2 ξ ε).re) =O[nhds 0] (fun ε ↦ ε) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / (-ξ), Metric.eventually_nhds_iff.mpr ⟨ξ ^ 2 / 8, quarter_ξ_sq_pos hξ, ?_⟩⟩
  intro ε hε
  rw [Real.dist_eq, sub_zero] at hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, vdpEig2_re_eq_of_small hε, abs_div, Nat.abs_ofNat,
    add_comm ξ]
  have hb := vdp_sqrt_disc_bound hξ hε
  have hhalf : (4 / (-ξ)) * |ε| / 2 = (2 / (-ξ)) * |ε| := by ring
  linarith

/-- For $\xi < 0$, the normalized fast eigenvector $(1, -\varepsilon / \sigma_1)^T$ satisfies
$-\varepsilon / \mathrm{Re}(\sigma_1) = \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0$. -/
theorem vdpFastEigvec_snd_isBigO {ξ : ℝ} (hξ : ξ < 0) :
    (fun ε ↦ -ε / (vdpEig1 ξ ε).re) =O[nhds 0] (fun ε ↦ ε) := by
  have hneg : 0 < -ξ := by linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / (-ξ), Metric.eventually_nhds_iff.mpr ⟨ξ ^ 2 / 8, quarter_ξ_sq_pos hξ, ?_⟩⟩
  intro ε hε
  rw [Real.dist_eq, sub_zero] at hε
  have hε_bounds := abs_lt.mp hε
  have hd : 0 ≤ ξ ^ 2 - 4 * ε := by nlinarith
  have hs_nonneg : 0 ≤ Real.sqrt (ξ ^ 2 - 4 * ε) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, vdpEig1_re_eq_of_small hε, abs_div, abs_neg]
  have hden_neg : (ξ - Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 < 0 := by linarith
  have habs_den : |(ξ - Real.sqrt (ξ ^ 2 - 4 * ε)) / 2| =
      (-ξ + Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 := by
    rw [abs_of_neg hden_neg]
    ring
  rw [habs_den, div_le_iff₀ (by linarith)]
  have hrw : (2 / (-ξ)) * |ε| * ((-ξ + Real.sqrt (ξ ^ 2 - 4 * ε)) / 2) =
      (|ε| * (-ξ + Real.sqrt (ξ ^ 2 - 4 * ε))) / (-ξ) := by ring
  rw [hrw, le_div_iff₀ hneg]
  nlinarith [abs_nonneg ε]

/-- For $\xi < 0$, the normalized slow eigenvector $(-\sigma_2 / \varepsilon, 1)^T$ satisfies
$-\mathrm{Re}(\sigma_2) / \varepsilon = -1 / \xi + \mathcal{O}(\varepsilon)$ as
$\varepsilon \to 0$ with $\varepsilon \ne 0$. -/
theorem vdpSlowEigvec_fst_isBigO {ξ : ℝ} (hξ : ξ < 0) :
    (fun ε ↦ (-(vdpEig2 ξ ε).re / ε) - (-1 / ξ)) =O[nhdsWithin 0 {0}ᶜ] (fun ε ↦ ε) := by
  have hneg : 0 < -ξ := by linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 / (-ξ) ^ 3, ?_⟩
  have hev : ∀ᶠ ε in nhds (0 : ℝ), |ε| < ξ ^ 2 / 8 := by
    refine Metric.eventually_nhds_iff.mpr ⟨ξ ^ 2 / 8, quarter_ξ_sq_pos hξ, ?_⟩
    intro ε hε
    rwa [Real.dist_eq, sub_zero] at hε
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : ε ≠ 0 := hε0
  have hε_bounds := abs_lt.mp hε
  have hd : 0 ≤ ξ ^ 2 - 4 * ε := by nlinarith
  have hs_nonneg : 0 ≤ Real.sqrt (ξ ^ 2 - 4 * ε) := Real.sqrt_nonneg _
  have hprod : (vdpEig1 ξ ε).re * (vdpEig2 ξ ε).re = ε := by
    rw [vdpEig1_re_eq_of_small hε, vdpEig2_re_eq_of_small hε]
    have hsq : Real.sqrt (ξ ^ 2 - 4 * ε) ^ 2 = ξ ^ 2 - 4 * ε := Real.sq_sqrt hd
    nlinarith
  have h1_neg : (vdpEig1 ξ ε).re < 0 := by
    rw [vdpEig1_re_eq_of_small hε]
    linarith
  have hratio : -(vdpEig2 ξ ε).re / ε = -1 / (vdpEig1 ξ ε).re := by
    rw [div_eq_div_iff hε0' h1_neg.ne]
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hratio]
  have hdiff : -1 / (vdpEig1 ξ ε).re - -1 / ξ =
      ((vdpEig1 ξ ε).re - ξ) / (ξ * (vdpEig1 ξ ε).re) := by
    rw [div_sub_div _ _ h1_neg.ne hξ.ne]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_neg hξ, abs_of_neg h1_neg]
  have hnum : |(vdpEig1 ξ ε).re - ξ| ≤ (2 / (-ξ)) * |ε| := by
    rw [vdpEig1_re_eq_of_small hε]
    have heq : (ξ - Real.sqrt (ξ ^ 2 - 4 * ε)) / 2 - ξ =
        -(Real.sqrt (ξ ^ 2 - 4 * ε) + ξ) / 2 := by ring
    rw [heq, abs_div, abs_neg, Nat.abs_ofNat]
    have hb := vdp_sqrt_disc_bound hξ hε
    have hhalf : (4 / (-ξ)) * |ε| / 2 = (2 / (-ξ)) * |ε| := by ring
    linarith
  have hden_ge : (-ξ) / 2 ≤ -(vdpEig1 ξ ε).re := by
    rw [vdpEig1_re_eq_of_small hε]
    linarith
  have hden_pos : 0 < (-ξ) * -(vdpEig1 ξ ε).re := mul_pos hneg (by linarith)
  rw [div_le_iff₀ hden_pos]
  have hrw : (4 / (-ξ) ^ 3) * |ε| * ((-ξ) * -(vdpEig1 ξ ε).re) =
      (4 * |ε| * ((-ξ) * -(vdpEig1 ξ ε).re)) / (-ξ) ^ 3 := by ring
  rw [hrw, le_div_iff₀ (pow_pos hneg 3)]
  have hstep1 : |(vdpEig1 ξ ε).re - ξ| * (-ξ) ^ 3 ≤ ((2 / (-ξ)) * |ε|) * (-ξ) ^ 3 :=
    mul_le_mul_of_nonneg_right hnum (pow_nonneg hneg.le 3)
  have hstep2 : ((2 / (-ξ)) * |ε|) * (-ξ) ^ 3 = 4 * |ε| * ((-ξ) * ((-ξ) / 2)) := by
    field_simp [hneg.ne']
    ring
  have hstep3 : 4 * |ε| * ((-ξ) * ((-ξ) / 2)) ≤ 4 * |ε| * ((-ξ) * -(vdpEig1 ξ ε).re) := by
    have h1 : (-ξ) * ((-ξ) / 2) ≤ (-ξ) * -(vdpEig1 ξ ε).re :=
      mul_le_mul_of_nonneg_left hden_ge hneg.le
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-! ### Section VIII Benchmark Fast-Slow Systems -/

/-! #### 1. Bistable Rössler System -/

/-- Fast-time vector field of the bistable Rössler system with parameters `a`, `b`, and
time-scale separation parameter `ε` on state `(x, y, z) : Fin 3 → ℝ`. -/
def bistableRosslerFastField (a b ε : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ε * (-z 1 - a * z 2), ε * (z 0 + b * z 1), (1 - z 2 ^ 2) * (z 0 - 1 + z 2) - ε * z 2]

@[simp]
lemma bistableRosslerFastField_zero (a b ε : ℝ) (z : Fin 3 → ℝ) :
    bistableRosslerFastField a b ε z 0 = ε * (-z 1 - a * z 2) := rfl

@[simp]
lemma bistableRosslerFastField_one (a b ε : ℝ) (z : Fin 3 → ℝ) :
    bistableRosslerFastField a b ε z 1 = ε * (z 0 + b * z 1) := rfl

@[simp]
lemma bistableRosslerFastField_two (a b ε : ℝ) (z : Fin 3 → ℝ) :
    bistableRosslerFastField a b ε z 2 =
      (1 - z 2 ^ 2) * (z 0 - 1 + z 2) - ε * z 2 := rfl

/-- Critical manifold $(1 - z^2)(x - 1 + z) = 0$ of the bistable Rössler system. -/
def bistableRosslerCriticalManifold : Set (Fin 3 → ℝ) :=
  {z | (1 - z 2 ^ 2) * (z 0 - 1 + z 2) = 0}

/-- Equilibria of the critical-limit (`ε = 0`) fast bistable Rössler subsystem coincide with
`bistableRosslerCriticalManifold`. -/
theorem bistableRosslerFastField_zero_iff (a b : ℝ) (z : Fin 3 → ℝ) :
    bistableRosslerFastField a b 0 z = 0 ↔ z ∈ bistableRosslerCriticalManifold := by
  change bistableRosslerFastField a b 0 z = 0 ↔ (1 - z 2 ^ 2) * (z 0 - 1 + z 2) = 0
  constructor
  · intro h
    have h2 := congr_fun h 2
    simpa using h2
  · intro hz
    ext i
    fin_cases i <;> simp [hz]

/-- Decomposition of the bistable Rössler critical manifold into its three branches
$z = 1$, $z = -1$, and $z = 1 - x$. -/
theorem mem_bistableRosslerCriticalManifold_iff (z : Fin 3 → ℝ) :
    z ∈ bistableRosslerCriticalManifold ↔ z 2 = 1 ∨ z 2 = -1 ∨ z 2 = 1 - z 0 := by
  change (1 - z 2 ^ 2) * (z 0 - 1 + z 2) = 0 ↔ z 2 = 1 ∨ z 2 = -1 ∨ z 2 = 1 - z 0
  rw [mul_eq_zero]
  have hfac : 1 - z 2 ^ 2 = (1 - z 2) * (1 + z 2) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro ((h1 | h2) | h3)
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · rintro (h1 | h2 | h3)
    · left; left; linarith
    · left; right; linarith
    · right; linarith

/-! #### 2. Coupled Fast-Slow FitzHugh–Nagumo Units -/

/-- Fast-time vector field of `n` coupled FitzHugh–Nagumo units with parameters `a`, `c`, `k`,
`ε`, connectivity matrix `A`, and slow recovery slopes `b`. -/
def fhnFastField {n : ℕ} (a c k ε : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (x y : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ x i * (a - x i) * (x i - 1) - y i + k * ∑ j, A i j * (x j - x i),
   fun i ↦ ε * (b i * x i - c * y i))

@[simp]
lemma fhnFastField_fst {n : ℕ} (a c k ε : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    (fhnFastField a c k ε A b x y).1 i =
      x i * (a - x i) * (x i - 1) - y i + k * ∑ j, A i j * (x j - x i) := rfl

@[simp]
lemma fhnFastField_snd {n : ℕ} (a c k ε : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    (fhnFastField a c k ε A b x y).2 i = ε * (b i * x i - c * y i) := rfl

/-- Mean fast state $\bar{x} = \frac{1}{n} \sum_{i=1}^n x_i$ of `n` coupled FitzHugh–Nagumo
units. -/
noncomputable def fhnMeanFastState {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / (n : ℝ)

/-- The mean fast state of a spatially uniform state `fun _ ↦ r` equals `r` when `n ≠ 0`. -/
theorem fhnMeanFastState_const {n : ℕ} [NeZero n] (r : ℝ) :
    fhnMeanFastState (fun _ : Fin n ↦ r) = r := by
  simp only [fhnMeanFastState, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn]

/-- For symmetric connectivity `A.transpose = A`, the diffusive coupling terms cancel identically
when summed across all FitzHugh–Nagumo units. -/
theorem fhnCoupling_sum_eq_zero_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = A) (x : Fin n → ℝ) :
    ∑ i, ∑ j, A i j * (x j - x i) = 0 := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, A i j * x j =
      ∑ i : Fin n, ∑ j : Fin n, A i j * x i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : A i j = A j i := (congr_fun (congr_fun hA i) j).symm
    rw [hij]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, A i j * (x j - x i) =
      (∑ i : Fin n, ∑ j : Fin n, A i j * x j) -
        ∑ i : Fin n, ∑ j : Fin n, A i j * x i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-! #### 3. Multiscale Lorenz 96 System with Critical Transitions -/

/-- Total kinetic/potential energy $E(X, Y) = \sum_{k} X_k^2 + \sum_{j, k} Y_{j, k}^2$ of
the multiscale Lorenz 96 system with periodic boundary conditions. -/
def lorenz96Energy {K J : ℕ} [NeZero K] [NeZero J]
    (X : ZMod K → ℝ) (Y : ZMod J × ZMod K → ℝ) : ℝ :=
  ∑ k, X k ^ 2 + ∑ p, Y p ^ 2

/-- The multiscale Lorenz 96 energy `lorenz96Energy X Y` is always nonnegative. -/
theorem lorenz96Energy_nonneg {K J : ℕ} [NeZero K] [NeZero J]
    (X : ZMod K → ℝ) (Y : ZMod J × ZMod K → ℝ) :
    0 ≤ lorenz96Energy X Y := by
  unfold lorenz96Energy
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Slow-time vector field of the multiscale Lorenz 96 system with periodic boundary conditions
indexed by `ZMod K` and `ZMod J × ZMod K`. -/
noncomputable def multiscaleLorenz96SlowField {K J : ℕ} [NeZero K] [NeZero J]
    (b α β γ FX FY ε η : ℝ)
    (X : ZMod K → ℝ) (Y : ZMod J × ZMod K → ℝ) (Z : ℝ) :
    (ZMod K → ℝ) × (ZMod J × ZMod K → ℝ) × ℝ :=
  (fun k ↦ X (k - 1) * (X (k + 1) - X (k - 2)) - X k - (∑ j, Y (j, k)) + FX + α * Z,
   fun p ↦ ε⁻¹ * (b * Y (p.1 + 1, p.2) * (Y (p.1 - 1, p.2) - Y (p.1 + 2, p.2)) -
     Y p + X p.2 + FY / b + (β / b) * Z),
   η⁻¹ * ((1 - Z ^ 2) * (Z + γ * lorenz96Energy X Y - 1) - η * Z))

/-- Fastest-scale (`Z`-time) vector field of the multiscale Lorenz 96 system obtained by
rescaling slow time by `η`. -/
noncomputable def multiscaleLorenz96FastField {K J : ℕ} [NeZero K] [NeZero J]
    (b α β γ FX FY ε η : ℝ)
    (X : ZMod K → ℝ) (Y : ZMod J × ZMod K → ℝ) (Z : ℝ) :
    (ZMod K → ℝ) × (ZMod J × ZMod K → ℝ) × ℝ :=
  (fun k ↦ η * (X (k - 1) * (X (k + 1) - X (k - 2)) - X k - (∑ j, Y (j, k)) + FX + α * Z),
   fun p ↦ (η / ε) * (b * Y (p.1 + 1, p.2) * (Y (p.1 - 1, p.2) - Y (p.1 + 2, p.2)) -
     Y p + X p.2 + FY / b + (β / b) * Z),
   (1 - Z ^ 2) * (Z + γ * lorenz96Energy X Y - 1) - η * Z)

/-- For `η ≠ 0`, `multiscaleLorenz96FastField` equals `η` times `multiscaleLorenz96SlowField`. -/
theorem multiscaleLorenz96FastField_eq_smul_slowField {K J : ℕ} [NeZero K] [NeZero J]
    (b α β γ FX FY ε : ℝ) {η : ℝ} (hη : η ≠ 0)
    (X : ZMod K → ℝ) (Y : ZMod J × ZMod K → ℝ) (Z : ℝ) :
    multiscaleLorenz96FastField b α β γ FX FY ε η X Y Z =
      η • multiscaleLorenz96SlowField b α β γ FX FY ε η X Y Z := by
  ext <;> simp [multiscaleLorenz96FastField, multiscaleLorenz96SlowField, div_eq_mul_inv,
    mul_inv_cancel_left₀ hη, mul_assoc]

/-- The cyclic quadratic advection term in the Lorenz 96 slow subsystem conserves quadratic
energy: $\sum_{k \in \mathrm{ZMod}\,K} X_k X_{k-1}(X_{k+1} - X_{k-2}) = 0$. -/
theorem lorenz96_slow_advection_sum_eq_zero {K : ℕ} [NeZero K] (X : ZMod K → ℝ) :
    ∑ k : ZMod K, X k * (X (k - 1) * (X (k + 1) - X (k - 2))) = 0 := by
  have hshift : ∑ k : ZMod K, X k * (X (k - 1) * X (k + 1)) =
      ∑ k : ZMod K, X k * (X (k - 1) * X (k - 2)) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod K)) _ _ fun k ↦ ?_
    change X k * (X (k - 1) * X (k + 1)) = X (k + 1) * (X (k + 1 - 1) * X (k + 1 - 2))
    have h1 : k + 1 - 1 = k := by ring
    have h2 : k + 1 - 2 = k - 1 := by ring
    rw [h1, h2]
    ring
  have hsplit : ∑ k : ZMod K, X k * (X (k - 1) * (X (k + 1) - X (k - 2))) =
      (∑ k : ZMod K, X k * (X (k - 1) * X (k + 1))) -
        ∑ k : ZMod K, X k * (X (k - 1) * X (k - 2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

end Papers.arxiv_2604_12869
