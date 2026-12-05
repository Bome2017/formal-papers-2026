module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Hernández, "Completeness of the
   Klein-Gordon oscillator eigenfunctions via Hermite and Laguerre polynomials",
   arXiv:2605.21791 (v1), https://arxiv.org/abs/2605.21791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

/-!
# Shared Definitions and Bridge Lemmas for the Klein--Gordon Oscillator

Defines the standing oscillator scale `\lambda = \sqrt{m \omega}`, exact and paper-stated energy
spectra in 1D and 3D, the normalized 1D eigenfunctions `\psi_n`, the Feshbach--Villars two-component
spinor weights `(\phi_n, \chi_n)`, the normalized 3D radial eigenfunctions `R_{n_r, \ell}`, the full
3D eigenfunctions `\Psi_{n_r, \ell, m}`, and the `(N + 1)(N + 2) / 2` energy-level degeneracy
counting on `\mathbb{N} \times \mathbb{N} \times \mathbb{Z}`.

All definitions sit in a non-`@[expose]` `public section` paired with `_def` / evaluation API
lemmas and direct bridges to `TauCeti.hermiteFunction` and `Real.laguerreFun`.

## Main declarations

* `Papers.«arxiv-2605.21791».lambda`, `lambda_def`, `lambda_pos`, `sq_lambda`.
* `Papers.«arxiv-2605.21791».energySq1D`, `paperEnergySq1D`, `energy1D`,
  `principalQuantumNumber`, `energySq3D`, `paperEnergySq3D`, `energy3D`.
* `Papers.«arxiv-2605.21791».kgoEigenfun1D`, `kgoEigenfun1D_def`,
  `kgoEigenfun1D_eq_sqrt_mul_hermiteFunction`, `feshbachVillarsPhi`, `feshbachVillarsChi`.
* `Papers.«arxiv-2605.21791».kgoRadialEigenfun`, `kgoRadialEigenfun_def`,
  `kgoRadialEigenfun_zero`, `kgoRadialEigenfun_eq_sqrt_mul_laguerreFun`.
* `Papers.«arxiv-2605.21791».kgoEigenfun3D`, `kgoEigenfun3D_def`, `kgoEigenfun3D_zero`,
  `kgoEigenfun3D_of_ne_zero`, `kgoEigenfun3D_smul_sphere`.
* `Papers.«arxiv-2605.21791».levelStates`, `mem_levelStates_iff`, `card_levelStates`.

## Source correspondence

* `iopjournal-template.tex` (`arXiv:2605.21791v1`):
  - `\eqref{eq:spectrum-1D}`, `\eqref{eq:eigenfunction-1D}`, Feshbach--Villars (lines 168--207).
  - `\eqref{eq:quantization-3D}`, `\eqref{eq:spectrum-3D}`, `\eqref{eq:radial-eigenfunction}`,
    `\eqref{eq:full-eigenfunction-3D}`, degeneracy (lines 344--396, 583--588).

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2605.21791/Errata.lean` for the
sign/ordering and energy-shift discrepancies between `energySq1D`/`energySq3D` and
`paperEnergySq1D`/`paperEnergySq3D`.
-/

public section

noncomputable section

open MeasureTheory Metric Polynomial
open scoped Nat Real

namespace Papers.arxiv_2605_21791

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Oscillator Scale and Energy Spectra -/

/-- Oscillator inverse length scale `\lambda = \sqrt{m \omega}`. -/
def lambda (m ω : ℝ) : ℝ := Real.sqrt (m * ω)

/-- Definitional unfolding of `lambda`. -/
theorem lambda_def (m ω : ℝ) : lambda m ω = Real.sqrt (m * ω) := by
  unfold lambda
  rfl

/-- Strict positivity of `lambda m ω` when `0 < m` and `0 < ω`. -/
theorem lambda_pos {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) : 0 < lambda m ω := by
  rw [lambda_def]
  exact Real.sqrt_pos.mpr (mul_pos hm hω)

/-- Nonvanishing of `lambda m ω` when `0 < m` and `0 < ω`. -/
theorem lambda_ne_zero {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) : lambda m ω ≠ 0 :=
  (lambda_pos hm hω).ne'

/-- Exact square `(lambda m ω)^2 = m * ω` for `0 ≤ m` and `0 ≤ ω`. -/
@[simp]
theorem sq_lambda {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) : lambda m ω ^ 2 = m * ω := by
  rw [lambda_def]
  exact Real.sq_sqrt (mul_nonneg hm hω)

/-- Exact product `lambda m ω * lambda m ω = m * ω` for `0 ≤ m` and `0 ≤ ω`. -/
@[simp]
theorem lambda_mul_self {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) :
    lambda m ω * lambda m ω = m * ω := by
  rw [← sq, sq_lambda hm hω]

/-- Exact 1D Klein--Gordon oscillator squared energy `E_n^2 = m^2 + 2 n m \omega` solving
the expanded 1D equation `[-d^2/dx^2 + m^2 \omega^2 x^2 - m \omega]\psi = (E^2 - m^2)\psi`. -/
def energySq1D (m ω : ℝ) (n : ℕ) : ℝ := m ^ 2 + 2 * (n : ℝ) * m * ω

/-- Definitional unfolding of `energySq1D`. -/
theorem energySq1D_def (m ω : ℝ) (n : ℕ) :
    energySq1D m ω n = m ^ 2 + 2 * (n : ℝ) * m * ω := by
  unfold energySq1D
  rfl

/-- Energy-squared formula as literally written in the 1D spectrum equation of the paper:
`m^2 + m \omega (2n + 1)`. -/
def paperEnergySq1D (m ω : ℝ) (n : ℕ) : ℝ := m ^ 2 + m * ω * (2 * (n : ℝ) + 1)

/-- Definitional unfolding of `paperEnergySq1D`. -/
theorem paperEnergySq1D_def (m ω : ℝ) (n : ℕ) :
    paperEnergySq1D m ω n = m ^ 2 + m * ω * (2 * (n : ℝ) + 1) := by
  unfold paperEnergySq1D
  rfl

/-- Positive 1D energy branch `E_n = \sqrt{m^2 + 2 n m \omega}`. -/
def energy1D (m ω : ℝ) (n : ℕ) : ℝ := Real.sqrt (energySq1D m ω n)

/-- Definitional unfolding of `energy1D`. -/
theorem energy1D_def (m ω : ℝ) (n : ℕ) :
    energy1D m ω n = Real.sqrt (energySq1D m ω n) := by
  unfold energy1D
  rfl

/-- Strict positivity of `energy1D m ω n` for `0 < m` and `0 ≤ ω`. -/
theorem energy1D_pos {m ω : ℝ} (hm : 0 < m) (hω : 0 ≤ ω) (n : ℕ) : 0 < energy1D m ω n := by
  rw [energy1D_def, energySq1D_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Exact square of `energy1D`. -/
@[simp]
theorem sq_energy1D {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) (n : ℕ) :
    energy1D m ω n ^ 2 = energySq1D m ω n := by
  rw [energy1D_def, energySq1D_def]
  exact Real.sq_sqrt (by positivity)

/-- Three-dimensional principal quantum number `N = 2 n_r + \ell`. -/
def principalQuantumNumber (n_r ℓ : ℕ) : ℕ := 2 * n_r + ℓ

/-- Definitional unfolding of `principalQuantumNumber`. -/
theorem principalQuantumNumber_def (n_r ℓ : ℕ) :
    principalQuantumNumber n_r ℓ = 2 * n_r + ℓ := by
  unfold principalQuantumNumber
  rfl

/-- Exact 3D Klein--Gordon oscillator squared energy `E_N^2 = m^2 + 2 m \omega N` solving the
quantization condition `(E^2 - m^2 + 3 m \omega) / (2 m \omega) = N + 3/2`. -/
def energySq3D (m ω : ℝ) (N : ℕ) : ℝ := m ^ 2 + 2 * m * ω * (N : ℝ)

/-- Definitional unfolding of `energySq3D`. -/
theorem energySq3D_def (m ω : ℝ) (N : ℕ) :
    energySq3D m ω N = m ^ 2 + 2 * m * ω * (N : ℝ) := by
  unfold energySq3D
  rfl

/-- Energy-squared formula as literally written in the 3D spectrum equation of the paper:
`m^2 + m \omega (2N + 3)`. -/
def paperEnergySq3D (m ω : ℝ) (N : ℕ) : ℝ := m ^ 2 + m * ω * (2 * (N : ℝ) + 3)

/-- Definitional unfolding of `paperEnergySq3D`. -/
theorem paperEnergySq3D_def (m ω : ℝ) (N : ℕ) :
    paperEnergySq3D m ω N = m ^ 2 + m * ω * (2 * (N : ℝ) + 3) := by
  unfold paperEnergySq3D
  rfl

/-- Positive 3D energy branch `E_N = \sqrt{m^2 + 2 m \omega N}`. -/
def energy3D (m ω : ℝ) (N : ℕ) : ℝ := Real.sqrt (energySq3D m ω N)

/-- Definitional unfolding of `energy3D`. -/
theorem energy3D_def (m ω : ℝ) (N : ℕ) :
    energy3D m ω N = Real.sqrt (energySq3D m ω N) := by
  unfold energy3D
  rfl

/-- Strict positivity of `energy3D m ω N` for `0 < m` and `0 ≤ ω`. -/
theorem energy3D_pos {m ω : ℝ} (hm : 0 < m) (hω : 0 ≤ ω) (N : ℕ) : 0 < energy3D m ω N := by
  rw [energy3D_def, energySq3D_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Exact square of `energy3D`. -/
@[simp]
theorem sq_energy3D {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) (N : ℕ) :
    energy3D m ω N ^ 2 = energySq3D m ω N := by
  rw [energy3D_def, energySq3D_def]
  exact Real.sq_sqrt (by positivity)

/-! ### 2. 1D Eigenfunctions and Feshbach--Villars Components -/

/-- Physicist's Hermite polynomial `H_n(x) = 2^{n/2} He_n(\sqrt{2} x)`. -/
def physicistsHermite (n : ℕ) : ℝ[X] :=
  C (Real.sqrt 2 ^ n) * (Polynomial.map (algebraMap ℤ ℝ) (hermite n)).comp (C (Real.sqrt 2) * X)

/-- Evaluation of `physicistsHermite n` at `x : ℝ` in terms of `Polynomial.hermite n`. -/
theorem aeval_physicistsHermite_eq_hermite_real (n : ℕ) (x : ℝ) :
    aeval x (physicistsHermite n) = Real.sqrt 2 ^ n * aeval (Real.sqrt 2 * x) (hermite n) := by
  rw [physicistsHermite, aeval_def, eval₂_mul, eval₂_C, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X,
    eval₂_map, aeval_def]
  simp [Algebra.algebraMap_self]

/-- Normalized 1D Klein--Gordon oscillator eigenfunction
`\psi_n(x) = (\lambda / (\sqrt{\pi} 2^n n!))^{1/2} H_n(\lambda x) \exp(-\lambda^2 x^2 / 2)`. -/
def kgoEigenfun1D (m ω : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (lambda m ω / (Real.sqrt π * 2 ^ n * (n ! : ℝ))) *
    aeval (lambda m ω * x) (physicistsHermite n) *
    Real.exp (-(lambda m ω) ^ 2 * x ^ 2 / 2)

/-- Definitional unfolding of `kgoEigenfun1D`. -/
theorem kgoEigenfun1D_def (m ω : ℝ) (n : ℕ) (x : ℝ) :
    kgoEigenfun1D m ω n x =
      Real.sqrt (lambda m ω / (Real.sqrt π * 2 ^ n * (n ! : ℝ))) *
        aeval (lambda m ω * x) (physicistsHermite n) *
        Real.exp (-(lambda m ω) ^ 2 * x ^ 2 / 2) := by
  unfold kgoEigenfun1D
  rfl

/-- Exact bridge relating `kgoEigenfun1D` to the scaled `TauCeti.hermiteFunction`:
`\psi_n(x) = \sqrt{\lambda}\, h_n(\lambda x)`. -/
theorem kgoEigenfun1D_eq_sqrt_mul_hermiteFunction (m ω : ℝ) (n : ℕ) (x : ℝ) :
    kgoEigenfun1D m ω n x =
      Real.sqrt (lambda m ω) * TauCeti.hermiteFunction n (lambda m ω * x) := by
  have hlam : 0 ≤ lambda m ω := by
    rw [lambda_def]
    exact Real.sqrt_nonneg _
  have hnorm : Real.sqrt (lambda m ω / (Real.sqrt π * 2 ^ n * (n ! : ℝ))) * Real.sqrt 2 ^ n =
      Real.sqrt (lambda m ω) / Real.sqrt ((n ! : ℝ) * Real.sqrt π) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hlam,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp [hpi, hfac, h2]
  rw [kgoEigenfun1D_def, aeval_physicistsHermite_eq_hermite_real,
    TauCeti.hermiteFunction_def]
  have hexp : -(lambda m ω) ^ 2 * x ^ 2 / 2 = -((lambda m ω * x) ^ 2 / 2) := by ring
  rw [hexp, mul_comm (Real.sqrt 2) (lambda m ω * x)]
  calc
    Real.sqrt (lambda m ω / (Real.sqrt π * 2 ^ n * (n ! : ℝ))) *
        (Real.sqrt 2 ^ n * aeval (lambda m ω * x * Real.sqrt 2) (hermite n)) *
        Real.exp (-((lambda m ω * x) ^ 2 / 2))
      = (Real.sqrt (lambda m ω / (Real.sqrt π * 2 ^ n * (n ! : ℝ))) * Real.sqrt 2 ^ n) *
          aeval (lambda m ω * x * Real.sqrt 2) (hermite n) *
          Real.exp (-((lambda m ω * x) ^ 2 / 2)) := by ring
    _ = Real.sqrt (lambda m ω) / Real.sqrt ((n ! : ℝ) * Real.sqrt π) *
          aeval (lambda m ω * x * Real.sqrt 2) (hermite n) *
          Real.exp (-((lambda m ω * x) ^ 2 / 2)) := by rw [hnorm]
    _ = _ := by ring

/-- Upper Feshbach--Villars component `\phi_n(x) = \frac{1}{2}(1 + E^{-1}) \psi_n(x)`. -/
def feshbachVillarsPhi (m ω : ℝ) (n : ℕ) (E x : ℝ) : ℝ :=
  (1 + E⁻¹) / 2 * kgoEigenfun1D m ω n x

/-- Definitional unfolding of `feshbachVillarsPhi`. -/
theorem feshbachVillarsPhi_def (m ω : ℝ) (n : ℕ) (E x : ℝ) :
    feshbachVillarsPhi m ω n E x = (1 + E⁻¹) / 2 * kgoEigenfun1D m ω n x := by
  unfold feshbachVillarsPhi
  rfl

/-- Lower Feshbach--Villars component `\chi_n(x) = \frac{1}{2}(1 - E^{-1}) \psi_n(x)`. -/
def feshbachVillarsChi (m ω : ℝ) (n : ℕ) (E x : ℝ) : ℝ :=
  (1 - E⁻¹) / 2 * kgoEigenfun1D m ω n x

/-- Definitional unfolding of `feshbachVillarsChi`. -/
theorem feshbachVillarsChi_def (m ω : ℝ) (n : ℕ) (E x : ℝ) :
    feshbachVillarsChi m ω n E x = (1 - E⁻¹) / 2 * kgoEigenfun1D m ω n x := by
  unfold feshbachVillarsChi
  rfl

/-- Sum of the Feshbach--Villars components recovers the scalar wavefunction:
`\phi_n(x) + \chi_n(x) = \psi_n(x)`. -/
@[simp]
theorem feshbachVillarsPhi_add_chi (m ω : ℝ) (n : ℕ) (E x : ℝ) :
    feshbachVillarsPhi m ω n E x + feshbachVillarsChi m ω n E x = kgoEigenfun1D m ω n x := by
  rw [feshbachVillarsPhi_def, feshbachVillarsChi_def]
  ring

/-- Difference of the Feshbach--Villars components: `\phi_n(x) - \chi_n(x) = E^{-1} \psi_n(x)`. -/
@[simp]
theorem feshbachVillarsPhi_sub_chi (m ω : ℝ) (n : ℕ) (E x : ℝ) :
    feshbachVillarsPhi m ω n E x - feshbachVillarsChi m ω n E x = E⁻¹ * kgoEigenfun1D m ω n x := by
  rw [feshbachVillarsPhi_def, feshbachVillarsChi_def]
  ring

/-! ### 3. 3D Radial and Full Eigenfunctions -/

/-- Normalized 3D Klein--Gordon oscillator radial eigenfunction
`R_{n_r, \ell}(r) = \sqrt{2 \lambda^{2\ell + 3} n_r! / \Gamma(n_r + \ell + 3/2)}
r^{\ell + 1} e^{-\lambda^2 r^2 / 2} L_{n_r}^{(\ell + 1/2)}(\lambda^2 r^2)`. -/
def kgoRadialEigenfun (m ω : ℝ) (n_r ℓ : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
      Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
    r ^ (ℓ + 1) * Real.exp (-(lambda m ω) ^ 2 * r ^ 2 / 2) *
    (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r ^ 2)

/-- Definitional unfolding of `kgoRadialEigenfun`. -/
theorem kgoRadialEigenfun_def (m ω : ℝ) (n_r ℓ : ℕ) (r : ℝ) :
    kgoRadialEigenfun m ω n_r ℓ r =
      Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
          Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
        r ^ (ℓ + 1) * Real.exp (-(lambda m ω) ^ 2 * r ^ 2 / 2) *
        (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r ^ 2) := by
  unfold kgoRadialEigenfun
  rfl

/-- Boundary vanishing `R_{n_r, \ell}(0) = 0`. -/
@[simp]
theorem kgoRadialEigenfun_zero (m ω : ℝ) (n_r ℓ : ℕ) :
    kgoRadialEigenfun m ω n_r ℓ 0 = 0 := by
  rw [kgoRadialEigenfun_def, zero_pow (Nat.succ_ne_zero ℓ)]
  ring

/-- Bridge relating `kgoRadialEigenfun` on `(0, \infty)` to `Real.laguerreFun` under the
quadratic change of variables `\rho = \lambda^2 r^2`:
`R_{n_r, \ell}(r) = \sqrt{2 \lambda^2 r}\, \varphi_{n_r}^{(\ell + 1/2)}(\lambda^2 r^2)`. -/
theorem kgoRadialEigenfun_eq_sqrt_mul_laguerreFun {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (n_r ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    kgoRadialEigenfun m ω n_r ℓ r =
      Real.sqrt (2 * lambda m ω ^ 2 * r) *
        Real.laguerreFun ((ℓ : ℝ) + 1 / 2) n_r (lambda m ω ^ 2 * r ^ 2) := by
  have hlam : 0 < lambda m ω := lambda_pos hm hω
  have hρ : 0 < lambda m ω ^ 2 * r ^ 2 := mul_pos (sq_pos_of_pos hlam) (sq_pos_of_pos hr)
  have hΓ : 0 < Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hgam_arg : (n_r : ℝ) + ((ℓ : ℝ) + 1 / 2) + 1 = (n_r : ℝ) + (ℓ : ℝ) + 3 / 2 := by ring
  have hrpow : (lambda m ω ^ 2 * r ^ 2) ^ (((ℓ : ℝ) + 1 / 2) / 2) =
      lambda m ω ^ ((ℓ : ℝ) + 1 / 2) * r ^ ((ℓ : ℝ) + 1 / 2) := by
    rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast (lambda m ω) 2,
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hlam.le, ← Real.rpow_mul hr.le]
    congr 2 <;> ring
  have hlam_pow : Real.sqrt (lambda m ω ^ (2 * ℓ + 3)) =
      lambda m ω * lambda m ω ^ ((ℓ : ℝ) + 1 / 2) := by
    have hs : (lambda m ω * lambda m ω ^ ((ℓ : ℝ) + 1 / 2)) ^ 2 =
        lambda m ω ^ (2 * ℓ + 3) := by
      rw [mul_pow, ← Real.rpow_natCast (lambda m ω ^ ((ℓ : ℝ) + 1 / 2)) 2,
        ← Real.rpow_mul hlam.le, ← Real.rpow_natCast (lambda m ω) 2,
        ← Real.rpow_natCast (lambda m ω) (2 * ℓ + 3), ← Real.rpow_add hlam]
      congr 1
      push_cast
      ring
    rw [← hs, Real.sqrt_sq (mul_nonneg hlam.le (Real.rpow_nonneg hlam.le _))]
  have hsq2 : Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
        Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) =
      Real.sqrt 2 * (lambda m ω * lambda m ω ^ ((ℓ : ℝ) + 1 / 2)) *
        Real.sqrt ((n_r ! : ℝ) / Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) := by
    rw [show 2 * lambda m ω ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
        Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2) =
        2 * lambda m ω ^ (2 * ℓ + 3) * ((n_r ! : ℝ) / Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2))
        by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, hlam_pow]
  have hsqrt_jac : Real.sqrt (2 * lambda m ω ^ 2 * r) =
      Real.sqrt 2 * lambda m ω * r ^ (1 / 2 : ℝ) := by
    rw [show 2 * lambda m ω ^ 2 * r = (2 * lambda m ω ^ 2) * r by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
      Real.sqrt_sq hlam.le, Real.sqrt_eq_rpow r]
  have hr_comb : r ^ (1 / 2 : ℝ) * r ^ ((ℓ : ℝ) + 1 / 2) = r ^ (ℓ + 1) := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast r (ℓ + 1)]
    congr 1
    push_cast
    ring
  rw [kgoRadialEigenfun_def, Real.laguerreFun_def, Polynomial.unitLaguerrePoly_def,
    Polynomial.eval_mul, Polynomial.eval_C, hgam_arg, hsq2, hrpow, hsqrt_jac]
  calc
    Real.sqrt 2 * (lambda m ω * lambda m ω ^ ((ℓ : ℝ) + 1 / 2)) *
        Real.sqrt ((n_r ! : ℝ) / Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
        r ^ (ℓ + 1) * Real.exp (-(lambda m ω) ^ 2 * r ^ 2 / 2) *
        (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r ^ 2)
      = Real.sqrt 2 * lambda m ω * (r ^ (1 / 2 : ℝ) * r ^ ((ℓ : ℝ) + 1 / 2)) *
          Real.sqrt ((n_r ! : ℝ) / Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
          lambda m ω ^ ((ℓ : ℝ) + 1 / 2) * Real.exp (-(lambda m ω ^ 2 * r ^ 2) / 2) *
          (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r ^ 2) := by
            rw [hr_comb]
            ring
    _ = _ := by ring

/-- Full 3D Klein--Gordon oscillator eigenfunction
`\Psi_{n_r, \ell, m}(r) = r^{-1} R_{n_r, \ell}(r) Y_\ell^m(\hat{r})` on `\mathbb{R}^3`, extended by
`0` at the origin. -/
def kgoEigenfun3D (m ω : ℝ) (n_r ℓ : ℕ) (m_mag : ℤ) (x : E3) : ℂ :=
  if hx : x = 0 then 0
  else ((‖x‖⁻¹ * kgoRadialEigenfun m ω n_r ℓ ‖x‖ : ℝ) : ℂ) *
    SphericalHarmonic.sphereHarmonic3D ℓ m_mag
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩

/-- Definitional unfolding of `kgoEigenfun3D`. -/
theorem kgoEigenfun3D_def (m ω : ℝ) (n_r ℓ : ℕ) (m_mag : ℤ) (x : E3) :
    kgoEigenfun3D m ω n_r ℓ m_mag x =
      if hx : x = 0 then 0
      else ((‖x‖⁻¹ * kgoRadialEigenfun m ω n_r ℓ ‖x‖ : ℝ) : ℂ) *
        SphericalHarmonic.sphereHarmonic3D ℓ m_mag
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
  unfold kgoEigenfun3D
  rfl

/-- Value of `kgoEigenfun3D` at the origin. -/
@[simp]
theorem kgoEigenfun3D_zero (m ω : ℝ) (n_r ℓ : ℕ) (m_mag : ℤ) :
    kgoEigenfun3D m ω n_r ℓ m_mag 0 = 0 := by
  rw [kgoEigenfun3D_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Value of `kgoEigenfun3D` away from the origin. -/
theorem kgoEigenfun3D_of_ne_zero (m ω : ℝ) (n_r ℓ : ℕ) (m_mag : ℤ) {x : E3} (hx : x ≠ 0) :
    kgoEigenfun3D m ω n_r ℓ m_mag x =
      ((‖x‖⁻¹ * kgoRadialEigenfun m ω n_r ℓ ‖x‖ : ℝ) : ℂ) *
        SphericalHarmonic.sphereHarmonic3D ℓ m_mag
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
  rw [kgoEigenfun3D_def]
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- Evaluation of `kgoEigenfun3D` in spherical coordinates `x = r \cdot \hat{x}` (`0 < r`). -/
@[simp]
theorem kgoEigenfun3D_smul_sphere (m ω : ℝ) (n_r ℓ : ℕ) (m_mag : ℤ)
    {r : ℝ} (hr : 0 < r) (u : S2) :
    kgoEigenfun3D m ω n_r ℓ m_mag (r • (u : E3)) =
      ((r⁻¹ * kgoRadialEigenfun m ω n_r ℓ r : ℝ) : ℂ) *
        SphericalHarmonic.sphereHarmonic3D ℓ m_mag u := by
  have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hnorm : ‖r • (u : E3)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
  have hne : r • (u : E3) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [hnorm, norm_zero] at this
    exact hr.ne' this
  have hdir : (⟨‖r • (u : E3)‖⁻¹ • (r • (u : E3)),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hne)⟩ : S2) = u := by
    ext i
    simp [hnorm, smul_smul, hr.ne']
  rw [kgoEigenfun3D_of_ne_zero m ω n_r ℓ m_mag hne, hdir, hnorm]

/-! ### 4. 3D Energy-Level Degeneracy Combinatorics -/

/-- Finite set of valid 3D quantum-number triples `(n_r, \ell, m)` with fixed principal quantum
number `N = 2 n_r + \ell` and `|m| \le \ell`. -/
def levelStates (N : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    fun t ↦ 2 * t.1 + t.2.1 = N ∧ |t.2.2| ≤ (t.2.1 : ℤ)

/-- Membership criterion for `levelStates N`. -/
@[simp]
theorem mem_levelStates_iff {N : ℕ} {t : ℕ × ℕ × ℤ} :
    t ∈ levelStates N ↔ 2 * t.1 + t.2.1 = N ∧ |t.2.2| ≤ (t.2.1 : ℤ) := by
  unfold levelStates
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_Icc]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨hN, hm⟩
    refine ⟨⟨by omega, by omega, ?_⟩, hN, hm⟩
    have hle : |t.2.2| ≤ (N : ℤ) := hm.trans (by exact_mod_cast (by omega : t.2.1 ≤ N))
    exact abs_le.mp hle

private lemma card_levelStates_eq_sum (N : ℕ) :
    (levelStates N).card =
      ∑ n_r ∈ Finset.range (N / 2 + 1), (2 * (N - 2 * n_r) + 1) := by
  let S : ℕ → Finset (ℕ × ℕ × ℤ) := fun n_r ↦
    (Finset.Icc (-(N - 2 * n_r : ℤ)) (N - 2 * n_r : ℤ)).image fun m ↦ (n_r, N - 2 * n_r, m)
  have hdisj : (Finset.range (N / 2 + 1) : Set ℕ).PairwiseDisjoint S := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x ha hb
    rcases Finset.mem_image.mp ha with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨m₂, _, h⟩
    exact hab (by simpa using (congrArg Prod.fst h).symm)
  have heq : levelStates N = (Finset.range (N / 2 + 1)).biUnion S := by
    ext ⟨n_r, ℓ, m⟩
    rw [mem_levelStates_iff, Finset.mem_biUnion]
    dsimp only
    constructor
    · rintro ⟨hN, hm⟩
      refine ⟨n_r, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
      have hℓ : ℓ = N - 2 * n_r := by omega
      have hma := abs_le.mp hm
      refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      ext <;> simp [hℓ]
    · rintro ⟨k, hk, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨m', hm', he⟩
      rcases Prod.ext_iff.mp he with ⟨rfl, he'⟩
      rcases Prod.ext_iff.mp he' with ⟨rfl, rfl⟩
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hm'
      dsimp only
      refine ⟨by omega, abs_le.mpr ⟨by omega, by omega⟩⟩
  rw [heq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun n_r hn_r ↦ ?_
  rw [Finset.mem_range] at hn_r
  dsimp only [S]
  rw [Finset.card_image_of_injective _ (fun m₁ m₂ h ↦ by simpa using h), Int.card_Icc]
  omega

/-- **3D KGO level degeneracy**: the number of independent states `(n_r, \ell, m)` with fixed
principal quantum number `N = 2 n_r + \ell` and `|m| \le \ell` equals `(N + 1)(N + 2) / 2`. -/
theorem card_levelStates (N : ℕ) : (levelStates N).card = (N + 1) * (N + 2) / 2 := by
  rw [card_levelStates_eq_sum]
  induction N using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more N ih _ =>
    have hsplit : Finset.range ((N + 2) / 2 + 1) =
        insert 0 ((Finset.range (N / 2 + 1)).map
          ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      cases k with
      | zero => simp
      | succ k => simp
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.mul_zero, Nat.sub_zero]
    have hshift : ∑ x ∈ Finset.range (N / 2 + 1), (2 * (N + 2 - 2 * x.succ) + 1) =
        ∑ x ∈ Finset.range (N / 2 + 1), (2 * (N - 2 * x) + 1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have : N + 2 - 2 * x.succ = N - 2 * x := by omega
      rw [this]
    rw [hshift, ih]
    have hdiv : 2 ∣ (N + 1) * (N + 2) := (Nat.even_mul_succ_self (N + 1)).two_dvd
    have hmul := Nat.mul_div_cancel' hdiv
    symm
    refine Nat.div_eq_of_eq_mul_left zero_lt_two ?_
    nlinarith [hmul]

end Papers.arxiv_2605_21791
