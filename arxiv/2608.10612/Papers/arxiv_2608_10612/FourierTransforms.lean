module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2608_10612.APrioriBounds
public import Papers.arxiv_2608_10612.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuum Fourier Transforms, Microscopic Time Derivatives, and Uniform Bounds

Formalization of Section 3.2 and the derivative/norm estimates of Section 4 of *Morrey's
Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`):
continuum Fourier transforms `(3.5)`, auxiliary kernel `E(z)` and virial tensor `v_{Njk}^{αβ}`,
exact microscopic time derivatives `(3.7)`, the 2-particle sign counterexample to `(3.7)_2`,
Ergodic Hypothesis `\label{assump:ergodic}` (`(3.8)`), `y`-Fréchet derivatives, and uniform bounds.

## Main declarations

* `Papers.«arxiv-2608.10612».fourierContinuumMass`,
  `Papers.«arxiv-2608.10612».fourierContinuumMomentum`,
  `Papers.«arxiv-2608.10612».fourierContinuumEnergy`: continuum Fourier transforms `(3.5)`.
* `Papers.«arxiv-2608.10612».morreyE`, `Papers.«arxiv-2608.10612».norm_morreyE_imag_le`,
  `Papers.«arxiv-2608.10612».exp_sub_exp_eq_morreyE`, `Papers.«arxiv-2608.10612».virialTensor`.
* `Papers.«arxiv-2608.10612».fourierMassDiscrete_hasDerivAt`,
  `Papers.«arxiv-2608.10612».fourierMomentumDiscrete_hasDerivAt`,
  `Papers.«arxiv-2608.10612».fourierEnergyDiscrete_hasDerivAt`,
  `Papers.«arxiv-2608.10612».errata_3_7_sign_counterexample`: `(3.7)` and counterexample.
* `Papers.«arxiv-2608.10612».ErgodicHypothesis`: Assumption 3 (`\label{assump:ergodic}`, `(3.8)`).
* `Papers.«arxiv-2608.10612».fourierMassYDeriv`, `Papers.«arxiv-2608.10612».fourierMomentumYDeriv`,
  `Papers.«arxiv-2608.10612».fourierMassYDeriv2`,
  `Papers.«arxiv-2608.10612».norm_fourierMassDiscrete_le`,
  `Papers.«arxiv-2608.10612».norm_fourierMomentumDiscrete_le`,
  `Papers.«arxiv-2608.10612».norm_fourierMassDiscreteDeriv_le`,
  `Papers.«arxiv-2608.10612».norm_fourierMomentumDiscreteDeriv_le`,
  `Papers.«arxiv-2608.10612».norm_fourierMassYDeriv_le`,
  `Papers.«arxiv-2608.10612».norm_fourierMomentumYDeriv_le`,
  `Papers.«arxiv-2608.10612».norm_fourierMassYDeriv2_le`: `y`-derivatives and uniform bounds.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - `(3.5)`–`(3.8)` (lines 867–962): `fourierContinuumMass` through `ErgodicHypothesis`.
  - Section 4 uniform bounds (lines 967–1016): `fourierMassYDeriv` through
    `norm_fourierMassYDeriv2_le`.

## Formalization notes

* `(3.7)_2` (lines 898–899, 974–975) prints `+` on the virial term instead of `-`
  (`errata_3_7_sign_counterexample`).
* `(3.7)_3` (lines 900–902, 976–978) prints `+` on interaction work instead of `-`, pulls `∑_α`
  outside the kinetic-potential flux, swaps `y^β` to `y^α` in work, and prints `k=1` in line 976.
  See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_10612

open Bornology Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Continuum Fourier Transforms `(3.5)` and Auxiliary Kernel `E(z)` -/

/-- Continuum spatial Fourier transform of mass `∫ exp(i ⟨x, y⟩) ρ(t, x) dx`. -/
def fourierContinuumMass (ρ : ℝ → Space3 → ℝ) (t : ℝ) (y : Space3) : ℂ :=
  ∫ x : Space3, Complex.exp (Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) * (ρ t x : ℂ)

theorem fourierContinuumMass_def (ρ : ℝ → Space3 → ℝ) (t : ℝ) (y : Space3) :
    fourierContinuumMass ρ t y =
      ∫ x : Space3, Complex.exp (Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) * (ρ t x : ℂ) := rfl

/-- Continuum spatial Fourier transform of momentum `∫ exp(i ⟨x, y⟩) u^α(t, x) ρ(t, x) dx`. -/
def fourierContinuumMomentum (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3) (α : Fin 3)
    (t : ℝ) (y : Space3) : ℂ :=
  ∫ x : Space3, Complex.exp (Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) * ((u t x α * ρ t x : ℝ) : ℂ)

theorem fourierContinuumMomentum_def (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3) (α : Fin 3)
    (t : ℝ) (y : Space3) : fourierContinuumMomentum ρ u α t y =
      ∫ x : Space3, Complex.exp (Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) *
        ((u t x α * ρ t x : ℝ) : ℂ) := rfl

/-- Continuum spatial Fourier transform of energy density `∫ exp(i ⟨x, y⟩) e_dens(t, x) dx`. -/
def fourierContinuumEnergy (eDens : ℝ → Space3 → ℝ) (t : ℝ) (y : Space3) : ℂ :=
  ∫ x : Space3, Complex.exp (Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) * (eDens t x : ℂ)

theorem fourierContinuumEnergy_def (eDens : ℝ → Space3 → ℝ) (t : ℝ) (y : Space3) :
    fourierContinuumEnergy eDens t y =
      ∫ x : Space3, Complex.exp (Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) * (eDens t x : ℂ) := rfl

/-- Auxiliary difference-quotient kernel `E(z) = (e^z - 1) / z` for `z ≠ 0` and `E(0) = 1`. -/
def morreyE (z : ℂ) : ℂ := if z = 0 then 1 else (Complex.exp z - 1) / z

theorem morreyE_def (z : ℂ) : morreyE z = if z = 0 then 1 else (Complex.exp z - 1) / z := rfl

@[simp]
theorem morreyE_zero : morreyE 0 = 1 := by
  rw [morreyE_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem morreyE_of_ne_zero {z : ℂ} (hz : z ≠ 0) : morreyE z = (Complex.exp z - 1) / z := by
  rw [morreyE_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

/-- Exponential difference factorization `e^{ib} - e^{ia} = i (b - a) e^{ia} E(i (b - a))`. -/
theorem exp_sub_exp_eq_morreyE (a b : ℝ) :
    Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ)) =
      Complex.I * ((b - a : ℝ) : ℂ) * Complex.exp (Complex.I * (a : ℂ)) *
        morreyE (Complex.I * ((b - a : ℝ) : ℂ)) := by
  by_cases h : b = a
  · subst h; simp
  · have hba : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)
    have hne : Complex.I * ((b - a : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hba
    have hexp : Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [morreyE_of_ne_zero hne, hexp]; field_simp [hne, hba]

/-- Uniform bound `‖E(i r)‖ ≤ 1` for all `r : ℝ`. -/
theorem norm_morreyE_imag_le (r : ℝ) : ‖morreyE (Complex.I * (r : ℂ))‖ ≤ 1 := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hne : Complex.I * (r : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr)
    rw [morreyE_of_ne_zero hne, norm_div, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact div_le_one_of_le₀
      (by simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := r))
      (abs_nonneg r)

/-- Microscopic virial stress tensor `v_{Njk}^{αβ}` between distinct particles `j ≠ k`. -/
def virialTensor {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (x : Config3 N) (j k : Fin N)
    (α β : Fin 3) : ℝ :=
  (K / 2) * (‖x k - x j‖ / ε) * Φ' (‖x k - x j‖ / ε) *
    ((x k α - x j α) * (x k β - x j β) / ‖x k - x j‖ ^ 2)

theorem virialTensor_def {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (x : Config3 N) (j k : Fin N)
    (α β : Fin 3) : virialTensor K ε Φ' x j k α β = (K / 2) * (‖x k - x j‖ / ε) *
      Φ' (‖x k - x j‖ / ε) * ((x k α - x j α) * (x k β - x j β) / ‖x k - x j‖ ^ 2) := rfl

private lemma virialTensor_symm_particles {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (x : Config3 N)
    (j k : Fin N) (α β : Fin 3) :
    virialTensor K ε Φ' x k j α β = virialTensor K ε Φ' x j k α β := by
  simp only [virialTensor_def, norm_sub_rev (x j) (x k)]; ring

/-! ### 2. Microscopic Time Derivatives `(3.7)` and Ergodic Hypothesis `(3.8)` -/

/-- Exact RHS of `(3.7)_1` evaluated at microstate `(x, u)`. -/
def fourierMassDiscreteDeriv {N : ℕ} (mN : ℝ) (x u : Config3 N) (y : Space3) : ℂ :=
  ∑ α : Fin 3, Complex.I * (y α : ℂ) * fourierMomentumDiscrete mN x u α y

theorem fourierMassDiscreteDeriv_def {N : ℕ} (mN : ℝ) (x u : Config3 N) (y : Space3) :
    fourierMassDiscreteDeriv mN x u y =
      ∑ α : Fin 3, Complex.I * (y α : ℂ) * fourierMomentumDiscrete mN x u α y := rfl

/-- Exact (sign-repaired) RHS of `(3.7)_2` evaluated at microstate `(x, u)`. -/
def fourierMomentumDiscreteDeriv {N : ℕ} (mN K ε : ℝ) (Φ' : ℝ → ℝ) (x u : Config3 N)
    (α : Fin 3) (y : Space3) : ℂ :=
  ∑ β : Fin 3, Complex.I * (y β : ℂ) * ((mN : ℂ) *
    (∑ j : Fin N, (u j α * u j β : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) -
      ∑ j : Fin N, Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
        ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
          (virialTensor K ε Φ' x j k α β : ℂ)))

theorem fourierMomentumDiscreteDeriv_def {N : ℕ} (mN K ε : ℝ) (Φ' : ℝ → ℝ) (x u : Config3 N)
    (α : Fin 3) (y : Space3) : fourierMomentumDiscreteDeriv mN K ε Φ' x u α y =
      ∑ β : Fin 3, Complex.I * (y β : ℂ) * ((mN : ℂ) *
        (∑ j : Fin N, (u j α * u j β : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) -
          ∑ j : Fin N, Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
            ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
              (virialTensor K ε Φ' x j k α β : ℂ))) := rfl

/-- Exact (sign- and index-repaired) RHS of `(3.7)_3` evaluated at microstate `(x, u)`. -/
def fourierEnergyDiscreteDeriv {N : ℕ} (mN K ε : ℝ) (Φ Φ' : ℝ → ℝ) (x u : Config3 N)
    (y : Space3) : ℂ :=
  ∑ β : Fin 3, Complex.I * (y β : ℂ) * (((mN / 2 : ℝ) : ℂ) * ∑ j : Fin N,
    (u j β : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
      ((‖u j‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase j, Φ (‖x k - x j‖ / ε) : ℝ) : ℂ)) -
  ∑ α : Fin 3, ∑ β : Fin 3, Complex.I * (y β : ℂ) * ((mN : ℂ) * ∑ j : Fin N,
    (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
      ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
        (virialTensor K ε Φ' x j k α β : ℂ))

theorem fourierEnergyDiscreteDeriv_def {N : ℕ} (mN K ε : ℝ) (Φ Φ' : ℝ → ℝ) (x u : Config3 N)
    (y : Space3) : fourierEnergyDiscreteDeriv mN K ε Φ Φ' x u y =
      ∑ β : Fin 3, Complex.I * (y β : ℂ) * (((mN / 2 : ℝ) : ℂ) * ∑ j : Fin N,
        (u j β : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
          ((‖u j‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase j, Φ (‖x k - x j‖ / ε) : ℝ) : ℂ)) -
      ∑ α : Fin 3, ∑ β : Fin 3, Complex.I * (y β : ℂ) * ((mN : ℂ) * ∑ j : Fin N,
        (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
          ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
            (virialTensor K ε Φ' x j k α β : ℂ)) := rfl

/-- Ergodic Hypothesis (Assumption 3, `(3.8a)`–`(3.8c)`): for each `(t, y)`, the time derivatives
of the continuum mass, momentum, and energy Fourier transforms equal the `N → ∞` limits of the
normalized constrained-manifold phase averages of `∂_t F(D_N^γ)` over `M_N(t)`. Here `e` is the
specific total energy as in `(3.1c)`, so the energy density entering `(3.5)` is `e * ρ`. -/
def ErgodicHypothesis (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (K : ℝ) (Φ Φ' : ℝ → ℝ)
    (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3) (e : ℝ → Space3 → ℝ) : Prop :=
  let μ (N : ℕ) (t : ℝ) :=
    constrainedPhaseMeasure N (ν N) (mN N) K (ε N) Φ (R N) (ρ t) (u t) (e t)
  (∀ t y, ∃ d₁ : ℂ, HasDerivAt (fun τ ↦ fourierContinuumMass ρ τ y) d₁ t ∧
    Tendsto (fun N ↦ ∫ p : PhaseEuc N, fourierMassDiscreteDeriv (mN N)
      (phaseEucToPhase3 N p).1 (phaseEucToPhase3 N p).2 y ∂((μ N t Set.univ)⁻¹ • μ N t))
      atTop (𝓝 d₁)) ∧
  (∀ α t y, ∃ d₂ : ℂ, HasDerivAt (fun τ ↦ fourierContinuumMomentum ρ u α τ y) d₂ t ∧
    Tendsto (fun N ↦ ∫ p : PhaseEuc N, fourierMomentumDiscreteDeriv (mN N) K (ε N) Φ'
      (phaseEucToPhase3 N p).1 (phaseEucToPhase3 N p).2 α y ∂((μ N t Set.univ)⁻¹ • μ N t))
      atTop (𝓝 d₂)) ∧
  (∀ t y, ∃ d₃ : ℂ, HasDerivAt (fun τ ↦ fourierContinuumEnergy (fun s z ↦ e s z * ρ s z) τ y) d₃ t
    ∧ Tendsto (fun N ↦ ∫ p : PhaseEuc N, fourierEnergyDiscreteDeriv (mN N) K (ε N) Φ Φ'
      (phaseEucToPhase3 N p).1 (phaseEucToPhase3 N p).2 y ∂((μ N t Set.univ)⁻¹ • μ N t))
      atTop (𝓝 d₃))

@[simp, grind =]
theorem ergodicHypothesis_iff (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (K : ℝ) (Φ Φ' : ℝ → ℝ) (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3)
    (e : ℝ → Space3 → ℝ) : ErgodicHypothesis ν R mN ε K Φ Φ' ρ u e ↔
      let μ (N : ℕ) (t : ℝ) :=
        constrainedPhaseMeasure N (ν N) (mN N) K (ε N) Φ (R N) (ρ t) (u t) (e t)
      (∀ t y, ∃ d₁ : ℂ, HasDerivAt (fun τ ↦ fourierContinuumMass ρ τ y) d₁ t ∧
        Tendsto (fun N ↦ ∫ p : PhaseEuc N, fourierMassDiscreteDeriv (mN N)
          (phaseEucToPhase3 N p).1 (phaseEucToPhase3 N p).2 y ∂((μ N t Set.univ)⁻¹ • μ N t))
          atTop (𝓝 d₁)) ∧
      (∀ α t y, ∃ d₂ : ℂ, HasDerivAt (fun τ ↦ fourierContinuumMomentum ρ u α τ y) d₂ t ∧
        Tendsto (fun N ↦ ∫ p : PhaseEuc N, fourierMomentumDiscreteDeriv (mN N) K (ε N) Φ'
          (phaseEucToPhase3 N p).1 (phaseEucToPhase3 N p).2 α y ∂((μ N t Set.univ)⁻¹ • μ N t))
          atTop (𝓝 d₂)) ∧
      (∀ t y, ∃ d₃ : ℂ, HasDerivAt (fun τ ↦ fourierContinuumEnergy (fun s z ↦ e s z * ρ s z) τ y)
        d₃ t ∧ Tendsto (fun N ↦ ∫ p : PhaseEuc N, fourierEnergyDiscreteDeriv (mN N) K (ε N) Φ Φ'
          (phaseEucToPhase3 N p).1 (phaseEucToPhase3 N p).2 y ∂((μ N t Set.univ)⁻¹ • μ N t))
          atTop (𝓝 d₃)) := Iff.rfl

private lemma inner_eq_sum_fin3 (v w : Space3) : ⟪v, w⟫_ℝ = ∑ α : Fin 3, v α * w α := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma hasDerivAt_exp_I_inner {f : ℝ → Space3} {f' : Space3} {t : ℝ}
    (hf : HasDerivAt f f' t) (y : Space3) :
    HasDerivAt (fun τ ↦ Complex.exp (Complex.I * ((⟪f τ, y⟫_ℝ : ℝ) : ℂ)))
      (Complex.I * ((⟪f', y⟫_ℝ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((⟪f t, y⟫_ℝ : ℝ) : ℂ))) t := by
  simpa [mul_comm, mul_assoc, mul_left_comm] using
    (((by simpa using hf.inner ℝ (hasDerivAt_const t y) :
      HasDerivAt (fun τ ↦ ⟪f τ, y⟫_ℝ) ⟪f', y⟫_ℝ t).ofReal_comp).const_mul Complex.I).cexp

private lemma hasDerivAt_coord {f : ℝ → Space3} {f' : Space3} {t : ℝ}
    (hf : HasDerivAt f f' t) (α : Fin 3) : HasDerivAt (fun τ ↦ f τ α) (f' α) t := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp_hasDerivAt t hf

private lemma sum_mul_inner_exp {N : ℕ} (w : Fin N → ℂ) (v x : Config3 N) (y : Space3) :
    ∑ j : Fin N, w j * (Complex.I * ((⟪v j, y⟫_ℝ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) =
      ∑ β : Fin 3, Complex.I * (y β : ℂ) * ∑ j : Fin N, w j * (v j β : ℂ) *
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) := by
  symm; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_eq_sum_fin3 (v j) y, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by push_cast; ring

private lemma virial_exp_diff_identity {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (x : Config3 N)
    (y : Space3) (α : Fin 3) {j k : Fin N} (hkj : x k - x j ≠ 0) :
    ((K / ε : ℝ) : ℂ) * ((Φ' (‖x k - x j‖ / ε) / ‖x k - x j‖ : ℝ) : ℂ) *
      ((x k α - x j α : ℝ) : ℂ) * (Complex.exp (Complex.I * ((⟪x k, y⟫_ℝ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) =
      ∑ β : Fin 3, Complex.I * (y β : ℂ) * (2 : ℂ) *
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
        morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
        (virialTensor K ε Φ' x j k α β : ℂ) := by
  have hr : ‖x k - x j‖ ≠ 0 := norm_ne_zero_iff.mpr hkj
  rw [exp_sub_exp_eq_morreyE (⟪x j, y⟫_ℝ) (⟪x k, y⟫_ℝ), ← inner_sub_left (x k) (x j) y,
    inner_eq_sum_fin3 (x k - x j) y]
  simp only [PiLp.sub_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [virialTensor_def]; push_cast; field_simp [hr]

private lemma symm_exp_morreyE_virial {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (x : Config3 N)
    (y : Space3) (α β : Fin 3) (j k : Fin N) :
    Complex.exp (Complex.I * ((⟪x k, y⟫_ℝ : ℝ) : ℂ)) *
        morreyE (Complex.I * ((⟪x j - x k, y⟫_ℝ : ℝ) : ℂ)) *
        (virialTensor K ε Φ' x k j α β : ℂ) =
      Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
        morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
        (virialTensor K ε Φ' x j k α β : ℂ) := by
  rw [virialTensor_symm_particles]; congr 1
  by_cases h : ⟪x k, y⟫_ℝ = ⟪x j, y⟫_ℝ
  · simp [inner_sub_left, h]
  · have hsub (a b : ℝ) : Complex.exp (Complex.I * (a : ℂ)) *
        (Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1) =
        Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have hnz (u v : ℝ) (huv : u ≠ v) : Complex.I * ((u - v : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huv))
    rw [inner_sub_left, inner_sub_left]
    rw [morreyE_of_ne_zero (hnz _ _ (Ne.symm h)), morreyE_of_ne_zero (hnz _ _ h),
      mul_div_assoc', mul_div_assoc', hsub, hsub, show Complex.I * ((⟪x j, y⟫_ℝ - ⟪x k, y⟫_ℝ :
        ℝ) : ℂ) = -(Complex.I * ((⟪x k, y⟫_ℝ - ⟪x j, y⟫_ℝ : ℝ) : ℂ)) by push_cast; ring, div_neg]
    ring

private lemma sum_erase_swap {N : ℕ} (f : Fin N → Fin N → ℂ) :
    ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, f j k =
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, f k j := by
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

private lemma antisymm_exp_pair_sum {N : ℕ} (a : Fin N → Fin N → ℂ) (x : Config3 N) (y : Space3)
    (ha : ∀ j k, a k j = -a j k) :
    ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, a j k *
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, a j k *
        (Complex.exp (Complex.I * ((⟪x k, y⟫_ℝ : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) := by
  have hswap : ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        a j k * Complex.exp (Complex.I * ((⟪x k, y⟫_ℝ : ℝ) : ℂ)) =
      -∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        a j k * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) := by
    rw [sum_erase_swap (fun j k ↦ a j k * Complex.exp (Complex.I * ((⟪x k, y⟫_ℝ : ℝ) : ℂ))),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ha j k]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, hswap]; ring

private lemma sum_erase_symm_add_avg {N : ℕ} (w : Fin N → ℂ) (S : Fin N → Fin N → ℂ)
    (hS : ∀ j k, S k j = S j k) :
    (1 / 2 : ℂ) * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, (w j + w k) * S j k =
      ∑ j : Fin N, w j * ∑ k ∈ Finset.univ.erase j, S j k := by
  have hswap : ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, w k * S j k =
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, w j * S j k := by
    rw [sum_erase_swap (fun j k ↦ w k * S j k)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hS k j]
  simp_rw [add_mul, Finset.sum_add_distrib, hswap]
  rw [← two_mul, ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

private lemma virial_antisymm_sum {N : ℕ} (w : Fin N → ℂ) (K ε : ℝ) (Φ' : ℝ → ℝ)
    (x : Config3 N) (hx : ∀ j k : Fin N, j ≠ k → x j ≠ x k) (y : Space3) (α : Fin 3) :
    ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
      ((w j + w k) * (((K / ε : ℝ) : ℂ) *
        ((Φ' (‖x k - x j‖ / ε) / ‖x k - x j‖ : ℝ) : ℂ) * ((x k α - x j α : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) =
      -2 * ∑ β : Fin 3, Complex.I * (y β : ℂ) * ∑ j : Fin N,
        w j * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
          ∑ k ∈ Finset.univ.erase j,
            morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
              (virialTensor K ε Φ' x j k α β : ℂ) := by
  let c : Fin N → Fin N → ℂ := fun j k ↦ ((K / ε : ℝ) : ℂ) *
    ((Φ' (‖x k - x j‖ / ε) / ‖x k - x j‖ : ℝ) : ℂ) * ((x k α - x j α : ℝ) : ℂ)
  let a : Fin N → Fin N → ℂ := fun j k ↦ (w j + w k) * c j k
  have ha (j k : Fin N) : a k j = -a j k := by
    dsimp [a, c]; rw [norm_sub_rev (x j) (x k), add_comm (w k) (w j)]; push_cast; ring
  let T : Fin 3 → Fin N → Fin N → ℂ := fun β j k ↦
    Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
      morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) * (virialTensor K ε Φ' x j k α β : ℂ)
  have h1 (j : Fin N) : ∑ k ∈ Finset.univ.erase j, a j k *
      (Complex.exp (Complex.I * ((⟪x k, y⟫_ℝ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) =
      ∑ β : Fin 3, ∑ k ∈ Finset.univ.erase j,
        Complex.I * (y β : ℂ) * 2 * ((w j + w k) * T β j k) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hid := virial_exp_diff_identity K ε Φ' x y α
      (sub_ne_zero.mpr (hx k j (Finset.mem_erase.mp hk).1))
    dsimp [a, c]; rw [mul_assoc, hid, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by dsimp [T]; ring
  change ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, a j k * _ = _
  rw [antisymm_exp_pair_sum a x y ha]; simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        Complex.I * (y β : ℂ) * 2 * ((w j + w k) * T β j k) = Complex.I * (y β : ℂ) * 2 *
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, (w j + w k) * T β j k by
    simp only [← Finset.mul_sum]]
  rw [show -(1 / 2 : ℂ) * (Complex.I * (y β : ℂ) * 2 *
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, (w j + w k) * T β j k) =
    -2 * (Complex.I * (y β : ℂ) * ((1 / 2 : ℂ) *
      ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, (w j + w k) * T β j k)) by ring,
    sum_erase_symm_add_avg w (T β) (fun j k ↦ symm_exp_morreyE_virial K ε Φ' x y α β j k)]
  simp only [T, Finset.mul_sum, mul_assoc]

/-- Exact time derivative `(3.7)_1` of `F(D_N^1)(t; y)` along a Newtonian flow solution. -/
theorem fourierMassDiscrete_hasDerivAt {N : ℕ} {I : Set ℝ} {mN K ε : ℝ} {Φ' : ℝ → ℝ}
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution I K ε Φ' x u) {t : ℝ} (ht : t ∈ I)
    (y : Space3) :
    HasDerivAt (fun τ ↦ fourierMassDiscrete mN (x τ) y)
      (fourierMassDiscreteDeriv mN (x t) (u t) y) t := by
  have hx := (isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol |>.2.1 t ht
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasDerivAt_exp_I_inner (hx j) y).const_mul (mN : ℂ)
  rw [show (mN : ℂ) * ∑ j : Fin N, Complex.I * ((⟪u t j, y⟫_ℝ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) =
      fourierMassDiscreteDeriv mN (x t) (u t) y by
    have hs := sum_mul_inner_exp (fun _ ↦ (1 : ℂ)) (u t) (x t) y; simp only [one_mul] at hs
    rw [hs, Finset.mul_sum, fourierMassDiscreteDeriv_def]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [fourierMomentumDiscrete_def]; ring] at hsum
  exact hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (fourierMassDiscrete_def _ _ _).symm)

/-- Exact (sign-repaired) time derivative `(3.7)_2` of `F(D_N^{1+α})(t; y)` along a Newtonian
flow solution. -/
theorem fourierMomentumDiscrete_hasDerivAt {N : ℕ} {I : Set ℝ} {mN K ε : ℝ} {Φ' : ℝ → ℝ}
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution I K ε Φ' x u) {t : ℝ} (ht : t ∈ I)
    (α : Fin 3) (y : Space3) :
    HasDerivAt (fun τ ↦ fourierMomentumDiscrete mN (x τ) (u τ) α y)
      (fourierMomentumDiscreteDeriv mN K ε Φ' (x t) (u t) α y) t := by
  obtain ⟨hdist, hx_all, hu_all⟩ := (isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    ((hasDerivAt_coord (hu_all t ht j) α).ofReal_comp).mul
      (hasDerivAt_exp_I_inner (hx_all t ht j) y)).const_mul (mN : ℂ)
  have hforce (j : Fin N) : ((pairForce K ε Φ' (x t) j α : ℝ) : ℂ) =
      ∑ k ∈ Finset.univ.erase j, (((1 / 2 : ℂ) + (1 / 2 : ℂ)) * (((K / ε : ℝ) : ℂ) *
        ((Φ' (‖x t k - x t j‖ / ε) / ‖x t k - x t j‖ : ℝ) : ℂ) *
          ((x t k α - x t j α : ℝ) : ℂ))) := by
    rw [pairForce_def]; simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.sub_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_sub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_sub_rev (x t j) (x t k), show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num]; ring
  have hforce_sum : ∑ j : Fin N, ((pairForce K ε Φ' (x t) j α : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) =
      -∑ β : Fin 3, Complex.I * (y β : ℂ) *
        ∑ j : Fin N, Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) *
          ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x t k - x t j, y⟫_ℝ : ℝ) : ℂ)) *
            (virialTensor K ε Φ' (x t) j k α β : ℂ) := by
    simp_rw [hforce, Finset.sum_mul]
    rw [virial_antisymm_sum (fun _ ↦ (1 / 2 : ℂ)) K ε Φ' (x t) (hdist t ht) y α,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [show (mN : ℂ) * ∑ j : Fin N, (((pairForce K ε Φ' (x t) j α : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) +
      (u t j α : ℂ) * (Complex.I * ((⟪u t j, y⟫_ℝ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)))) =
      fourierMomentumDiscreteDeriv mN K ε Φ' (x t) (u t) α y by
    rw [Finset.sum_add_distrib, mul_add, hforce_sum, mul_neg,
      sum_mul_inner_exp (fun j ↦ (u t j α : ℂ)) (u t) (x t) y,
      fourierMomentumDiscreteDeriv_def, add_comm, ← sub_eq_add_neg, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by ring] at hsum
  exact hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (fourierMomentumDiscrete_def _ _ _ _ _).symm)

private lemma hasDerivAt_norm_sub_div {f g : ℝ → Space3} {f' g' : Space3} {t : ℝ} {ε : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hne : f t - g t ≠ 0) :
    HasDerivAt (fun τ ↦ ‖f τ - g τ‖ / ε) (⟪f t - g t, f' - g'⟫_ℝ / (‖f t - g t‖ * ε)) t := by
  have hpos : 0 < ‖f t - g t‖ := norm_pos_iff.mpr hne
  have hs := (((hf.sub hg).norm_sq).sqrt (pow_ne_zero 2 hpos.ne')).div_const ε
  rw [show (fun τ ↦ ‖f τ - g τ‖ / ε) = fun τ ↦ Real.sqrt (‖(f - g) τ‖ ^ 2) / ε from
    funext fun τ ↦ by rw [Real.sqrt_sq (norm_nonneg _)]; rfl]
  convert hs using 1
  change _ = (2 * ⟪f t - g t, f' - g'⟫_ℝ) / (2 * Real.sqrt (‖f t - g t‖ ^ 2)) / ε
  rw [Real.sqrt_sq hpos.le]; field_simp [hpos.ne']

/-- Exact (sign- and index-repaired) time derivative `(3.7)_3` of `F(D_N^5)(t; y)` along a
Newtonian flow solution. -/
theorem fourierEnergyDiscrete_hasDerivAt {N : ℕ} {I : Set ℝ} {mN K ε : ℝ} {Φ Φ' : ℝ → ℝ}
    (hε : 0 < ε) (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution I K ε Φ' x u) {t : ℝ} (ht : t ∈ I)
    (y : Space3) :
    HasDerivAt (fun τ ↦ fourierEnergyDiscrete mN K ε Φ (x τ) (u τ) y)
      (fourierEnergyDiscreteDeriv mN K ε Φ Φ' (x t) (u t) y) t := by
  obtain ⟨hdist, hx_all, hu_all⟩ := (isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol
  have hx := hx_all t ht; have hu := hu_all t ht
  let e_j (τ : ℝ) (j : Fin N) :=
    ‖u τ j‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase j, Φ (‖x τ k - x τ j‖ / ε)
  let e'_j (j : Fin N) := 2 * ⟪u t j, pairForce K ε Φ' (x t) j⟫_ℝ +
    K * ∑ k ∈ Finset.univ.erase j, Φ' (‖x t k - x t j‖ / ε) *
      (⟪x t k - x t j, u t k - u t j⟫_ℝ / (‖x t k - x t j‖ * ε))
  have he_deriv (j : Fin N) : HasDerivAt (fun τ ↦ e_j τ j) (e'_j j) t := by
    refine (hu j).norm_sq.add
      ((HasDerivAt.fun_sum (u := Finset.univ.erase j) fun k hk ↦ ?_).const_mul K)
    have hne : x t k - x t j ≠ 0 := sub_ne_zero.mpr (hdist t ht k j (Finset.mem_erase.mp hk).1)
    simpa [Function.comp_def] using (hΦ _ (div_pos (norm_pos_iff.mpr hne) hε)).comp t
      (hasDerivAt_norm_sub_div (hx k) (hx j) hne)
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_exp_I_inner (hx j) y).mul (he_deriv j).ofReal_comp).const_mul ((mN / 2 : ℝ) : ℂ)
  have he' (j : Fin N) : e'_j j = (K / ε) * ∑ k ∈ Finset.univ.erase j,
      (Φ' (‖x t k - x t j‖ / ε) / ‖x t k - x t j‖) * ⟪u t j + u t k, x t k - x t j⟫_ℝ := by
    have hpair : 2 * ⟪u t j, pairForce K ε Φ' (x t) j⟫_ℝ = (K / ε) * ∑ k ∈ Finset.univ.erase j,
        (Φ' (‖x t k - x t j‖ / ε) / ‖x t k - x t j‖) * (2 * ⟪u t j, x t k - x t j⟫_ℝ) := by
      rw [pairForce_def, real_inner_smul_right, inner_sum]
      simp_rw [Finset.mul_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_sub_rev (x t j) (x t k), ← neg_sub (x t k) (x t j), inner_neg_right]; ring
    dsimp [e'_j]
    rw [hpair, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [inner_add_left, inner_sub_right (x t k - x t j) (u t k) (u t j),
        real_inner_comm (u t k) (x t k - x t j), real_inner_comm (u t j) (x t k - x t j)]; ring
  have hwork : ((mN / 2 : ℝ) : ℂ) * ∑ j : Fin N,
        Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) * (e'_j j : ℂ) =
      -∑ α : Fin 3, ∑ β : Fin 3, Complex.I * (y β : ℂ) * ((mN : ℂ) * ∑ j : Fin N,
        (u t j α : ℂ) * Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) *
          ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x t k - x t j, y⟫_ℝ : ℝ) : ℂ)) *
            (virialTensor K ε Φ' (x t) j k α β : ℂ)) := by
    have he'_sum (j : Fin N) : Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) * (e'_j j : ℂ) =
        ∑ α : Fin 3, ∑ k ∈ Finset.univ.erase j,
          (((u t j α : ℂ) + (u t k α : ℂ)) * (((K / ε : ℝ) : ℂ) *
            ((Φ' (‖x t k - x t j‖ / ε) / ‖x t k - x t j‖ : ℝ) : ℂ) *
              ((x t k α - x t j α : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) := by
      rw [he' j]; push_cast; simp_rw [inner_eq_sum_fin3]
      simp only [PiLp.add_apply, PiLp.sub_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_sub, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ he'_sum j, Finset.sum_comm, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [virial_antisymm_sum (fun j ↦ (u t j α : ℂ)) K ε Φ' (x t) (hdist t ht) y α]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hflux : ((mN / 2 : ℝ) : ℂ) * ∑ j : Fin N, Complex.I * ((⟪u t j, y⟫_ℝ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) * (e_j t j : ℂ) =
      ∑ β : Fin 3, Complex.I * (y β : ℂ) * (((mN / 2 : ℝ) : ℂ) * ∑ j : Fin N, (u t j β : ℂ) *
        Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) *
          ((‖u t j‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase j, Φ (‖x t k - x t j‖ / ε) : ℝ) : ℂ)) := by
    have hs := sum_mul_inner_exp (fun j ↦ (e_j t j : ℂ)) (u t) (x t) y
    simp_rw [mul_comm (Complex.I * ((⟪u t _, y⟫_ℝ : ℝ) : ℂ) * _) (e_j t _ : ℂ)]
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; simp only [Finset.mul_sum, e_j]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [show ((mN / 2 : ℝ) : ℂ) * ∑ j : Fin N, (Complex.I * ((⟪u t j, y⟫_ℝ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) * (e_j t j : ℂ) +
      Complex.exp (Complex.I * ((⟪x t j, y⟫_ℝ : ℝ) : ℂ)) * (e'_j j : ℂ)) =
      fourierEnergyDiscreteDeriv mN K ε Φ Φ' (x t) (u t) y by
    rw [Finset.sum_add_distrib, mul_add, hflux, hwork, ← sub_eq_add_neg,
      fourierEnergyDiscreteDeriv_def]] at hsum
  exact hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (fourierEnergyDiscrete_def _ _ _ _ _ _ _).symm)

/-! ### 3. Counterexample to the Printed `+` Sign in `(3.7)_2` -/

/-- Printed `(3.7)_2` formula with `+` instead of `-` on the virial sum. -/
def fourierMomentumDiscreteDerivPrinted {N : ℕ} (mN K ε : ℝ) (Φ' : ℝ → ℝ) (x u : Config3 N)
    (α : Fin 3) (y : Space3) : ℂ :=
  ∑ β : Fin 3, Complex.I * (y β : ℂ) * ((mN : ℂ) *
    (∑ j : Fin N, (u j α * u j β : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) +
      ∑ j : Fin N, Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
        ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
          (virialTensor K ε Φ' x j k α β : ℂ)))

theorem fourierMomentumDiscreteDerivPrinted_def {N : ℕ} (mN K ε : ℝ) (Φ' : ℝ → ℝ)
    (x u : Config3 N) (α : Fin 3) (y : Space3) :
    fourierMomentumDiscreteDerivPrinted mN K ε Φ' x u α y =
      ∑ β : Fin 3, Complex.I * (y β : ℂ) * ((mN : ℂ) *
        (∑ j : Fin N, (u j α * u j β : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) +
          ∑ j : Fin N, Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
            ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
              (virialTensor K ε Φ' x j k α β : ℂ))) := rfl

private lemma exp_morreyE_unit_sin_one :
    Complex.exp (-Complex.I) * morreyE (Complex.I * (2 : ℂ)) = (Real.sin 1 : ℂ) ∧
    Complex.exp Complex.I * morreyE (-(Complex.I * (2 : ℂ))) = (Real.sin 1 : ℂ) := by
  have h1 : Complex.I * (2 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by norm_num)
  have hp : Complex.exp Complex.I = (Real.cos 1 : ℂ) + (Real.sin 1 : ℂ) * Complex.I := by
    simpa using Complex.exp_ofReal_mul_I 1
  have hm : Complex.exp (-Complex.I) = (Real.cos 1 : ℂ) - (Real.sin 1 : ℂ) * Complex.I := by
    simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using Complex.exp_ofReal_mul_I (-1)
  have hdiff : Complex.exp Complex.I - Complex.exp (-Complex.I) =
      2 * Complex.I * (Real.sin 1 : ℂ) := by rw [hp, hm]; ring
  rw [morreyE_of_ne_zero h1, morreyE_of_ne_zero (neg_ne_zero.mpr h1)]
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', show Complex.exp (-Complex.I) * (Complex.exp (Complex.I * 2) - 1) =
        Complex.exp Complex.I - Complex.exp (-Complex.I) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring, hdiff]
    field_simp [Complex.I_ne_zero]
  · rw [mul_div_assoc', show Complex.exp Complex.I * (Complex.exp (-(Complex.I * 2)) - 1) =
        -(Complex.exp Complex.I - Complex.exp (-Complex.I)) by
      rw [mul_sub, mul_one, ← Complex.exp_add, show Complex.I + -(Complex.I * 2) = -Complex.I by
        ring]; ring, hdiff]
    field_simp [Complex.I_ne_zero]

/-- Counterexample on a genuine 2-particle circular Newtonian flow solution for the Lennard-Jones
pair potential `Φ(r) = r^{-6} - 2 r^{-4}` showing that the printed `+` sign on the virial term in
`(3.7)_2` fails to equal the true time derivative of `fourierMomentumDiscrete`, whereas the
repaired `-` sign formula holds. -/
theorem errata_3_7_sign_counterexample :
    ∃ (Φ Φ' : ℝ → ℝ) (s δ : ℝ) (I : Set ℝ) (x u : ℝ → Config3 2),
      IsOpen I ∧ (0 : ℝ) ∈ I ∧ HasMorreyPairPotential Φ Φ' s δ ∧
      IsNewtonFlowSolution I 1 1 Φ' x u ∧
      ¬ HasDerivAt
          (fun τ ↦ fourierMomentumDiscrete 1 (x τ) (u τ) 0 (EuclideanSpace.single 0 1))
          (fourierMomentumDiscreteDerivPrinted 1 1 1 Φ' (x 0) (u 0) 0
            (EuclideanSpace.single 0 1)) 0 ∧
      HasDerivAt
          (fun τ ↦ fourierMomentumDiscrete 1 (x τ) (u τ) 0 (EuclideanSpace.single 0 1))
          (fourierMomentumDiscreteDeriv 1 1 1 Φ' (x 0) (u 0) 0
            (EuclideanSpace.single 0 1)) 0 := by
  let Φ : ℝ → ℝ := fun r ↦ r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ)
  let Φ' : ℝ → ℝ := fun r ↦ -6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ)
  let e₀ : Space3 := EuclideanSpace.single 0 1
  let e₁ : Space3 := EuclideanSpace.single 1 1
  let ω : ℝ := Real.sqrt (13 / 64)
  have hω2 : ω ^ 2 = 13 / 64 := Real.sq_sqrt (by norm_num)
  have he0 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he1 : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_right]; simp [e₀]
  have he10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he01]
  let c : ℝ → Space3 := fun t ↦ Real.cos (ω * t) • e₀ + Real.sin (ω * t) • e₁
  let v : ℝ → Space3 := fun t ↦ (-ω * Real.sin (ω * t)) • e₀ + (ω * Real.cos (ω * t)) • e₁
  have hc_norm (t : ℝ) : ‖c t‖ = 1 := by
    have hsq : ‖c t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [c, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he0, he1, he01, he10, starRingEnd_apply, star_trivial]
      nlinarith [Real.cos_sq_add_sin_sq (ω * t)]
    nlinarith [norm_nonneg (c t)]
  let s2 : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let x : ℝ → Config3 2 := fun t i ↦ s2 i • c t
  let u : ℝ → Config3 2 := fun t i ↦ s2 i • v t
  have hx_val (t : ℝ) : x t 0 = -c t ∧ x t 1 = c t := ⟨neg_one_smul ℝ _, one_smul ℝ _⟩
  have hu_val (t : ℝ) : u t 0 = -v t ∧ u t 1 = v t := ⟨neg_one_smul ℝ _, one_smul ℝ _⟩
  have hdiff (t : ℝ) : x t 1 - x t 0 = (2 : ℝ) • c t := by
    rw [(hx_val t).1, (hx_val t).2, sub_neg_eq_add, two_smul]
  have hdist_norm (t : ℝ) : ‖x t 1 - x t 0‖ = 2 := by
    rw [hdiff t, norm_smul, Real.norm_of_nonneg zero_le_two, hc_norm t, mul_one]
  have hPhi'_2 : Φ' 2 = 13 / 64 := by
    dsimp [Φ']
    rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_neg zero_le_two, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hc_deriv (t : ℝ) : HasDerivAt c (v t) t :=
    (((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv
      (by simp; ring) |>.smul_const e₀).add
      (((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv
        (by simp; ring) |>.smul_const e₁)
  have hv_deriv (t : ℝ) : HasDerivAt v (-(ω ^ 2) • c t) t := by
    have d1 : HasDerivAt (fun τ ↦ -ω * Real.sin (ω * τ)) (-(ω ^ 2) * Real.cos (ω * t)) t :=
      (((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
        (-ω)).congr_deriv (by ring)
    have d2 : HasDerivAt (fun τ ↦ ω * Real.cos (ω * τ)) (-(ω ^ 2) * Real.sin (ω * t)) t :=
      (((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
        ω).congr_deriv (by ring)
    convert (d1.smul_const e₀).add (d2.smul_const e₁) using 1
    dsimp [c]; simp only [smul_add, smul_smul]
  have hsol : IsNewtonFlowSolution Set.univ 1 1 Φ' x u := by
    refine ⟨fun t _ i j hij h ↦ ?_, fun t _ i ↦ (hc_deriv t).const_smul (s2 i),
      fun t _ i ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change x t 0 = x t 1 at h
        have h0 : ‖x t 1 - x t 0‖ = 0 := by rw [← h, sub_self, norm_zero]
        linarith [hdist_norm t, h0]
      · change x t 1 = x t 0 at h
        have h0 : ‖x t 1 - x t 0‖ = 0 := by rw [h, sub_self, norm_zero]
        linarith [hdist_norm t, h0]
      · exact absurd rfl hij
    · have hpf : pairForce 1 1 Φ' (x t) i = s2 i • (-(ω ^ 2) • c t) := by
        fin_cases i
        · change pairForce 1 1 Φ' (x t) 0 = s2 0 • (-(ω ^ 2) • c t)
          rw [pairForce_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
            Finset.sum_singleton, norm_sub_rev (x t 0) (x t 1), hdist_norm t, div_one, div_one,
            hPhi'_2, ← neg_sub (x t 1) (x t 0), hdiff t, hω2]
          change _ = (-1 : ℝ) • _; module
        · change pairForce 1 1 Φ' (x t) 1 = s2 1 • (-(ω ^ 2) • c t)
          rw [pairForce_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
            Finset.sum_singleton, hdist_norm t, div_one, div_one, hPhi'_2, hdiff t, hω2]
          change _ = (1 : ℝ) • _; module
      rw [hpf]; exact (hv_deriv t).const_smul (s2 i)
  have hrep := fourierMomentumDiscrete_hasDerivAt (mN := 1) hsol (mem_univ 0) 0 e₀
  have hneq : fourierMomentumDiscreteDeriv 1 1 1 Φ' (x 0) (u 0) 0 e₀ ≠
      fourierMomentumDiscreteDerivPrinted 1 1 1 Φ' (x 0) (u 0) 0 e₀ := by
    have hx0 : x 0 0 = -e₀ := by rw [(hx_val 0).1]; simp [c]
    have hx1 : x 0 1 = e₀ := by rw [(hx_val 0).2]; simp [c]
    have hinn0 : ⟪x 0 0, e₀⟫_ℝ = -1 := by
      rw [hx0, inner_neg_left, real_inner_self_eq_norm_sq, he0]; norm_num
    have hinn1 : ⟪x 0 1, e₀⟫_ℝ = 1 := by
      rw [hx1, real_inner_self_eq_norm_sq, he0]; norm_num
    have hv01 : virialTensor 1 1 Φ' (x 0) 0 1 0 0 = 13 / 64 := by
      rw [virialTensor_def, hdist_norm 0, div_one, hPhi'_2, hx1, hx0]; simp [e₀]; norm_num
    have hval_vir : (∑ j : Fin 2, Complex.exp (Complex.I * ((⟪x 0 j, e₀⟫_ℝ : ℝ) : ℂ)) *
          ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x 0 k - x 0 j, e₀⟫_ℝ : ℝ) : ℂ)) *
            (virialTensor 1 1 Φ' (x 0) j k 0 0 : ℂ)) = (13 / 32 : ℂ) * (Real.sin 1 : ℂ) := by
      rw [Fin.sum_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
        show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
        Finset.sum_singleton, ← mul_assoc, ← mul_assoc, inner_sub_left, inner_sub_left, hinn0,
        hinn1, virialTensor_symm_particles (j := 0) (k := 1), hv01]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
        show (1 : ℝ) - (-1) = 2 by norm_num, show (-1 : ℝ) - 1 = -2 by norm_num,
        Complex.ofReal_ofNat, Complex.ofReal_div, exp_morreyE_unit_sin_one.1,
        exp_morreyE_unit_sin_one.2]
      ring
    have hkin0 : (∑ j : Fin 2, (u 0 j 0 * u 0 j 0 : ℂ) *
        Complex.exp (Complex.I * ((⟪x 0 j, e₀⟫_ℝ : ℝ) : ℂ))) = 0 := by
      rw [Fin.sum_univ_two, (hu_val 0).1, (hu_val 0).2]; simp [v, e₁]
    have he0c : e₀ 0 = 1 ∧ e₀ 1 = 0 ∧ e₀ 2 = 0 := by simp [e₀]
    rw [fourierMomentumDiscreteDeriv_def, fourierMomentumDiscreteDerivPrinted_def,
      Fin.sum_univ_three, Fin.sum_univ_three, he0c.1, he0c.2.1, he0c.2.2, hkin0, hval_vir]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, mul_one,
      zero_sub, zero_add]
    intro heq
    have hsin : (Real.sin 1 : ℂ) = 0 :=
      (mul_eq_zero.mp (by linear_combination -heq :
        (2 : ℂ) * Complex.I * (13 / 32 : ℂ) * (Real.sin 1 : ℂ) = 0)).resolve_left
        (by norm_num [Complex.I_ne_zero])
    have hsin_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    linarith [Complex.ofReal_eq_zero.mp hsin]
  refine ⟨Φ, Φ', 7 / 2, 6, Set.univ, x, u, isOpen_univ, mem_univ 0,
    hasMorreyPairPotential_lennardJones_witness.1, hsol,
    fun hprint ↦ hneq (hrep.unique hprint), hrep⟩

/-! ### 4. Exact `y`-Derivatives and Uniform Bounds on Bounded Sets -/

/-- First `y`-Fréchet derivative of `fourierMassDiscrete mN x ·`. -/
def fourierMassYDeriv {N : ℕ} (mN : ℝ) (x : Config3 N) (y : Space3) : Space3 →L[ℝ] ℂ :=
  (mN : ℂ) • ∑ j : Fin N,
    (Complex.I * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) •
      (Complex.ofRealCLM.comp (innerSL ℝ (x j)))

theorem fourierMassYDeriv_def {N : ℕ} (mN : ℝ) (x : Config3 N) (y : Space3) :
    fourierMassYDeriv mN x y =
      (mN : ℂ) • ∑ j : Fin N,
        (Complex.I * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) •
          (Complex.ofRealCLM.comp (innerSL ℝ (x j))) := rfl

/-- First `y`-Fréchet derivative of `fourierMomentumDiscrete mN x u α ·`. -/
def fourierMomentumYDeriv {N : ℕ} (mN : ℝ) (x u : Config3 N) (α : Fin 3)
    (y : Space3) : Space3 →L[ℝ] ℂ :=
  (mN : ℂ) • ∑ j : Fin N,
    (Complex.I * (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) •
      (Complex.ofRealCLM.comp (innerSL ℝ (x j)))

theorem fourierMomentumYDeriv_def {N : ℕ} (mN : ℝ) (x u : Config3 N) (α : Fin 3)
    (y : Space3) :
    fourierMomentumYDeriv mN x u α y =
      (mN : ℂ) • ∑ j : Fin N,
        (Complex.I * (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) •
          (Complex.ofRealCLM.comp (innerSL ℝ (x j))) := rfl

/-- Second `y`-partial derivative `∂_{y^β} ∂_{y^μ} F(D_N^1)`. -/
def fourierMassYDeriv2 {N : ℕ} (mN : ℝ) (x : Config3 N) (y : Space3) (β μ : Fin 3) : ℂ :=
  -(mN : ℂ) * ∑ j : Fin N,
    ((x j β * x j μ : ℝ) : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))

theorem fourierMassYDeriv2_def {N : ℕ} (mN : ℝ) (x : Config3 N) (y : Space3) (β μ : Fin 3) :
    fourierMassYDeriv2 mN x y β μ =
      -(mN : ℂ) * ∑ j : Fin N,
        ((x j β * x j μ : ℝ) : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) := rfl

private lemma hasFDerivAt_exp_I_inner (v y : Space3) :
    HasFDerivAt (fun y' : Space3 ↦ Complex.exp (Complex.I * ((⟪v, y'⟫_ℝ : ℝ) : ℂ)))
      ((Complex.I * Complex.exp (Complex.I * ((⟪v, y⟫_ℝ : ℝ) : ℂ))) •
        (Complex.ofRealCLM.comp (innerSL ℝ v))) y := by
  let L : Space3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v)
  refine ((L.hasFDerivAt.const_smul Complex.I).congr_of_eventuallyEq
    (Eventually.of_forall fun y' ↦ smul_eq_mul Complex.I (L y'))).cexp.congr_fderiv ?_
  ext w; simp [L, smul_smul, mul_comm]

/-- Exact `y`-Fréchet differentiability of `fourierMassDiscrete`. -/
theorem fourierMassDiscrete_hasFDerivAt_y {N : ℕ} (mN : ℝ) (x : Config3 N) (y : Space3) :
    HasFDerivAt (fun y' ↦ fourierMassDiscrete mN x y') (fourierMassYDeriv mN x y) y := by
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasFDerivAt_exp_I_inner (x j) y).const_smul (mN : ℂ)
  rw [← fourierMassYDeriv_def] at hsum
  exact hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun y' ↦ (fourierMassDiscrete_def _ _ _).symm)

/-- Exact `y`-Fréchet differentiability of `fourierMomentumDiscrete`. -/
theorem fourierMomentumDiscrete_hasFDerivAt_y {N : ℕ} (mN : ℝ) (x u : Config3 N) (α : Fin 3)
    (y : Space3) :
    HasFDerivAt (fun y' ↦ fourierMomentumDiscrete mN x u α y')
      (fourierMomentumYDeriv mN x u α y) y := by
  have hterm (j : Fin N) : HasFDerivAt
      (fun y' ↦ (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y'⟫_ℝ : ℝ) : ℂ)))
      ((Complex.I * (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) •
        (Complex.ofRealCLM.comp (innerSL ℝ (x j)))) y :=
    ((hasFDerivAt_exp_I_inner (x j) y).const_smul (u j α : ℂ)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp only [smul_apply, smul_eq_mul]; ring)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).const_smul (mN : ℂ)
  rw [← fourierMomentumYDeriv_def] at hsum
  exact hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun y' ↦ (fourierMomentumDiscrete_def _ _ _ _ _).symm)

/-- Exact partial `y^μ`-derivative of `∂_{y^β} F(D_N^1)`. -/
theorem fourierMassYDeriv_partial_hasDerivAt_y {N : ℕ} (mN : ℝ) (x : Config3 N) (y : Space3)
    (β μ : Fin 3) :
    HasDerivAt
      (fun s : ℝ ↦
        fourierMassYDeriv mN x (y + s • EuclideanSpace.single μ 1) (EuclideanSpace.single β 1))
      (fourierMassYDeriv2 mN x y β μ) 0 := by
  have hexp (j : Fin N) : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (Complex.I * ((⟪x j, y + s • EuclideanSpace.single μ 1⟫_ℝ : ℝ) : ℂ)))
      (Complex.I * (x j μ : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) 0 := by
    have hin : HasDerivAt (fun s : ℝ ↦ ⟪x j, y + s • EuclideanSpace.single μ 1⟫_ℝ) (x j μ) 0 := by
      simpa [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (x j μ)).const_add (⟪x j, y⟫_ℝ)
    simpa [mul_comm, mul_assoc, mul_left_comm] using (hin.ofReal_comp.const_mul Complex.I).cexp
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hexp j).const_mul (Complex.I * (x j β : ℂ))).const_mul (mN : ℂ)
  rw [show (mN : ℂ) * ∑ j : Fin N, Complex.I * (x j β : ℂ) *
        (Complex.I * (x j μ : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))) =
      fourierMassYDeriv2 mN x y β μ by
    rw [fourierMassYDeriv2_def, neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      push_cast; linear_combination (x j β : ℂ) * (x j μ : ℂ) * (mN : ℂ) *
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) * Complex.I_mul_I] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [fourierMassYDeriv_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mul_sum_norm_le {N : ℕ} {mN A B : ℝ} (hm : 0 ≤ mN) (hAnn : 0 ≤ A)
    {a b : Fin N → ℝ} (ha : mN * ∑ j : Fin N, (a j) ^ 2 ≤ A)
    (hb : mN * ∑ j : Fin N, (b j) ^ 2 ≤ B) :
    mN * ∑ j : Fin N, |a j| * |b j| ≤ Real.sqrt (A * B) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |a j|) (fun j ↦ |b j|)
  simp_rw [sq_abs] at hcs
  have hsqrt := Real.sqrt_le_sqrt (show (mN * ∑ j : Fin N, |a j| * |b j|) ^ 2 ≤
    (mN * ∑ j : Fin N, (a j) ^ 2) * (mN * ∑ j : Fin N, (b j) ^ 2) by
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg mN)])
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hsqrt
  rw [Real.sqrt_mul hAnn B]
  exact hsqrt.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (by positivity) (by positivity))

private lemma coord_abs_le_norm (v : Space3) (α : Fin 3) : |v α| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v α)

private lemma opNorm_smul_sum_inner_le {N : ℕ} {mN A B : ℝ} (hm : 0 ≤ mN) (hAnn : 0 ≤ A)
    {c : Fin N → ℂ} {a : Fin N → ℝ} (hc : ∀ j, ‖c j‖ ≤ a j)
    (ha : mN * ∑ j : Fin N, (a j) ^ 2 ≤ A) {x : Config3 N}
    (hb : mN * ∑ j : Fin N, ‖x j‖ ^ 2 ≤ B) :
    ‖(mN : ℂ) • ∑ j : Fin N, c j • (Complex.ofRealCLM.comp (innerSL ℝ (x j)))‖ ≤
      Real.sqrt (A * B) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  have hsum : ‖∑ j : Fin N, c j * ((⟪x j, w⟫_ℝ : ℝ) : ℂ)‖ ≤
      (∑ j : Fin N, |a j| * |‖x j‖|) * ‖w‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have ha_nn : 0 ≤ a j := (norm_nonneg _).trans (hc j)
    calc ‖c j‖ * |⟪x j, w⟫_ℝ| ≤ a j * (‖x j‖ * ‖w‖) :=
          mul_le_mul (hc j) (abs_real_inner_le_norm (x j) w) (abs_nonneg _) ha_nn
      _ = |a j| * ‖x j‖ * ‖w‖ := by rw [abs_of_nonneg ha_nn, mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hsum hm).trans_eq (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (mul_sum_norm_le hm hAnn ha hb) (norm_nonneg w))

/-- Uniform bound on `‖F(D_N^1)(t; y)‖` whenever `N * m_N ≤ M` and `0 ≤ m_N`. -/
theorem norm_fourierMassDiscrete_le {N : ℕ} {mN M : ℝ} (hm : 0 ≤ mN)
    (hM : (N : ℝ) * mN ≤ M) (x : Config3 N) (y : Space3) :
    ‖fourierMassDiscrete mN x y‖ ≤ M := by
  rw [fourierMassDiscrete_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  have hsum : ‖∑ j : Fin N, Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))‖ ≤ (N : ℝ) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (Complex.norm_exp_I_mul_ofReal _).le).trans (by simp))
  exact (mul_le_mul_of_nonneg_left hsum hm).trans (by linarith)

/-- Uniform bound on `‖F(D_N^{1+α})(t; y)‖` from total mass and kinetic-energy bounds. -/
theorem norm_fourierMomentumDiscrete_le {N : ℕ} {mN M A : ℝ} (hm : 0 ≤ mN)
    (hM : (N : ℝ) * mN ≤ M) {x u : Config3 N}
    (hkin : mN * ∑ j : Fin N, ‖u j‖ ^ 2 ≤ A) (α : Fin 3) (y : Space3) :
    ‖fourierMomentumDiscrete mN x u α y‖ ≤ Real.sqrt (M * A) := by
  rw [fourierMomentumDiscrete_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  have hsum : ‖∑ j : Fin N, (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))‖ ≤
      ∑ j : Fin N, |(1 : ℝ)| * |‖u j‖| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_one, one_mul, abs_of_nonneg (norm_nonneg _)]
      exact coord_abs_le_norm (u j) α)
  exact (mul_le_mul_of_nonneg_left hsum hm).trans
    (mul_sum_norm_le hm ((mul_nonneg (Nat.cast_nonneg N) hm).trans hM)
      (by simpa [mul_comm] using hM) hkin)

/-- Uniform bound on `‖∂_t F(D_N^1)(t; y)‖` on bounded `y` sets. -/
theorem norm_fourierMassDiscreteDeriv_le {N : ℕ} {mN M A : ℝ} (hm : 0 ≤ mN)
    (hM : (N : ℝ) * mN ≤ M) {x u : Config3 N}
    (hkin : mN * ∑ j : Fin N, ‖u j‖ ^ 2 ≤ A) (y : Space3) :
    ‖fourierMassDiscreteDeriv mN x u y‖ ≤ 3 * ‖y‖ * Real.sqrt (M * A) := by
  rw [fourierMassDiscreteDeriv_def]
  calc ‖∑ α : Fin 3, Complex.I * (y α : ℂ) * fourierMomentumDiscrete mN x u α y‖
      ≤ ∑ α : Fin 3, ‖Complex.I * (y α : ℂ) * fourierMomentumDiscrete mN x u α y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _α : Fin 3, ‖y‖ * Real.sqrt (M * A) := Finset.sum_le_sum fun α _ ↦ by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (coord_abs_le_norm y α) (norm_fourierMomentumDiscrete_le hm hM hkin α y)
          (norm_nonneg _) (norm_nonneg _)
    _ = 3 * ‖y‖ * Real.sqrt (M * A) := by simp [mul_assoc]

/-- Uniform bound on `‖∂_t F(D_N^{1+α})(t; y)‖` using `weightedForce_sum_le_potential_rescaled`
and `norm_morreyE_imag_le`. -/
theorem norm_fourierMomentumDiscreteDeriv_le {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L₁ ≥ 0, ∀ {N : ℕ} {mN K ε M E_max A : ℝ},
      0 ≤ mN → 0 ≤ K → 0 < ε → (N : ℝ) * mN ≤ M →
      ∀ {x u : Config3 N}, Function.Injective x →
      totalEnergy mN K ε Φ x u ≤ E_max → mN * ∑ j : Fin N, ‖u j‖ ^ 2 ≤ A →
      ∀ (α : Fin 3) (y : Space3),
        ‖fourierMomentumDiscreteDeriv mN K ε Φ' x u α y‖ ≤
          3 * ‖y‖ * (A + (δ + 1) * E_max + (K / 2) * L₁ * M) := by
  obtain ⟨L₁, hL₁, hwforce⟩ := weightedForce_sum_le_potential_rescaled hΦ
  refine ⟨L₁, hL₁, fun {N mN K ε M E_max A} hm hK hε hM {x u} hx hE hkin α y ↦ ?_⟩
  have hδ : 0 ≤ δ + 1 := by linarith [((hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ).2.1]
  have hpot : mN * interactionEnergy K ε Φ x ≤ E_max := by
    have hke : 0 ≤ (mN / 2) * ∑ j : Fin N, ‖u j‖ ^ 2 := by positivity
    rw [totalEnergy_def] at hE; linarith
  have hvir_sum (β : Fin 3) :
      ‖∑ j : Fin N, Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
          ∑ k ∈ Finset.univ.erase j, morreyE (Complex.I * ((⟪x k - x j, y⟫_ℝ : ℝ) : ℂ)) *
            (virialTensor K ε Φ' x j k α β : ℂ)‖ ≤
        (K / 2) * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          (‖x j - x k‖ / ε) * |Φ' (‖x j - x k‖ / ε)| := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < ‖x k - x j‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 (hx h))
    have hcoord : |(x k α - x j α) * (x k β - x j β) / ‖x k - x j‖ ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hpos, sq]
      exact div_le_one_of_le₀ (mul_le_mul (coord_abs_le_norm (x k - x j) α)
        (coord_abs_le_norm (x k - x j) β) (abs_nonneg _) (norm_nonneg _)) (mul_self_nonneg _)
    calc ‖morreyE _‖ * |virialTensor K ε Φ' x j k α β|
        ≤ 1 * |virialTensor K ε Φ' x j k α β| :=
          mul_le_mul_of_nonneg_right (norm_morreyE_imag_le _) (abs_nonneg _)
      _ ≤ (K / 2) * (‖x j - x k‖ / ε) * |Φ' (‖x j - x k‖ / ε)| * 1 := by
          rw [one_mul, virialTensor_def, abs_mul, abs_mul, abs_mul, abs_div,
            abs_of_nonneg hK, abs_of_pos two_pos, abs_of_nonneg (div_nonneg (norm_nonneg _) hε.le),
            norm_sub_rev (x j) (x k)]
          exact mul_le_mul_of_nonneg_left hcoord (by positivity)
      _ = _ := by ring
  have hm_vir : mN * ((K / 2) * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
      (‖x j - x k‖ / ε) * |Φ' (‖x j - x k‖ / ε)|) ≤ (δ + 1) * E_max + (K / 2) * L₁ * M := by
    by_cases hN : N = 0
    · subst hN; simp only [interactionEnergy_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        CharP.cast_eq_zero, zero_mul] at hpot hM ⊢
      nlinarith [mul_nonneg (mul_nonneg (div_nonneg hK zero_le_two) hL₁) hM, mul_nonneg hδ hpot]
    · have : NeZero N := ⟨hN⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hwf := mul_le_mul_of_nonneg_left (hwforce hε N x hx)
        (mul_nonneg (mul_nonneg hm (div_nonneg hK zero_le_two)) hNpos.le)
      rw [show mN * (K / 2) * (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
            (‖x i - x k‖ / ε) * |Φ' (‖x i - x k‖ / ε)|) = mN * ((K / 2) * ∑ i : Fin N,
              ∑ k ∈ Finset.univ.erase i, (‖x i - x k‖ / ε) * |Φ' (‖x i - x k‖ / ε)|) by
          field_simp [hNpos.ne'],
        show mN * (K / 2) * (N : ℝ) * ((δ + 1) * (N : ℝ)⁻¹ * ∑ i : Fin N,
              ∑ k ∈ Finset.univ.erase i, Φ (‖x i - x k‖ / ε) + L₁) =
            (δ + 1) * (mN * interactionEnergy K ε Φ x) + (K / 2) * L₁ * ((N : ℝ) * mN) by
          rw [interactionEnergy_def]; field_simp [hNpos.ne']] at hwf
      linarith [mul_le_mul_of_nonneg_left hpot hδ,
        mul_le_mul_of_nonneg_left hM (mul_nonneg (div_nonneg hK zero_le_two) hL₁)]
  have hkin_term (β : Fin 3) :
      ‖∑ j : Fin N, (u j α * u j β : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))‖ ≤
        ∑ j : Fin N, ‖u j‖ ^ 2 :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (coord_abs_le_norm (u j) α) (coord_abs_le_norm (u j) β)
        (by positivity) (by positivity))
  rw [fourierMomentumDiscreteDeriv_def]
  calc ‖∑ β : Fin 3, Complex.I * (y β : ℂ) * ((mN : ℂ) * _)‖
      ≤ ∑ β : Fin 3, ‖Complex.I * (y β : ℂ) * ((mN : ℂ) * _)‖ := norm_sum_le _ _
    _ ≤ ∑ _β : Fin 3, ‖y‖ * (A + (δ + 1) * E_max + (K / 2) * L₁ * M) :=
        Finset.sum_le_sum fun β _ ↦ by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hm]
          have hsub := mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (hkin_term β) (hvir_sum β))) hm
          rw [mul_add] at hsub
          exact mul_le_mul (coord_abs_le_norm y β) (by linarith) (by positivity) (by positivity)
    _ = 3 * ‖y‖ * (A + (δ + 1) * E_max + (K / 2) * L₁ * M) := by simp [mul_assoc]

/-- Uniform bound on `‖D_y F(D_N^1)(t; y)‖` from total mass and position second moment. -/
theorem norm_fourierMassYDeriv_le {N : ℕ} {mN M B : ℝ} (hm : 0 ≤ mN)
    (hM : (N : ℝ) * mN ≤ M) {x : Config3 N}
    (hpos : mN * ∑ j : Fin N, ‖x j‖ ^ 2 ≤ B) (y : Space3) :
    ‖fourierMassYDeriv mN x y‖ ≤ Real.sqrt (M * B) := by
  rw [fourierMassYDeriv_def]
  exact opNorm_smul_sum_inner_le hm ((mul_nonneg (Nat.cast_nonneg N) hm).trans hM)
    (a := fun _ ↦ (1 : ℝ)) (fun j ↦ by simp [Complex.norm_exp_I_mul_ofReal])
    (by simpa [mul_comm] using hM) hpos

/-- Uniform bound on `‖D_y F(D_N^{1+α})(t; y)‖` from kinetic energy and position second moment. -/
theorem norm_fourierMomentumYDeriv_le {N : ℕ} {mN A B : ℝ} (hm : 0 ≤ mN)
    {x u : Config3 N} (hkin : mN * ∑ j : Fin N, ‖u j‖ ^ 2 ≤ A)
    (hpos : mN * ∑ j : Fin N, ‖x j‖ ^ 2 ≤ B) (α : Fin 3) (y : Space3) :
    ‖fourierMomentumYDeriv mN x u α y‖ ≤ Real.sqrt (A * B) := by
  have hAnn : 0 ≤ A := (mul_nonneg hm (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hkin
  rw [fourierMomentumYDeriv_def]
  exact opNorm_smul_sum_inner_le hm hAnn (fun j ↦ by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact coord_abs_le_norm (u j) α) hkin hpos

/-- Uniform bound on `‖∂_{y^β} ∂_{y^μ} F(D_N^1)(t; y)‖` from the position second moment. -/
theorem norm_fourierMassYDeriv2_le {N : ℕ} {mN B : ℝ} (hm : 0 ≤ mN)
    {x : Config3 N} (hpos : mN * ∑ j : Fin N, ‖x j‖ ^ 2 ≤ B) (y : Space3) (β μ : Fin 3) :
    ‖fourierMassYDeriv2 mN x y β μ‖ ≤ B := by
  rw [fourierMassYDeriv2_def, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hm]
  have hsum : ‖∑ j : Fin N, ((x j β * x j μ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))‖ ≤ ∑ j : Fin N, ‖x j‖ ^ 2 :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq]
      exact mul_le_mul (coord_abs_le_norm (x j) β) (coord_abs_le_norm (x j) μ)
        (by positivity) (by positivity))
  exact (mul_le_mul_of_nonneg_left hsum hm).trans hpos

end Papers.arxiv_2608_10612
