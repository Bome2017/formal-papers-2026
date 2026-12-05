module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, "A new Energy Equation
   Derivation for the Shallow Water Linearized Moment Equations", arXiv:2602.02247,
   https://arxiv.org/abs/2602.02247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Core Definitions and Space-Time Partial Calculus for SWLME

Foundational definitions and partial-derivative calculus API for the 1D Shallow Water Equations
(SWE), Shallow Water Moment Equations (SWME), and Shallow Water Linearized Moment Equations (SWLME),
formalized under standard Lean axioms.

## Main declarations

* Space-time partial differentiability and partial derivatives on `ℝ × ℝ → ℝ`: `DiffTAt`,
  `DiffXAt`, `dt`, `dx`, together with closure and differentiation rules (`const`, `add`, `sub`,
  `neg`, `mul`, `const_mul`, `mul_const`, `div_const`, `pow`, `sq`, `cube`, `finset_sum`, `snd`,
  `congr`).
* Shallow Water Equations (SWE): `IsSWERegular`, `IsSWESolution`, `sweEnergy`, `sweEnergyFlux`.
* Shifted Legendre polynomials on `[0, 1]`, Boussinesq coefficient, and vertical velocity
  expansion: `shiftedLegendreUnit`, `boussinesqCoeff`, `boussinesqCoeffRaw`,
  `momentVelocityProfile`, `momentVelocityProfileRaw`, `relativeMomentRatio`.
* SWME and SWLME systems, coupling tensors, residuals, energies, convective energy, and entropy
  variables: `swmeCoeffA`, `swmeCoeffB`, `IsSWLMERegular`, `IsSWMESolution`, `IsSWLMESolution`,
  `isSWMESolution_zero_iff`, `swlmeContinuityRes`, `swlmeMomentumRes`, `swlmeMomentRes`,
  `isSWLMESolution_iff_residuals`, `swlmePotentialEnergy`, `swlmeMeanKineticEnergy`,
  `swlmePartialKineticEnergy`, `swlmeTotalKineticEnergy`, `swlmeTotalEnergy`, `swlmeEnergyFlux`,
  `swlmeConvEnergy`, `swlmeEntropyVarH`, `swlmeEntropyVarQ`, `swlmeEntropyVarR`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_02247

/-! ### Space-time partial differentiability and partial derivatives -/

section SpaceTimeCalculus

/-- Partial differentiability with respect to time `t` at `(t, x) = q`. -/
def DiffTAt (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ f (s, q.2)) q.1
/-- Definitional characterization of `DiffTAt`. -/
theorem diffTAt_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    DiffTAt f q ↔ DifferentiableAt ℝ (fun s ↦ f (s, q.2)) q.1 := Iff.rfl
/-- Equational characterization of `DiffTAt`. -/
@[grind =] theorem diffTAt_iff (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    DiffTAt f q ↔ DifferentiableAt ℝ (fun s ↦ f (s, q.2)) q.1 := Iff.rfl

/-- Partial differentiability with respect to space `x` at `(t, x) = q`. -/
def DiffXAt (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun y ↦ f (q.1, y)) q.2
/-- Definitional characterization of `DiffXAt`. -/
theorem diffXAt_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    DiffXAt f q ↔ DifferentiableAt ℝ (fun y ↦ f (q.1, y)) q.2 := Iff.rfl
/-- Equational characterization of `DiffXAt`. -/
@[grind =] theorem diffXAt_iff (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    DiffXAt f q ↔ DifferentiableAt ℝ (fun y ↦ f (q.1, y)) q.2 := Iff.rfl

/-- Partial derivative with respect to time `t` at `(t, x) = q`. -/
def dt (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := deriv (fun s ↦ f (s, q.2)) q.1
/-- Definitional formula for `dt`. -/
theorem dt_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : dt f q = deriv (fun s ↦ f (s, q.2)) q.1 := rfl
/-- Pointwise evaluation of `dt`. -/
@[simp, grind =] theorem dt_apply (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    dt f q = deriv (fun s ↦ f (s, q.2)) q.1 := rfl

/-- Partial derivative with respect to space `x` at `(t, x) = q`. -/
def dx (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := deriv (fun y ↦ f (q.1, y)) q.2
/-- Definitional formula for `dx`. -/
theorem dx_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : dx f q = deriv (fun y ↦ f (q.1, y)) q.2 := rfl
/-- Pointwise evaluation of `dx`. -/
@[simp, grind =] theorem dx_apply (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    dx f q = deriv (fun y ↦ f (q.1, y)) q.2 := rfl

theorem diffTAt_congr {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : ∀ p, f p = g p) :
    DiffTAt f q ↔ DiffTAt g q := by
  simp only [diffTAt_def, funext fun s ↦ h (s, q.2)]
theorem dt_congr {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : ∀ p, f p = g p) : dt f q = dt g q := by
  simp only [dt_def, funext fun s ↦ h (s, q.2)]
theorem diffXAt_congr {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : ∀ p, f p = g p) :
    DiffXAt f q ↔ DiffXAt g q := by
  simp only [diffXAt_def, funext fun y ↦ h (q.1, y)]
theorem dx_congr {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : ∀ p, f p = g p) : dx f q = dx g q := by
  simp only [dx_def, funext fun y ↦ h (q.1, y)]

theorem diffTAt_const (c : ℝ) (q : ℝ × ℝ) : DiffTAt (fun _ ↦ c) q := differentiableAt_const c
theorem diffXAt_const (c : ℝ) (q : ℝ × ℝ) : DiffXAt (fun _ ↦ c) q := differentiableAt_const c
theorem dt_const (c : ℝ) (q : ℝ × ℝ) : dt (fun _ ↦ c) q = 0 := deriv_const q.1 c
theorem dx_const (c : ℝ) (q : ℝ × ℝ) : dx (fun _ ↦ c) q = 0 := deriv_const q.2 c

theorem diffTAt_snd (g : ℝ → ℝ) (q : ℝ × ℝ) : DiffTAt (fun p ↦ g p.2) q :=
  differentiableAt_const (g q.2)
theorem dt_snd (g : ℝ → ℝ) (q : ℝ × ℝ) : dt (fun p ↦ g p.2) q = 0 := deriv_const q.1 (g q.2)
theorem diffXAt_snd {g : ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q.2) :
    DiffXAt (fun p ↦ g p.2) q := hg
theorem dx_snd (g : ℝ → ℝ) (q : ℝ × ℝ) : dx (fun p ↦ g p.2) q = deriv g q.2 := rfl

theorem diffTAt_add {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (hg : DiffTAt g q) :
    DiffTAt (fun p ↦ f p + g p) q := hf.add hg
theorem diffXAt_add {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (hg : DiffXAt g q) :
    DiffXAt (fun p ↦ f p + g p) q := hf.add hg
theorem dt_add {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (hg : DiffTAt g q) :
    dt (fun p ↦ f p + g p) q = dt f q + dt g q := deriv_fun_add hf hg
theorem dx_add {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (hg : DiffXAt g q) :
    dx (fun p ↦ f p + g p) q = dx f q + dx g q := deriv_fun_add hf hg

theorem diffTAt_sub {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (hg : DiffTAt g q) :
    DiffTAt (fun p ↦ f p - g p) q := hf.sub hg
theorem diffXAt_sub {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (hg : DiffXAt g q) :
    DiffXAt (fun p ↦ f p - g p) q := hf.sub hg
theorem dt_sub {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (hg : DiffTAt g q) :
    dt (fun p ↦ f p - g p) q = dt f q - dt g q := deriv_fun_sub hf hg
theorem dx_sub {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (hg : DiffXAt g q) :
    dx (fun p ↦ f p - g p) q = dx f q - dx g q := deriv_fun_sub hf hg

theorem diffTAt_neg {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) :
    DiffTAt (fun p ↦ -f p) q := hf.neg
theorem diffXAt_neg {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) :
    DiffXAt (fun p ↦ -f p) q := hf.neg
theorem dt_neg (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : dt (fun p ↦ -f p) q = -dt f q := deriv.fun_neg
theorem dx_neg (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : dx (fun p ↦ -f p) q = -dx f q := deriv.fun_neg

theorem diffTAt_mul {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (hg : DiffTAt g q) :
    DiffTAt (fun p ↦ f p * g p) q := hf.mul hg
theorem diffXAt_mul {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (hg : DiffXAt g q) :
    DiffXAt (fun p ↦ f p * g p) q := hf.mul hg
theorem dt_mul {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (hg : DiffTAt g q) :
    dt (fun p ↦ f p * g p) q = dt f q * g q + f q * dt g q := deriv_fun_mul hf hg
theorem dx_mul {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (hg : DiffXAt g q) :
    dx (fun p ↦ f p * g p) q = dx f q * g q + f q * dx g q := deriv_fun_mul hf hg

theorem diffTAt_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) :
    DiffTAt (fun p ↦ c * f p) q := hf.const_mul c
theorem diffXAt_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) :
    DiffXAt (fun p ↦ c * f p) q := hf.const_mul c
theorem dt_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    dt (fun p ↦ c * f p) q = c * dt f q := deriv_const_mul_field c
theorem dx_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    dx (fun p ↦ c * f p) q = c * dx f q := deriv_const_mul_field c

theorem diffTAt_mul_const {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (c : ℝ) :
    DiffTAt (fun p ↦ f p * c) q := hf.mul_const c
theorem diffXAt_mul_const {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (c : ℝ) :
    DiffXAt (fun p ↦ f p * c) q := hf.mul_const c
theorem dt_mul_const (f : ℝ × ℝ → ℝ) (c : ℝ) (q : ℝ × ℝ) :
    dt (fun p ↦ f p * c) q = dt f q * c := deriv_mul_const_field c
theorem dx_mul_const (f : ℝ × ℝ → ℝ) (c : ℝ) (q : ℝ × ℝ) :
    dx (fun p ↦ f p * c) q = dx f q * c := deriv_mul_const_field c

theorem diffTAt_div_const {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (c : ℝ) :
    DiffTAt (fun p ↦ f p / c) q := hf.div_const c
theorem diffXAt_div_const {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (c : ℝ) :
    DiffXAt (fun p ↦ f p / c) q := hf.div_const c
theorem dt_div_const (f : ℝ × ℝ → ℝ) (c : ℝ) (q : ℝ × ℝ) :
    dt (fun p ↦ f p / c) q = dt f q / c := by simp only [div_eq_mul_inv, dt_mul_const]
theorem dx_div_const (f : ℝ × ℝ → ℝ) (c : ℝ) (q : ℝ × ℝ) :
    dx (fun p ↦ f p / c) q = dx f q / c := by simp only [div_eq_mul_inv, dx_mul_const]

theorem diffTAt_pow {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (n : ℕ) :
    DiffTAt (fun p ↦ f p ^ n) q := hf.pow n
theorem diffXAt_pow {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (n : ℕ) :
    DiffXAt (fun p ↦ f p ^ n) q := hf.pow n
theorem dt_pow {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) (n : ℕ) :
    dt (fun p ↦ f p ^ n) q = (n : ℝ) * f q ^ (n - 1) * dt f q := deriv_fun_pow hf n
theorem dx_pow {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) (n : ℕ) :
    dx (fun p ↦ f p ^ n) q = (n : ℝ) * f q ^ (n - 1) * dx f q := deriv_fun_pow hf n

theorem diffTAt_sq {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) :
    DiffTAt (fun p ↦ f p ^ 2) q := hf.pow 2
theorem diffXAt_sq {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) :
    DiffXAt (fun p ↦ f p ^ 2) q := hf.pow 2
theorem dt_sq {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) :
    dt (fun p ↦ f p ^ 2) q = 2 * f q * dt f q := by simpa using dt_pow hf 2
theorem dx_sq {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) :
    dx (fun p ↦ f p ^ 2) q = 2 * f q * dx f q := by simpa using dx_pow hf 2

theorem diffTAt_cube {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) :
    DiffTAt (fun p ↦ f p ^ 3) q := hf.pow 3
theorem diffXAt_cube {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) :
    DiffXAt (fun p ↦ f p ^ 3) q := hf.pow 3
theorem dt_cube {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffTAt f q) :
    dt (fun p ↦ f p ^ 3) q = 3 * f q ^ 2 * dt f q := by simpa using dt_pow hf 3
theorem dx_cube {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DiffXAt f q) :
    dx (fun p ↦ f p ^ 3) q = 3 * f q ^ 2 * dx f q := by simpa using dx_pow hf 3

theorem diffTAt_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : ∀ i ∈ s, DiffTAt (F i) q) : DiffTAt (fun p ↦ ∑ i ∈ s, F i p) q :=
  DifferentiableAt.fun_sum hF
theorem diffXAt_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : ∀ i ∈ s, DiffXAt (F i) q) : DiffXAt (fun p ↦ ∑ i ∈ s, F i p) q :=
  DifferentiableAt.fun_sum hF
theorem dt_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : ∀ i ∈ s, DiffTAt (F i) q) :
    dt (fun p ↦ ∑ i ∈ s, F i p) q = ∑ i ∈ s, dt (F i) q := deriv_fun_sum hF
theorem dx_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : ∀ i ∈ s, DiffXAt (F i) q) :
    dx (fun p ↦ ∑ i ∈ s, F i p) q = ∑ i ∈ s, dx (F i) q := deriv_fun_sum hF

end SpaceTimeCalculus

/-! ### Shallow Water Equations (SWE) -/

section ShallowWaterEquations

/-- Pointwise space-time regularity predicate for 1D Shallow Water Equations state variables
`h` and `u_m` and bottom topography `b` on `I × Ω`. -/
def IsSWERegular (b : ℝ → ℝ) (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DiffTAt h (t, x) ∧ DiffXAt h (t, x) ∧
      DiffTAt u_m (t, x) ∧ DiffXAt u_m (t, x) ∧ DifferentiableAt ℝ b x
/-- Definitional characterization of `IsSWERegular`. -/
theorem isSWERegular_def (b : ℝ → ℝ) (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) :
    IsSWERegular b I Ω h u_m ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DiffTAt h (t, x) ∧ DiffXAt h (t, x) ∧
          DiffTAt u_m (t, x) ∧ DiffXAt u_m (t, x) ∧ DifferentiableAt ℝ b x := Iff.rfl
/-- Equational characterization of `IsSWERegular`. -/
@[grind =] theorem isSWERegular_iff (b : ℝ → ℝ) (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) :
    IsSWERegular b I Ω h u_m ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DiffTAt h (t, x) ∧ DiffXAt h (t, x) ∧
          DiffTAt u_m (t, x) ∧ DiffXAt u_m (t, x) ∧ DifferentiableAt ℝ b x := Iff.rfl

/-- Classical solution predicate for the 1D Shallow Water Equations (continuity and momentum
balance with gravity `g` and bottom topography `b`) on `I × Ω`. -/
def IsSWESolution (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) : Prop :=
  IsSWERegular b I Ω h u_m ∧
    ∀ t ∈ I, ∀ x ∈ Ω,
      dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
      dt (fun q ↦ h q * u_m q) (t, x) +
        dx (fun q ↦ h q * u_m q ^ 2 + g * h q ^ 2 / 2) (t, x) = -g * h (t, x) * deriv b x
/-- Definitional characterization of `IsSWESolution`. -/
theorem isSWESolution_def (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) :
    IsSWESolution g b I Ω h u_m ↔
      IsSWERegular b I Ω h u_m ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
          dt (fun q ↦ h q * u_m q) (t, x) +
            dx (fun q ↦ h q * u_m q ^ 2 + g * h q ^ 2 / 2) (t, x) =
            -g * h (t, x) * deriv b x := Iff.rfl
/-- Equational characterization of `IsSWESolution`. -/
@[grind =] theorem isSWESolution_iff (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) :
    IsSWESolution g b I Ω h u_m ↔
      IsSWERegular b I Ω h u_m ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
          dt (fun q ↦ h q * u_m q) (t, x) +
            dx (fun q ↦ h q * u_m q ^ 2 + g * h q ^ 2 / 2) (t, x) =
            -g * h (t, x) * deriv b x := Iff.rfl

/-- Total mechanical energy for the 1D Shallow Water Equations. -/
def sweEnergy (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  h q * u_m q ^ 2 / 2 + g * h q ^ 2 / 2 + g * h q * b q.2
/-- Definitional formula for `sweEnergy`. -/
theorem sweEnergy_def (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    sweEnergy g b h u_m q = h q * u_m q ^ 2 / 2 + g * h q ^ 2 / 2 + g * h q * b q.2 := rfl
/-- Pointwise evaluation of `sweEnergy`. -/
@[simp, grind =] theorem sweEnergy_apply (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    sweEnergy g b h u_m q = h q * u_m q ^ 2 / 2 + g * h q ^ 2 / 2 + g * h q * b q.2 := rfl

/-- Energy flux for the 1D Shallow Water Equations. -/
def sweEnergyFlux (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  h q * u_m q ^ 3 / 2 + g * h q * u_m q * (h q + b q.2)
/-- Definitional formula for `sweEnergyFlux`. -/
theorem sweEnergyFlux_def (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    sweEnergyFlux g b h u_m q = h q * u_m q ^ 3 / 2 + g * h q * u_m q * (h q + b q.2) := rfl
/-- Pointwise evaluation of `sweEnergyFlux`. -/
@[simp, grind =] theorem sweEnergyFlux_apply (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    sweEnergyFlux g b h u_m q = h q * u_m q ^ 3 / 2 + g * h q * u_m q * (h q + b q.2) := rfl

end ShallowWaterEquations

/-! ### Shifted Legendre Polynomials, Boussinesq Coefficient, and Vertical Expansion -/

section VerticalExpansion

/-- Shifted Legendre polynomial `φ_i(ζ)` on `[0, 1]`, given by `shiftedJacobiPoly ℝ 1 1 i`. -/
def shiftedLegendreUnit (i : ℕ) (ζ : ℝ) : ℝ :=
  (Polynomial.shiftedJacobiPoly ℝ 1 1 i).eval ζ
/-- Definitional formula for `shiftedLegendreUnit`. -/
theorem shiftedLegendreUnit_def (i : ℕ) (ζ : ℝ) :
    shiftedLegendreUnit i ζ = (Polynomial.shiftedJacobiPoly ℝ 1 1 i).eval ζ := rfl
/-- Pointwise evaluation of `shiftedLegendreUnit`. -/
@[simp, grind =] theorem shiftedLegendreUnit_apply (i : ℕ) (ζ : ℝ) :
    shiftedLegendreUnit i ζ = (Polynomial.shiftedJacobiPoly ℝ 1 1 i).eval ζ := rfl

/-- Boussinesq momentum correction coefficient `β` integrated over the physical water column
`[b, b + h]`. -/
def boussinesqCoeff (h u_m b : ℝ) (uProf : ℝ → ℝ) : ℝ :=
  (1 / (h * u_m ^ 2)) * ∫ z in b..(b + h), uProf z ^ 2
/-- Definitional formula for `boussinesqCoeff`. -/
theorem boussinesqCoeff_def (h u_m b : ℝ) (uProf : ℝ → ℝ) :
    boussinesqCoeff h u_m b uProf = (1 / (h * u_m ^ 2)) * ∫ z in b..(b + h), uProf z ^ 2 := rfl
/-- Pointwise evaluation of `boussinesqCoeff`. -/
@[simp, grind =] theorem boussinesqCoeff_apply (h u_m b : ℝ) (uProf : ℝ → ℝ) :
    boussinesqCoeff h u_m b uProf = (1 / (h * u_m ^ 2)) * ∫ z in b..(b + h), uProf z ^ 2 := rfl

/-- Boussinesq coefficient integrated over the literal interval `[b, h]` as written in the
preliminary display. -/
def boussinesqCoeffRaw (h u_m b : ℝ) (uProf : ℝ → ℝ) : ℝ :=
  (1 / (h * u_m ^ 2)) * ∫ z in b..h, uProf z ^ 2
/-- Definitional formula for `boussinesqCoeffRaw`. -/
theorem boussinesqCoeffRaw_def (h u_m b : ℝ) (uProf : ℝ → ℝ) :
    boussinesqCoeffRaw h u_m b uProf = (1 / (h * u_m ^ 2)) * ∫ z in b..h, uProf z ^ 2 := rfl
/-- Pointwise evaluation of `boussinesqCoeffRaw`. -/
@[simp, grind =] theorem boussinesqCoeffRaw_apply (h u_m b : ℝ) (uProf : ℝ → ℝ) :
    boussinesqCoeffRaw h u_m b uProf = (1 / (h * u_m ^ 2)) * ∫ z in b..h, uProf z ^ 2 := rfl

/-- Vertical polynomial velocity profile `u(z) = u_m + ∑_{i=1}^N u_i φ_i((z - b) / h)` indexed
over higher-order moments `i ∈ {1, ..., N}`. -/
def momentVelocityProfile (N : ℕ) (b h u_m : ℝ) (u : ℕ → ℝ) (z : ℝ) : ℝ :=
  u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ((z - b) / h)
/-- Definitional formula for `momentVelocityProfile`. -/
theorem momentVelocityProfile_def (N : ℕ) (b h u_m : ℝ) (u : ℕ → ℝ) (z : ℝ) :
    momentVelocityProfile N b h u_m u z =
      u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ((z - b) / h) := rfl
/-- Pointwise evaluation of `momentVelocityProfile`. -/
@[simp, grind =] theorem momentVelocityProfile_apply (N : ℕ) (b h u_m : ℝ) (u : ℕ → ℝ) (z : ℝ) :
    momentVelocityProfile N b h u_m u z =
      u_m + ∑ i ∈ Finset.Icc 1 N, u i * shiftedLegendreUnit i ((z - b) / h) := rfl

/-- Vertical polynomial velocity profile with literal `0`-indexed sum `∑_{i=0}^N u_i φ_i((z - b)/h)`
as written in the unreduced expansion display. -/
def momentVelocityProfileRaw (N : ℕ) (b h u_m : ℝ) (u : ℕ → ℝ) (z : ℝ) : ℝ :=
  u_m + ∑ i ∈ Finset.range (N + 1), u i * shiftedLegendreUnit i ((z - b) / h)
/-- Definitional formula for `momentVelocityProfileRaw`. -/
theorem momentVelocityProfileRaw_def (N : ℕ) (b h u_m : ℝ) (u : ℕ → ℝ) (z : ℝ) :
    momentVelocityProfileRaw N b h u_m u z =
      u_m + ∑ i ∈ Finset.range (N + 1), u i * shiftedLegendreUnit i ((z - b) / h) := rfl
/-- Pointwise evaluation of `momentVelocityProfileRaw`. -/
@[simp, grind =] theorem momentVelocityProfileRaw_apply (N : ℕ) (b h u_m : ℝ)
    (u : ℕ → ℝ) (z : ℝ) :
    momentVelocityProfileRaw N b h u_m u z =
      u_m + ∑ i ∈ Finset.range (N + 1), u i * shiftedLegendreUnit i ((z - b) / h) := rfl

/-- Relative moment ratio `(Mu)_i = u_i / u_m` measuring moment magnitude relative to mean
velocity `u_m`. -/
def relativeMomentRatio (u_m : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ := u i / u_m
/-- Definitional formula for `relativeMomentRatio`. -/
theorem relativeMomentRatio_def (u_m : ℝ) (u : ℕ → ℝ) (i : ℕ) :
    relativeMomentRatio u_m u i = u i / u_m := rfl
/-- Pointwise evaluation of `relativeMomentRatio`. -/
@[simp, grind =] theorem relativeMomentRatio_apply (u_m : ℝ) (u : ℕ → ℝ) (i : ℕ) :
    relativeMomentRatio u_m u i = u i / u_m := rfl

end VerticalExpansion

/-! ### SWME and SWLME Systems, Residuals, Energies, and Entropy Variables -/

section MomentSystems

/-- Conservative coupling tensor `A_{ijk} = (2i + 1) ∫_0^1 φ_i(ζ) φ_j(ζ) φ_k(ζ) dζ` for the
Shallow Water Moment Equations. -/
def swmeCoeffA (i j k : ℕ) : ℝ :=
  (2 * (i : ℝ) + 1) *
    ∫ ζ in (0 : ℝ)..1,
      shiftedLegendreUnit i ζ * shiftedLegendreUnit j ζ * shiftedLegendreUnit k ζ
/-- Definitional formula for `swmeCoeffA`. -/
theorem swmeCoeffA_def (i j k : ℕ) :
    swmeCoeffA i j k =
      (2 * (i : ℝ) + 1) *
        ∫ ζ in (0 : ℝ)..1,
          shiftedLegendreUnit i ζ * shiftedLegendreUnit j ζ * shiftedLegendreUnit k ζ := rfl
/-- Pointwise evaluation of `swmeCoeffA`. -/
@[simp, grind =] theorem swmeCoeffA_apply (i j k : ℕ) :
    swmeCoeffA i j k =
      (2 * (i : ℝ) + 1) *
        ∫ ζ in (0 : ℝ)..1,
          shiftedLegendreUnit i ζ * shiftedLegendreUnit j ζ * shiftedLegendreUnit k ζ := rfl

/-- Non-conservative coupling tensor
`B_{ijk} = (2i + 1) ∫_0^1 φ_i'(ζ) (∫_0^ζ φ_j(s) ds) φ_k(ζ) dζ` for the Shallow Water Moment
Equations. -/
def swmeCoeffB (i j k : ℕ) : ℝ :=
  (2 * (i : ℝ) + 1) *
    ∫ ζ in (0 : ℝ)..1,
      deriv (shiftedLegendreUnit i) ζ *
        (∫ s in (0 : ℝ)..ζ, shiftedLegendreUnit j s) * shiftedLegendreUnit k ζ
/-- Definitional formula for `swmeCoeffB`. -/
theorem swmeCoeffB_def (i j k : ℕ) :
    swmeCoeffB i j k =
      (2 * (i : ℝ) + 1) *
        ∫ ζ in (0 : ℝ)..1,
          deriv (shiftedLegendreUnit i) ζ *
            (∫ s in (0 : ℝ)..ζ, shiftedLegendreUnit j s) * shiftedLegendreUnit k ζ := rfl
/-- Pointwise evaluation of `swmeCoeffB`. -/
@[simp, grind =] theorem swmeCoeffB_apply (i j k : ℕ) :
    swmeCoeffB i j k =
      (2 * (i : ℝ) + 1) *
        ∫ ζ in (0 : ℝ)..1,
          deriv (shiftedLegendreUnit i) ζ *
            (∫ s in (0 : ℝ)..ζ, shiftedLegendreUnit j s) * shiftedLegendreUnit k ζ := rfl

/-- Pointwise space-time regularity predicate for the `N`-moment SWME/SWLME state variables
`(h, u_m, u_1, ..., u_N)` and bottom topography `b` on `I × Ω`. -/
def IsSWLMERegular (N : ℕ) (b : ℝ → ℝ) (I Ω : Set ℝ)
    (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DiffTAt h (t, x) ∧ DiffXAt h (t, x) ∧
      DiffTAt u_m (t, x) ∧ DiffXAt u_m (t, x) ∧ DifferentiableAt ℝ b x ∧
      (∀ i ∈ Finset.Icc 1 N, DiffTAt (u i) (t, x) ∧ DiffXAt (u i) (t, x))
/-- Definitional characterization of `IsSWLMERegular`. -/
theorem isSWLMERegular_def (N : ℕ) (b : ℝ → ℝ) (I Ω : Set ℝ)
    (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) :
    IsSWLMERegular N b I Ω h u_m u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DiffTAt h (t, x) ∧ DiffXAt h (t, x) ∧
          DiffTAt u_m (t, x) ∧ DiffXAt u_m (t, x) ∧ DifferentiableAt ℝ b x ∧
          (∀ i ∈ Finset.Icc 1 N, DiffTAt (u i) (t, x) ∧ DiffXAt (u i) (t, x)) := Iff.rfl
/-- Equational characterization of `IsSWLMERegular`. -/
@[grind =] theorem isSWLMERegular_iff (N : ℕ) (b : ℝ → ℝ) (I Ω : Set ℝ)
    (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) :
    IsSWLMERegular N b I Ω h u_m u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DiffTAt h (t, x) ∧ DiffXAt h (t, x) ∧
          DiffTAt u_m (t, x) ∧ DiffXAt u_m (t, x) ∧ DifferentiableAt ℝ b x ∧
          (∀ i ∈ Finset.Icc 1 N, DiffTAt (u i) (t, x) ∧ DiffXAt (u i) (t, x)) := Iff.rfl

/-- Classical solution predicate for the `N`-moment Shallow Water Moment Equations (SWME) with
coupling tensors `A` and `B` on `I × Ω`. -/
def IsSWMESolution (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (A B : ℕ → ℕ → ℕ → ℝ)
    (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) : Prop :=
  IsSWLMERegular N b I Ω h u_m u ∧
    ∀ t ∈ I, ∀ x ∈ Ω,
      dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
      dt (fun q ↦ h q * u_m q) (t, x) +
        dx (fun q ↦ h q * u_m q ^ 2 +
          h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1) +
          g * h q ^ 2 / 2) (t, x) = -g * h (t, x) * deriv b x ∧
      ∀ i ∈ Finset.Icc 1 N,
        dt (fun q ↦ h q * u i q) (t, x) +
          dx (fun q ↦ h q * (2 * u_m q * u i q +
            ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
              A i j k * u j q * u k q)) (t, x) =
          u_m (t, x) * dx (fun q ↦ h q * u i q) (t, x) -
            ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
              B i j k * u k (t, x) * dx (fun q ↦ h q * u j q) (t, x)
/-- Definitional characterization of `IsSWMESolution`. -/
theorem isSWMESolution_def (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (A B : ℕ → ℕ → ℕ → ℝ)
    (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) :
    IsSWMESolution N g b A B I Ω h u_m u ↔
      IsSWLMERegular N b I Ω h u_m u ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
          dt (fun q ↦ h q * u_m q) (t, x) +
            dx (fun q ↦ h q * u_m q ^ 2 +
              h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1) +
              g * h q ^ 2 / 2) (t, x) = -g * h (t, x) * deriv b x ∧
          ∀ i ∈ Finset.Icc 1 N,
            dt (fun q ↦ h q * u i q) (t, x) +
              dx (fun q ↦ h q * (2 * u_m q * u i q +
                ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
                  A i j k * u j q * u k q)) (t, x) =
              u_m (t, x) * dx (fun q ↦ h q * u i q) (t, x) -
                ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
                  B i j k * u k (t, x) * dx (fun q ↦ h q * u j q) (t, x) := Iff.rfl
/-- Equational characterization of `IsSWMESolution`. -/
@[grind =] theorem isSWMESolution_iff (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (A B : ℕ → ℕ → ℕ → ℝ)
    (I Ω : Set ℝ) (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) :
    IsSWMESolution N g b A B I Ω h u_m u ↔
      IsSWLMERegular N b I Ω h u_m u ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
          dt (fun q ↦ h q * u_m q) (t, x) +
            dx (fun q ↦ h q * u_m q ^ 2 +
              h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1) +
              g * h q ^ 2 / 2) (t, x) = -g * h (t, x) * deriv b x ∧
          ∀ i ∈ Finset.Icc 1 N,
            dt (fun q ↦ h q * u i q) (t, x) +
              dx (fun q ↦ h q * (2 * u_m q * u i q +
                ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
                  A i j k * u j q * u k q)) (t, x) =
              u_m (t, x) * dx (fun q ↦ h q * u i q) (t, x) -
                ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
                  B i j k * u k (t, x) * dx (fun q ↦ h q * u j q) (t, x) := Iff.rfl

/-- Classical solution predicate for the `N`-moment Shallow Water Linearized Moment Equations
(SWLME, corresponding to `A = 0` and `B = 0`) on `I × Ω`. -/
def IsSWLMESolution (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ)
    (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) : Prop :=
  IsSWLMERegular N b I Ω h u_m u ∧
    ∀ t ∈ I, ∀ x ∈ Ω,
      dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
      dt (fun q ↦ h q * u_m q) (t, x) +
        dx (fun q ↦ h q * u_m q ^ 2 +
          h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1) +
          g * h q ^ 2 / 2) (t, x) = -g * h (t, x) * deriv b x ∧
      ∀ i ∈ Finset.Icc 1 N,
        dt (fun q ↦ h q * u i q) (t, x) +
          dx (fun q ↦ 2 * h q * u_m q * u i q) (t, x) =
          u_m (t, x) * dx (fun q ↦ h q * u i q) (t, x)
/-- Definitional characterization of `IsSWLMESolution`. -/
theorem isSWLMESolution_def (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ)
    (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) :
    IsSWLMESolution N g b I Ω h u_m u ↔
      IsSWLMERegular N b I Ω h u_m u ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
          dt (fun q ↦ h q * u_m q) (t, x) +
            dx (fun q ↦ h q * u_m q ^ 2 +
              h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1) +
              g * h q ^ 2 / 2) (t, x) = -g * h (t, x) * deriv b x ∧
          ∀ i ∈ Finset.Icc 1 N,
            dt (fun q ↦ h q * u i q) (t, x) +
              dx (fun q ↦ 2 * h q * u_m q * u i q) (t, x) =
              u_m (t, x) * dx (fun q ↦ h q * u i q) (t, x) := Iff.rfl
/-- Equational characterization of `IsSWLMESolution`. -/
@[grind =] theorem isSWLMESolution_iff (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ)
    (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) :
    IsSWLMESolution N g b I Ω h u_m u ↔
      IsSWLMERegular N b I Ω h u_m u ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          dt h (t, x) + dx (fun q ↦ h q * u_m q) (t, x) = 0 ∧
          dt (fun q ↦ h q * u_m q) (t, x) +
            dx (fun q ↦ h q * u_m q ^ 2 +
              h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1) +
              g * h q ^ 2 / 2) (t, x) = -g * h (t, x) * deriv b x ∧
          ∀ i ∈ Finset.Icc 1 N,
            dt (fun q ↦ h q * u i q) (t, x) +
              dx (fun q ↦ 2 * h q * u_m q * u i q) (t, x) =
              u_m (t, x) * dx (fun q ↦ h q * u i q) (t, x) := Iff.rfl

/-- SWME with vanishing coupling tensors `A = 0` and `B = 0` coincides with SWLME. -/
theorem isSWMESolution_zero_iff (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ)
    (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) :
    IsSWMESolution N g b (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) I Ω h u_m u ↔
      IsSWLMESolution N g b I Ω h u_m u := by
  simp only [isSWMESolution_def, isSWLMESolution_def, zero_mul, Finset.sum_const_zero, add_zero,
    sub_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦
    and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun i _ ↦ ?_))
  rw [dx_congr (g := fun q ↦ 2 * h q * u_m q * u i q) (fun q ↦ by ring)]

/-- Continuity residual for the SWLME system. -/
def swlmeContinuityRes (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  dt h q + dx (fun p ↦ h p * u_m p) q
/-- Definitional formula for `swlmeContinuityRes`. -/
theorem swlmeContinuityRes_def (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeContinuityRes h u_m q = dt h q + dx (fun p ↦ h p * u_m p) q := rfl
/-- Pointwise evaluation of `swlmeContinuityRes`. -/
@[simp, grind =] theorem swlmeContinuityRes_apply (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeContinuityRes h u_m q = dt h q + dx (fun p ↦ h p * u_m p) q := rfl

/-- Depth-averaged momentum balance residual for the SWLME system. -/
def swlmeMomentumRes (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  dt (fun p ↦ h p * u_m p) q +
    dx (fun p ↦ h p * u_m p ^ 2 +
      h p * ∑ j ∈ Finset.Icc 1 N, u j p ^ 2 / (2 * (j : ℝ) + 1) +
      g * h p ^ 2 / 2) q +
    g * h q * deriv b q.2
/-- Definitional formula for `swlmeMomentumRes`. -/
theorem swlmeMomentumRes_def (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeMomentumRes N g b h u_m u q =
      dt (fun p ↦ h p * u_m p) q +
        dx (fun p ↦ h p * u_m p ^ 2 +
          h p * ∑ j ∈ Finset.Icc 1 N, u j p ^ 2 / (2 * (j : ℝ) + 1) +
          g * h p ^ 2 / 2) q +
        g * h q * deriv b q.2 := rfl
/-- Pointwise evaluation of `swlmeMomentumRes`. -/
@[simp, grind =] theorem swlmeMomentumRes_apply (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeMomentumRes N g b h u_m u q =
      dt (fun p ↦ h p * u_m p) q +
        dx (fun p ↦ h p * u_m p ^ 2 +
          h p * ∑ j ∈ Finset.Icc 1 N, u j p ^ 2 / (2 * (j : ℝ) + 1) +
          g * h p ^ 2 / 2) q +
        g * h q * deriv b q.2 := rfl

/-- Higher-order moment equation residual for the SWLME system. -/
def swlmeMomentRes (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) (i : ℕ) (q : ℝ × ℝ) : ℝ :=
  dt (fun p ↦ h p * u i p) q + dx (fun p ↦ 2 * h p * u_m p * u i p) q -
    u_m q * dx (fun p ↦ h p * u i p) q
/-- Definitional formula for `swlmeMomentRes`. -/
theorem swlmeMomentRes_def (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) (i : ℕ) (q : ℝ × ℝ) :
    swlmeMomentRes h u_m u i q =
      dt (fun p ↦ h p * u i p) q + dx (fun p ↦ 2 * h p * u_m p * u i p) q -
        u_m q * dx (fun p ↦ h p * u i p) q := rfl
/-- Pointwise evaluation of `swlmeMomentRes`. -/
@[simp, grind =] theorem swlmeMomentRes_apply (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ)
    (i : ℕ) (q : ℝ × ℝ) :
    swlmeMomentRes h u_m u i q =
      dt (fun p ↦ h p * u i p) q + dx (fun p ↦ 2 * h p * u_m p * u i p) q -
        u_m q * dx (fun p ↦ h p * u i p) q := rfl

/-- Characterization of `IsSWLMESolution` via vanishing of the continuity, momentum, and moment
residuals. -/
theorem isSWLMESolution_iff_residuals (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (I Ω : Set ℝ)
    (h u_m : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) :
    IsSWLMESolution N g b I Ω h u_m u ↔
      IsSWLMERegular N b I Ω h u_m u ∧
        ∀ t ∈ I, ∀ x ∈ Ω,
          swlmeContinuityRes h u_m (t, x) = 0 ∧
          swlmeMomentumRes N g b h u_m u (t, x) = 0 ∧
          ∀ i ∈ Finset.Icc 1 N, swlmeMomentRes h u_m u i (t, x) = 0 := by
  simp only [isSWLMESolution_def, swlmeContinuityRes_apply, swlmeMomentumRes_apply,
    swlmeMomentRes_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
  refine and_congr Iff.rfl (and_congr ?_ (forall₂_congr fun i _ ↦ ?_))
  · simp only [neg_mul, eq_neg_iff_add_eq_zero]
  · rw [sub_eq_zero]

/-- Potential energy `g h^2 / 2 + g h b` for the SWLME system. -/
def swlmePotentialEnergy (g : ℝ) (b : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  g * h q ^ 2 / 2 + g * h q * b q.2
/-- Definitional formula for `swlmePotentialEnergy`. -/
theorem swlmePotentialEnergy_def (g : ℝ) (b : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmePotentialEnergy g b h q = g * h q ^ 2 / 2 + g * h q * b q.2 := rfl
/-- Pointwise evaluation of `swlmePotentialEnergy`. -/
@[simp, grind =] theorem swlmePotentialEnergy_apply (g : ℝ) (b : ℝ → ℝ)
    (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmePotentialEnergy g b h q = g * h q ^ 2 / 2 + g * h q * b q.2 := rfl

/-- Depth-averaged mean kinetic energy `h u_m^2 / 2` for the SWLME system. -/
def swlmeMeanKineticEnergy (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := h q * u_m q ^ 2 / 2
/-- Definitional formula for `swlmeMeanKineticEnergy`. -/
theorem swlmeMeanKineticEnergy_def (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeMeanKineticEnergy h u_m q = h q * u_m q ^ 2 / 2 := rfl
/-- Pointwise evaluation of `swlmeMeanKineticEnergy`. -/
@[simp, grind =] theorem swlmeMeanKineticEnergy_apply (h u_m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeMeanKineticEnergy h u_m q = h q * u_m q ^ 2 / 2 := rfl

/-- Partial kinetic energy `(h / 2) * (u_i^2 / (2i + 1))` associated with moment `i`. -/
def swlmePartialKineticEnergy (i : ℕ) (h : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (h q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))
/-- Definitional formula for `swlmePartialKineticEnergy`. -/
theorem swlmePartialKineticEnergy_def (i : ℕ) (h : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmePartialKineticEnergy i h u q = (h q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1)) := rfl
/-- Pointwise evaluation of `swlmePartialKineticEnergy`. -/
@[simp, grind =] theorem swlmePartialKineticEnergy_apply (i : ℕ) (h : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmePartialKineticEnergy i h u q = (h q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1)) := rfl

/-- Total kinetic energy `h u_m^2 / 2 + (h / 2) ∑_{i=1}^N u_i^2 / (2i + 1)` for the SWLME. -/
def swlmeTotalKineticEnergy (N : ℕ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  h q * u_m q ^ 2 / 2 + (h q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)
/-- Definitional formula for `swlmeTotalKineticEnergy`. -/
theorem swlmeTotalKineticEnergy_def (N : ℕ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeTotalKineticEnergy N h u_m u q =
      h q * u_m q ^ 2 / 2 + (h q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1) := rfl
/-- Pointwise evaluation of `swlmeTotalKineticEnergy`. -/
@[simp, grind =] theorem swlmeTotalKineticEnergy_apply (N : ℕ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeTotalKineticEnergy N h u_m u q =
      h q * u_m q ^ 2 / 2 + (h q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1) := rfl

/-- Total mechanical energy `e` for the `N`-moment SWLME system. -/
def swlmeTotalEnergy (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  h q * u_m q ^ 2 / 2 +
    (h q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1) +
    g * h q ^ 2 / 2 + g * h q * b q.2
/-- Definitional formula for `swlmeTotalEnergy`. -/
theorem swlmeTotalEnergy_def (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeTotalEnergy N g b h u_m u q =
      h q * u_m q ^ 2 / 2 +
        (h q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1) +
        g * h q ^ 2 / 2 + g * h q * b q.2 := rfl
/-- Pointwise evaluation of `swlmeTotalEnergy`. -/
@[simp, grind =] theorem swlmeTotalEnergy_apply (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeTotalEnergy N g b h u_m u q =
      h q * u_m q ^ 2 / 2 +
        (h q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1) +
        g * h q ^ 2 / 2 + g * h q * b q.2 := rfl

/-- Total energy flux `f` for the `N`-moment SWLME system. -/
def swlmeEnergyFlux (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  h q * u_m q ^ 3 / 2 +
    (3 * h q * u_m q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1) +
    g * h q * u_m q * (h q + b q.2)
/-- Definitional formula for `swlmeEnergyFlux`. -/
theorem swlmeEnergyFlux_def (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeEnergyFlux N g b h u_m u q =
      h q * u_m q ^ 3 / 2 +
        (3 * h q * u_m q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1) +
        g * h q * u_m q * (h q + b q.2) := rfl
/-- Pointwise evaluation of `swlmeEnergyFlux`. -/
@[simp, grind =] theorem swlmeEnergyFlux_apply (N : ℕ) (g : ℝ) (b : ℝ → ℝ) (h u_m : ℝ × ℝ → ℝ)
    (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swlmeEnergyFlux N g b h u_m u q =
      h q * u_m q ^ 3 / 2 +
        (3 * h q * u_m q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1) +
        g * h q * u_m q * (h q + b q.2) := rfl

/-- SWLME total energy expressed in convective variables `(h, q, r_i) = (h, h u_m, h u_i)`. -/
def swlmeConvEnergy (N : ℕ) (g b h q : ℝ) (r : ℕ → ℝ) : ℝ :=
  q ^ 2 / (2 * h) + (1 / (2 * h)) * ∑ i ∈ Finset.Icc 1 N, r i ^ 2 / (2 * (i : ℝ) + 1) +
    g * h ^ 2 / 2 + g * h * b
/-- Definitional formula for `swlmeConvEnergy`. -/
theorem swlmeConvEnergy_def (N : ℕ) (g b h q : ℝ) (r : ℕ → ℝ) :
    swlmeConvEnergy N g b h q r =
      q ^ 2 / (2 * h) + (1 / (2 * h)) * ∑ i ∈ Finset.Icc 1 N, r i ^ 2 / (2 * (i : ℝ) + 1) +
        g * h ^ 2 / 2 + g * h * b := rfl
/-- Pointwise evaluation of `swlmeConvEnergy`. -/
@[simp, grind =] theorem swlmeConvEnergy_apply (N : ℕ) (g b h q : ℝ) (r : ℕ → ℝ) :
    swlmeConvEnergy N g b h q r =
      q ^ 2 / (2 * h) + (1 / (2 * h)) * ∑ i ∈ Finset.Icc 1 N, r i ^ 2 / (2 * (i : ℝ) + 1) +
        g * h ^ 2 / 2 + g * h * b := rfl

/-- First entropy variable `q_1 = ∂_h e` for the SWLME system. -/
def swlmeEntropyVarH (N : ℕ) (g b h u_m : ℝ) (u : ℕ → ℝ) : ℝ :=
  -u_m ^ 2 / 2 - (1 / 2) * ∑ i ∈ Finset.Icc 1 N, u i ^ 2 / (2 * (i : ℝ) + 1) + g * (h + b)
/-- Definitional formula for `swlmeEntropyVarH`. -/
theorem swlmeEntropyVarH_def (N : ℕ) (g b h u_m : ℝ) (u : ℕ → ℝ) :
    swlmeEntropyVarH N g b h u_m u =
      -u_m ^ 2 / 2 - (1 / 2) * ∑ i ∈ Finset.Icc 1 N, u i ^ 2 / (2 * (i : ℝ) + 1) +
        g * (h + b) := rfl
/-- Pointwise evaluation of `swlmeEntropyVarH`. -/
@[simp, grind =] theorem swlmeEntropyVarH_apply (N : ℕ) (g b h u_m : ℝ) (u : ℕ → ℝ) :
    swlmeEntropyVarH N g b h u_m u =
      -u_m ^ 2 / 2 - (1 / 2) * ∑ i ∈ Finset.Icc 1 N, u i ^ 2 / (2 * (i : ℝ) + 1) +
        g * (h + b) := rfl

/-- Second entropy variable `q_2 = ∂_q e = u_m` for the SWLME system. -/
def swlmeEntropyVarQ (u_m : ℝ) : ℝ := u_m
/-- Definitional formula for `swlmeEntropyVarQ`. -/
theorem swlmeEntropyVarQ_def (u_m : ℝ) : swlmeEntropyVarQ u_m = u_m := rfl
/-- Pointwise evaluation of `swlmeEntropyVarQ`. -/
@[simp, grind =] theorem swlmeEntropyVarQ_apply (u_m : ℝ) : swlmeEntropyVarQ u_m = u_m := rfl

/-- Higher-order moment entropy variable `q_{u,i} = ∂_{r_i} e = u_i / (2i + 1)` for the SWLME
system. -/
def swlmeEntropyVarR (u : ℕ → ℝ) (i : ℕ) : ℝ := u i / (2 * (i : ℝ) + 1)
/-- Definitional formula for `swlmeEntropyVarR`. -/
theorem swlmeEntropyVarR_def (u : ℕ → ℝ) (i : ℕ) :
    swlmeEntropyVarR u i = u i / (2 * (i : ℝ) + 1) := rfl
/-- Pointwise evaluation of `swlmeEntropyVarR`. -/
@[simp, grind =] theorem swlmeEntropyVarR_apply (u : ℕ → ℝ) (i : ℕ) :
    swlmeEntropyVarR u i = u i / (2 * (i : ℝ) + 1) := rfl

end MomentSystems

end Papers.arxiv_2602_02247

end

end
