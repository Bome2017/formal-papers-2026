module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_17645.Kernels

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theta-Neuron Network Model, Reduced Order-Parameter System, and Equilibria

This module formalizes the theta-neuron network with distributed synaptic delay, the
Watanabe–Strogatz / Ott–Antonsen reduced macroscopic delay differential equation in complex and
polar coordinates, the classification of equilibria into type 1 (on the unit circle) and type 2
(on the real interval `(-1, 1)`), and the scalar characteristic equations governing local stability.

## Main declarations

* `Papers.arxiv_2607_17645.thetaNetworkSynapticCurrent`,
  `Papers.arxiv_2607_17645.IsThetaNetworkSolution`: the `N`-neuron theta-neuron network with
  distributed synaptic delay.
* `Papers.arxiv_2607_17645.reducedSynapticCurrent`,
  `Papers.arxiv_2607_17645.reducedComplexRHS`,
  `Papers.arxiv_2607_17645.IsReducedComplexSol`: the reduced complex order-parameter DDE.
* `Papers.arxiv_2607_17645.polarSynapticCurrent`,
  `Papers.arxiv_2607_17645.polarRhoRHS`, `Papers.arxiv_2607_17645.polarPhiRHS`,
  `Papers.arxiv_2607_17645.IsReducedPolarSol`,
  `Papers.arxiv_2607_17645.isReducedComplexSol_iff_polar`: equivalence between the complex and
  polar forms of the reduced DDE.
* `Papers.arxiv_2607_17645.equilFn`, `Papers.arxiv_2607_17645.IsReducedEquilibrium`,
  `Papers.arxiv_2607_17645.isReducedEquilibrium_dichotomy`: equilibrium condition and
  unit-circle / real-axis dichotomy.
* `Papers.arxiv_2607_17645.polyP1`, `Papers.arxiv_2607_17645.type1EquilFn`,
  `Papers.arxiv_2607_17645.IsType1Equilibrium`: type 1 equilibrium polynomial and reduction.
* `Papers.arxiv_2607_17645.polyP2`, `Papers.arxiv_2607_17645.type2EquilFn`,
  `Papers.arxiv_2607_17645.IsType2Equilibrium`: type 2 equilibrium polynomial and reduction.
* `Papers.arxiv_2607_17645.charDelta`, `Papers.arxiv_2607_17645.a1Coeff`,
  `Papers.arxiv_2607_17645.b1Coeff`, `Papers.arxiv_2607_17645.a2Coeff`,
  `Papers.arxiv_2607_17645.b2Coeff`, `Papers.arxiv_2607_17645.type1CharDelta`,
  `Papers.arxiv_2607_17645.type2CharDelta`: general and type 1 / type 2 scalar characteristic
  functions.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 2.1,
  Section 2.3,
  Section 3.1,
  Section 3.2, Section 4,
  Section 5.

## Formalization Notes

None.
-/

public section

open MeasureTheory Polynomial Set
open scoped Complex

namespace Papers.arxiv_2607_17645

/-! ### Microscopic theta-neuron network -/

/-- Population-averaged synaptic current `I(t) = (1/N) ∑_j (1 - cos θ_j(t))²` for an `N`-neuron
theta-neuron network. -/
noncomputable def thetaNetworkSynapticCurrent {N : ℕ} (θ : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, (1 - Real.cos (θ j t)) ^ 2

lemma thetaNetworkSynapticCurrent_def {N : ℕ} (θ : Fin N → ℝ → ℝ) :
    thetaNetworkSynapticCurrent θ =
      fun t ↦ (1 / (N : ℝ)) * ∑ j : Fin N, (1 - Real.cos (θ j t)) ^ 2 := by
  rfl

@[simp]
lemma thetaNetworkSynapticCurrent_apply {N : ℕ} (θ : Fin N → ℝ → ℝ) (t : ℝ) :
    thetaNetworkSynapticCurrent θ t =
      (1 / (N : ℝ)) * ∑ j : Fin N, (1 - Real.cos (θ j t)) ^ 2 := by
  rfl

/-- Solution predicate for the `N`-dimensional theta-neuron network with distributed synaptic delay
kernel `l`. -/
def IsThetaNetworkSolution {N : ℕ} (η κ : ℝ) (l : Measure ℝ) (θ : Fin N → ℝ → ℝ) : Prop :=
  ∀ j : Fin N, ∀ t : ℝ,
    HasDerivAt (θ j)
      (1 - Real.cos (θ j t) +
        (1 + Real.cos (θ j t)) *
          (η + κ * delayConvolution l (thetaNetworkSynapticCurrent θ) t))
      t

lemma isThetaNetworkSolution_iff {N : ℕ} (η κ : ℝ) (l : Measure ℝ) (θ : Fin N → ℝ → ℝ) :
    IsThetaNetworkSolution η κ l θ ↔
      ∀ j : Fin N, ∀ t : ℝ,
        HasDerivAt (θ j)
          (1 - Real.cos (θ j t) +
            (1 + Real.cos (θ j t)) *
              (η + κ * delayConvolution l (thetaNetworkSynapticCurrent θ) t))
          t := by
  rfl

/-! ### Reduced macroscopic model in complex and polar coordinates -/

/-- Reduced macroscopic synaptic current `I(z) = 3/2 - (z + z̄) + (z² + z̄²)/4`, real-valued
for every `z ∈ ℂ`. -/
noncomputable def reducedSynapticCurrent (z : ℂ) : ℝ :=
  3 / 2 - 2 * z.re + (z.re ^ 2 - z.im ^ 2) / 2

lemma reducedSynapticCurrent_def :
    reducedSynapticCurrent = fun z : ℂ ↦ 3 / 2 - 2 * z.re + (z.re ^ 2 - z.im ^ 2) / 2 := by
  rfl

@[simp]
lemma reducedSynapticCurrent_apply (z : ℂ) :
    reducedSynapticCurrent z = 3 / 2 - 2 * z.re + (z.re ^ 2 - z.im ^ 2) / 2 := by
  rfl

/-- Algebraic identity expressing `I(z)` in terms of `z` and `z̄`. -/
theorem reducedSynapticCurrent_ofReal_eq (z : ℂ) :
    (reducedSynapticCurrent z : ℂ) =
      (3 / 2 : ℂ) - (z + starRingEnd ℂ z) + (z ^ 2 + (starRingEnd ℂ z) ^ 2) / 4 := by
  apply Complex.ext
  · simp [reducedSynapticCurrent, sq]
    ring
  · simp [sq]
    ring

/-- Polar-coordinate expression `I(ρ, φ) = 3/2 - 2 ρ cos φ + (1/2) ρ² cos(2 φ)`. -/
noncomputable def polarSynapticCurrent (ρ φ : ℝ) : ℝ :=
  3 / 2 - 2 * ρ * Real.cos φ + ρ ^ 2 * Real.cos (2 * φ) / 2

lemma polarSynapticCurrent_def :
    polarSynapticCurrent =
      fun ρ φ : ℝ ↦ 3 / 2 - 2 * ρ * Real.cos φ + ρ ^ 2 * Real.cos (2 * φ) / 2 := by
  rfl

@[simp]
lemma polarSynapticCurrent_apply (ρ φ : ℝ) :
    polarSynapticCurrent ρ φ =
      3 / 2 - 2 * ρ * Real.cos φ + ρ ^ 2 * Real.cos (2 * φ) / 2 := by
  rfl

/-- Compatibility between `reducedSynapticCurrent` and `polarSynapticCurrent`. -/
theorem reducedSynapticCurrent_polar (ρ φ : ℝ) :
    reducedSynapticCurrent ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      polarSynapticCurrent ρ φ := by
  have he : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [reducedSynapticCurrent, polarSynapticCurrent, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- On the unit circle `ρ = 1`, the synaptic current simplifies to `(1 - cos φ)²`. -/
theorem polarSynapticCurrent_unitCircle (φ : ℝ) :
    polarSynapticCurrent 1 φ = (1 - Real.cos φ) ^ 2 := by
  simp only [polarSynapticCurrent, Real.cos_two_mul]
  ring

/-- On the real axis `z = u ∈ ℝ`, the synaptic current equals `3/2 - 2u + u²/2`. -/
theorem reducedSynapticCurrent_ofReal (u : ℝ) :
    reducedSynapticCurrent (u : ℂ) = 3 / 2 - 2 * u + u ^ 2 / 2 := by
  simp [reducedSynapticCurrent]

/-- Right-hand side of the reduced complex order-parameter differential equation for a given
delayed synaptic current value `Ival`. -/
noncomputable def reducedComplexRHS (η κ : ℝ) (z : ℂ) (Ival : ℝ) : ℂ :=
  Complex.I * ((η + κ * Ival + 1 : ℝ) : ℂ) * z +
    Complex.I * ((η + κ * Ival - 1 : ℝ) : ℂ) * ((1 + z ^ 2) / 2)

lemma reducedComplexRHS_def (η κ : ℝ) :
    reducedComplexRHS η κ = fun z Ival ↦
      Complex.I * ((η + κ * Ival + 1 : ℝ) : ℂ) * z +
        Complex.I * ((η + κ * Ival - 1 : ℝ) : ℂ) * ((1 + z ^ 2) / 2) := by
  rfl

@[simp]
lemma reducedComplexRHS_apply (η κ : ℝ) (z : ℂ) (Ival : ℝ) :
    reducedComplexRHS η κ z Ival =
      Complex.I * ((η + κ * Ival + 1 : ℝ) : ℂ) * z +
        Complex.I * ((η + κ * Ival - 1 : ℝ) : ℂ) * ((1 + z ^ 2) / 2) := by
  rfl

/-- Solution predicate for the reduced complex order-parameter DDE on `ℝ`. -/
def IsReducedComplexSol (η κ : ℝ) (l : Measure ℝ) (z : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt z
      (reducedComplexRHS η κ (z t)
        (delayConvolution l (fun s ↦ reducedSynapticCurrent (z s)) t))
      t

lemma isReducedComplexSol_iff (η κ : ℝ) (l : Measure ℝ) (z : ℝ → ℂ) :
    IsReducedComplexSol η κ l z ↔
      ∀ t : ℝ,
        HasDerivAt z
          (reducedComplexRHS η κ (z t)
            (delayConvolution l (fun s ↦ reducedSynapticCurrent (z s)) t))
          t := by
  rfl

/-- Radial right-hand side of the polar reduced system. -/
noncomputable def polarRhoRHS (η κ ρ φ Ival : ℝ) : ℝ :=
  (1 - ρ ^ 2) / 2 * (η + κ * Ival - 1) * Real.sin φ

lemma polarRhoRHS_def (η κ : ℝ) :
    polarRhoRHS η κ = fun ρ φ Ival ↦ (1 - ρ ^ 2) / 2 * (η + κ * Ival - 1) * Real.sin φ := by
  rfl

@[simp]
lemma polarRhoRHS_apply (η κ ρ φ Ival : ℝ) :
    polarRhoRHS η κ ρ φ Ival = (1 - ρ ^ 2) / 2 * (η + κ * Ival - 1) * Real.sin φ := by
  rfl

/-- Angular right-hand side of the polar reduced system. -/
noncomputable def polarPhiRHS (η κ ρ φ Ival : ℝ) : ℝ :=
  (η + κ * Ival - 1) * ((1 + ρ ^ 2) / (2 * ρ) * Real.cos φ + 1) + 2

lemma polarPhiRHS_def (η κ : ℝ) :
    polarPhiRHS η κ =
      fun ρ φ Ival ↦ (η + κ * Ival - 1) * ((1 + ρ ^ 2) / (2 * ρ) * Real.cos φ + 1) + 2 := by
  rfl

@[simp]
lemma polarPhiRHS_apply (η κ ρ φ Ival : ℝ) :
    polarPhiRHS η κ ρ φ Ival =
      (η + κ * Ival - 1) * ((1 + ρ ^ 2) / (2 * ρ) * Real.cos φ + 1) + 2 := by
  rfl

/-- Solution predicate for the reduced polar delay differential system on `ℝ`. -/
def IsReducedPolarSol (η κ : ℝ) (l : Measure ℝ) (ρ φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt ρ
      (polarRhoRHS η κ (ρ t) (φ t)
        (delayConvolution l (fun s ↦ polarSynapticCurrent (ρ s) (φ s)) t))
      t ∧
    HasDerivAt φ
      (polarPhiRHS η κ (ρ t) (φ t)
        (delayConvolution l (fun s ↦ polarSynapticCurrent (ρ s) (φ s)) t))
      t

lemma isReducedPolarSol_iff (η κ : ℝ) (l : Measure ℝ) (ρ φ : ℝ → ℝ) :
    IsReducedPolarSol η κ l ρ φ ↔
      ∀ t : ℝ,
        HasDerivAt ρ
          (polarRhoRHS η κ (ρ t) (φ t)
            (delayConvolution l (fun s ↦ polarSynapticCurrent (ρ s) (φ s)) t))
          t ∧
        HasDerivAt φ
          (polarPhiRHS η κ (ρ t) (φ t)
            (delayConvolution l (fun s ↦ polarSynapticCurrent (ρ s) (φ s)) t))
          t := by
  rfl

/-- Algebraic identity relating the complex vector field to the polar vector field at
`z = ρ * exp (i φ)` with `ρ ≠ 0`. -/
theorem reducedComplexRHS_polar (η κ ρ φ Ival : ℝ) (hρ : ρ ≠ 0) :
    reducedComplexRHS η κ ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) Ival =
      ((polarRhoRHS η κ ρ φ Ival : ℂ) +
        Complex.I * (ρ : ℂ) * (polarPhiRHS η κ ρ φ Ival : ℂ)) *
        Complex.exp (Complex.I * (φ : ℂ)) := by
  have he : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
  have hne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hsq : ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2 =
      (ρ : ℂ) ^ 2 * Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) := by
    ring
  have hfactor :
      reducedComplexRHS η κ ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) Ival =
        (Complex.I * ((η + κ * Ival + 1 : ℝ) : ℂ) * (ρ : ℂ) +
          Complex.I * ((η + κ * Ival - 1 : ℝ) : ℂ) *
            ((Complex.exp (-(Complex.I * (φ : ℂ))) +
              (ρ : ℂ) ^ 2 * Complex.exp (Complex.I * (φ : ℂ))) / 2)) *
          Complex.exp (Complex.I * (φ : ℂ)) := by
    simp only [reducedComplexRHS]
    rw [add_mul]
    congr 1
    · ring
    · have h1 :
          (Complex.exp (-(Complex.I * (φ : ℂ))) +
            (ρ : ℂ) ^ 2 * Complex.exp (Complex.I * (φ : ℂ))) *
            Complex.exp (Complex.I * (φ : ℂ)) =
          1 + ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2 := by
        rw [add_mul, hinv, hsq]
      calc
        Complex.I * ((η + κ * Ival - 1 : ℝ) : ℂ) *
            ((1 + ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2) / 2) =
          Complex.I * ((η + κ * Ival - 1 : ℝ) : ℂ) *
            (((Complex.exp (-(Complex.I * (φ : ℂ))) +
              (ρ : ℂ) ^ 2 * Complex.exp (Complex.I * (φ : ℂ))) *
              Complex.exp (Complex.I * (φ : ℂ))) / 2) := by rw [h1]
        _ = _ := by ring
  rw [hfactor]
  congr 1
  have hexp_pos : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-(Complex.I * (φ : ℂ))) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    have hn : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [sub_eq_add_neg]
  rw [hexp_pos, hexp_neg]
  apply Complex.ext
  · simp only [polarRhoRHS, polarPhiRHS, sq]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_re, Complex.sub_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.div_ofNat_im]
    ring
  · simp only [polarRhoRHS, polarPhiRHS, sq]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.mul_re, Complex.div_ofNat_re]
    field_simp [hρ]
    ring

/-- Pointwise equivalence between complex and polar differentiability for `z(t) = ρ(t) e^{i φ(t)}`
with `ρ(t) ≠ 0`. -/
theorem hasDerivAt_polar_iff_complex {η κ Ival : ℝ} {ρ φ : ℝ → ℝ} {t ρ' φ' : ℝ}
    (hρne : ρ t ≠ 0) (hρ : HasDerivAt ρ ρ' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ (ρ s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      (reducedComplexRHS η κ ((ρ t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) Ival) t ↔
      ρ' = polarRhoRHS η κ (ρ t) (φ t) Ival ∧ φ' = polarPhiRHS η κ (ρ t) (φ t) Ival := by
  have hz : HasDerivAt (fun s ↦ (ρ s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      (((ρ' : ℂ) + Complex.I * (ρ t : ℂ) * (φ' : ℂ)) * Complex.exp (Complex.I * (φ t : ℂ))) t := by
    have hρc : HasDerivAt (fun s : ℝ ↦ (ρ s : ℂ)) (ρ' : ℂ) t := hρ.ofReal_comp
    have hφc : HasDerivAt (fun s : ℝ ↦ Complex.I * (φ s : ℂ)) (Complex.I * (φ' : ℂ)) t :=
      hφ.ofReal_comp.const_mul Complex.I
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (φ s : ℂ)))
        (Complex.exp (Complex.I * (φ t : ℂ)) * (Complex.I * (φ' : ℂ))) t := hφc.cexp
    convert hρc.mul hexp using 1
    ring
  rw [reducedComplexRHS_polar η κ (ρ t) (φ t) Ival hρne]
  constructor
  · intro h
    have heq := h.unique hz
    have hmul := mul_right_cancel₀ (Complex.exp_ne_zero _) heq
    have hre := congrArg Complex.re hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im] at hre him
    refine ⟨by linarith, ?_⟩
    have hρmul : ρ t * polarPhiRHS η κ (ρ t) (φ t) Ival = ρ t * φ' := by linarith
    exact (mul_left_cancel₀ hρne hρmul).symm
  · rintro ⟨rfl, rfl⟩
    exact hz

/-- For differentiable polar trajectories with `ρ(t) ≠ 0`, solving the complex reduced DDE is
equivalent to solving the polar reduced DDE. -/
theorem isReducedComplexSol_iff_polar {η κ : ℝ} {l : Measure ℝ} {ρ φ : ℝ → ℝ}
    (hρne : ∀ t, ρ t ≠ 0) (hρdiff : Differentiable ℝ ρ) (hφdiff : Differentiable ℝ φ) :
    IsReducedComplexSol η κ l (fun t ↦ (ρ t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) ↔
      IsReducedPolarSol η κ l ρ φ := by
  have hI : (fun s ↦ reducedSynapticCurrent ((ρ s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))) =
      fun s ↦ polarSynapticCurrent (ρ s) (φ s) := by
    ext s
    exact reducedSynapticCurrent_polar (ρ s) (φ s)
  constructor
  · intro h t
    have ht := h t
    rw [hI] at ht
    have hpair := (hasDerivAt_polar_iff_complex (hρne t) (hρdiff t).hasDerivAt
      (hφdiff t).hasDerivAt).mp ht
    exact ⟨hpair.1 ▸ (hρdiff t).hasDerivAt, hpair.2 ▸ (hφdiff t).hasDerivAt⟩
  · intro h t
    rw [hI]
    exact (hasDerivAt_polar_iff_complex (hρne t) (h t).1 (h t).2).mpr ⟨rfl, rfl⟩

/-! ### Equilibrium condition and dichotomy -/

/-- The equilibrium predicate `reducedComplexRHS η κ z (I z) = 0`. -/
def IsReducedEquilibrium (η κ : ℝ) (z : ℂ) : Prop :=
  reducedComplexRHS η κ z (reducedSynapticCurrent z) = 0

lemma isReducedEquilibrium_def (η κ : ℝ) :
    IsReducedEquilibrium η κ = fun z ↦ reducedComplexRHS η κ z (reducedSynapticCurrent z) = 0 := by
  rfl

lemma isReducedEquilibrium_iff (η κ : ℝ) (z : ℂ) :
    IsReducedEquilibrium η κ z ↔ reducedComplexRHS η κ z (reducedSynapticCurrent z) = 0 := by
  rfl

/-- The equilibrium function `F_κ(z) = ((1 - z) / (1 + z))² - κ I(z)`. -/
noncomputable def equilFn (κ : ℝ) (z : ℂ) : ℂ :=
  ((1 - z) / (1 + z)) ^ 2 - (κ : ℂ) * (reducedSynapticCurrent z : ℂ)

lemma equilFn_def (κ : ℝ) :
    equilFn κ = fun z ↦ ((1 - z) / (1 + z)) ^ 2 - (κ : ℂ) * (reducedSynapticCurrent z : ℂ) := by
  rfl

@[simp]
lemma equilFn_apply (κ : ℝ) (z : ℂ) :
    equilFn κ z = ((1 - z) / (1 + z)) ^ 2 - (κ : ℂ) * (reducedSynapticCurrent z : ℂ) := by
  rfl

/-- Algebraic factorization of `reducedComplexRHS η κ z Ival`. -/
theorem reducedComplexRHS_eq_mul (η κ : ℝ) (z : ℂ) (Ival : ℝ) :
    reducedComplexRHS η κ z Ival =
      (Complex.I / 2) * (((η + κ * Ival : ℝ) : ℂ) * (1 + z) ^ 2 - (1 - z) ^ 2) := by
  simp only [reducedComplexRHS]
  push_cast
  ring

/-- The point `z = -1` is never an equilibrium of the reduced system. -/
theorem not_isReducedEquilibrium_neg_one (η κ : ℝ) : ¬ IsReducedEquilibrium η κ (-1) := by
  rw [isReducedEquilibrium_iff, reducedComplexRHS_eq_mul]
  have h1 : (1 + (-1 : ℂ)) = 0 := by ring
  have h2 : (1 - (-1 : ℂ)) = 2 := by ring
  rw [h1, h2]
  simp [Complex.I_ne_zero]

/-- Characterization of equilibria via `F_κ(z) = η` (`z ≠ -1`). -/
theorem isReducedEquilibrium_iff_equilFn (η κ : ℝ) (z : ℂ) :
    IsReducedEquilibrium η κ z ↔ z ≠ -1 ∧ equilFn κ z = (η : ℂ) := by
  constructor
  · intro hz
    have hne : z ≠ -1 := fun h ↦ not_isReducedEquilibrium_neg_one η κ (h ▸ hz)
    refine ⟨hne, ?_⟩
    have h1z : 1 + z ≠ 0 := by
      intro h0
      apply hne
      linear_combination h0
    rw [isReducedEquilibrium_iff, reducedComplexRHS_eq_mul] at hz
    have hfac : ((η + κ * reducedSynapticCurrent z : ℝ) : ℂ) * (1 + z) ^ 2 - (1 - z) ^ 2 = 0 := by
      have hi : Complex.I / 2 ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
      exact (mul_eq_zero.mp hz).resolve_left hi
    simp only [equilFn]
    rw [div_pow, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 h1z)]
    push_cast at hfac ⊢
    linear_combination -hfac
  · rintro ⟨hne, heq⟩
    have h1z : 1 + z ≠ 0 := by
      intro h0
      apply hne
      linear_combination h0
    rw [isReducedEquilibrium_iff, reducedComplexRHS_eq_mul]
    simp only [equilFn, div_pow, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 h1z)] at heq
    have hzero : ((η + κ * reducedSynapticCurrent z : ℝ) : ℂ) * (1 + z) ^ 2 - (1 - z) ^ 2 = 0 := by
      push_cast
      linear_combination -heq
    rw [hzero, mul_zero]

/-- The singular boundary point `z = 1` is an equilibrium if and only if `η = 0`. -/
theorem isReducedEquilibrium_one_iff (η κ : ℝ) :
    IsReducedEquilibrium η κ 1 ↔ η = 0 := by
  rw [isReducedEquilibrium_iff_equilFn, equilFn_apply]
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  have hI1 : reducedSynapticCurrent (1 : ℂ) = 0 := by
    simp only [reducedSynapticCurrent_apply, Complex.one_re, Complex.one_im]
    ring
  rw [hI1]
  have h0 : ((1 - (1 : ℂ)) / (1 + 1)) ^ 2 - (κ : ℂ) * (0 : ℝ) = 0 := by norm_num
  rw [h0]
  simp only [hne, ne_eq, not_false_eq_true, true_and, eq_comm, Complex.ofReal_eq_zero]

/-- Every equilibrium of the reduced system lies either on the unit circle `‖z‖ = 1` or on the
real axis `z.im = 0`. -/
theorem isReducedEquilibrium_dichotomy {η κ : ℝ} {z : ℂ} (hz : IsReducedEquilibrium η κ z) :
    ‖z‖ = 1 ∨ z.im = 0 := by
  obtain ⟨hne, heq⟩ := (isReducedEquilibrium_iff_equilFn η κ z).mp hz
  have h1z : 1 + z ≠ 0 := by
    intro h0
    apply hne
    linear_combination h0
  let w : ℂ := (1 - z) / (1 + z)
  have hw2 : (w ^ 2).im = 0 := by
    have hwsq : w ^ 2 = (η : ℂ) + (κ : ℂ) * (reducedSynapticCurrent z : ℂ) := by
      simp only [equilFn_apply] at heq
      dsimp only [w]
      linear_combination heq
    rw [hwsq]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  have hreim : w.re * w.im = 0 := by
    have : (w ^ 2).im = 2 * (w.re * w.im) := by
      simp only [sq, Complex.mul_im]
      ring
    linarith
  have hw_eq : w = ((1 - z) * starRingEnd ℂ (1 + z)) / (Complex.normSq (1 + z) : ℂ) := by
    dsimp only [w]
    rw [div_eq_mul_inv, Complex.inv_def]
    push_cast
    ring
  have hnorm_pos : 0 < Complex.normSq (1 + z) := Complex.normSq_pos.mpr h1z
  have hre_num : w.re = (1 - (z.re ^ 2 + z.im ^ 2)) / Complex.normSq (1 + z) := by
    rw [hw_eq, Complex.div_ofReal_re]
    congr 1
    simp [Complex.mul_re]
    ring
  have him_num : w.im = (-2 * z.im) / Complex.normSq (1 + z) := by
    rw [hw_eq, Complex.div_ofReal_im]
    congr 1
    simp [Complex.mul_im]
    ring
  rcases mul_eq_zero.mp hreim with hre0 | him0
  · left
    rw [hre_num, div_eq_zero_iff] at hre0
    have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
      rcases hre0 with h0 | h0
      · linarith
      · linarith
    have hnormSq : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]
      nlinarith
    rw [Complex.norm_def, hnormSq, Real.sqrt_one]
  · right
    rw [him_num, div_eq_zero_iff] at him0
    rcases him0 with h0 | h0
    · linarith
    · linarith

/-! ### Type 1 equilibria (on the unit circle) -/

/-- The cubic polynomial `P₁(u) = κ u³ - κ u² + (η - κ - 1) u + (η + κ + 1)` governing type 1
equilibria via `u = cos φ⋆`. -/
noncomputable def polyP1 (η κ : ℝ) : Polynomial ℝ :=
  C κ * X ^ 3 - C κ * X ^ 2 + C (η - κ - 1) * X + C (η + κ + 1)

lemma polyP1_def (η κ : ℝ) :
    polyP1 η κ = C κ * X ^ 3 - C κ * X ^ 2 + C (η - κ - 1) * X + C (η + κ + 1) := by
  rfl

@[simp]
theorem polyP1_eval (η κ u : ℝ) :
    (polyP1 η κ).eval u = κ * u ^ 3 - κ * u ^ 2 + (η - κ - 1) * u + (η + κ + 1) := by
  simp [polyP1]

/-- Reduced real equilibrium function `F_κ^{(1)}(u) = -κ (1 - u)² - (1 - u) / (1 + u)` for
type 1 equilibria (`u = cos φ⋆ ∈ (-1, 1)`). -/
noncomputable def type1EquilFn (κ u : ℝ) : ℝ :=
  -κ * (1 - u) ^ 2 - (1 - u) / (1 + u)

lemma type1EquilFn_def (κ : ℝ) :
    type1EquilFn κ = fun u ↦ -κ * (1 - u) ^ 2 - (1 - u) / (1 + u) := by
  rfl

@[simp]
lemma type1EquilFn_apply (κ u : ℝ) :
    type1EquilFn κ u = -κ * (1 - u) ^ 2 - (1 - u) / (1 + u) := by
  rfl

/-- Factorization `P₁(u) = (1 + u)(η - F_κ^{(1)}(u))` for `u ≠ -1`. -/
theorem polyP1_eval_eq_mul_sub (η κ u : ℝ) (hu : 1 + u ≠ 0) :
    (polyP1 η κ).eval u = (1 + u) * (η - type1EquilFn κ u) := by
  simp only [polyP1_eval, type1EquilFn]
  field_simp [hu]
  ring

/-- A type 1 equilibrium parameterized by angle `φ ∈ (-π, π) \ {0}`, corresponding to
`z⋆ = exp (i φ)` on the unit circle (excluding the non-equilibrium `-1` and the singular point `1`).
-/
def IsType1Equilibrium (η κ φ : ℝ) : Prop :=
  φ ∈ Ioo (-Real.pi) Real.pi ∧ φ ≠ 0 ∧
    IsReducedEquilibrium η κ (Complex.exp (Complex.I * (φ : ℂ)))

lemma isType1Equilibrium_def (η κ : ℝ) :
    IsType1Equilibrium η κ =
      fun φ ↦ φ ∈ Ioo (-Real.pi) Real.pi ∧ φ ≠ 0 ∧
        IsReducedEquilibrium η κ (Complex.exp (Complex.I * (φ : ℂ))) := by
  rfl

lemma isType1Equilibrium_iff (η κ φ : ℝ) :
    IsType1Equilibrium η κ φ ↔
      φ ∈ Ioo (-Real.pi) Real.pi ∧ φ ≠ 0 ∧
        IsReducedEquilibrium η κ (Complex.exp (Complex.I * (φ : ℂ))) := by
  rfl

private lemma cos_gt_neg_one_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    -1 < Real.cos φ := by
  rcases le_or_gt 0 φ with h0 | h0
  · rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨h0, hφ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
  · rw [← Real.cos_pi, ← Real.cos_neg φ]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith [hφ.1]⟩ ⟨Real.pi_pos.le, le_rfl⟩
      (by linarith [hφ.1])

/-- On the unit circle (`φ ∈ (-π, π)`), the real equilibrium function matches `equilFn`. -/
theorem equilFn_exp_I_mul (κ φ : ℝ) (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    equilFn κ (Complex.exp (Complex.I * (φ : ℂ))) = (type1EquilFn κ (Real.cos φ) : ℂ) := by
  have hcos_gt : -1 < Real.cos φ := cos_gt_neg_one_of_mem_Ioo hφ
  have h1cos : (1 + Real.cos φ : ℝ) ≠ 0 := by linarith
  have hI : reducedSynapticCurrent (Complex.exp (Complex.I * (φ : ℂ))) = (1 - Real.cos φ) ^ 2 := by
    have hpol := reducedSynapticCurrent_polar 1 φ
    rw [Complex.ofReal_one, one_mul, polarSynapticCurrent_unitCircle] at hpol
    exact hpol
  have h1e : 1 + Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
    linarith
  have hfrac :
      ((1 - Complex.exp (Complex.I * (φ : ℂ))) / (1 + Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 =
        (-((1 - Real.cos φ) / (1 + Real.cos φ)) : ℝ) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h1e)]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcs := Real.sin_sq_add_cos_sq φ
    apply Complex.ext
    · simp only [sq, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im,
        Complex.add_im, Complex.one_im, Complex.mul_im]
      field_simp [h1cos]
      nlinarith
    · simp only [sq, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im,
        Complex.add_im, Complex.one_im, Complex.mul_im]
      field_simp [h1cos]
      nlinarith
  simp only [equilFn_apply, type1EquilFn_apply, hI, hfrac]
  push_cast
  ring

/-- Characterization of type 1 equilibria via `F_κ^{(1)}(cos φ) = η`. -/
theorem isType1Equilibrium_iff_type1EquilFn {η κ φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) (hφ0 : φ ≠ 0) :
    IsType1Equilibrium η κ φ ↔ type1EquilFn κ (Real.cos φ) = η := by
  have hcos_gt : -1 < Real.cos φ := cos_gt_neg_one_of_mem_Ioo hφ
  have hne : Complex.exp (Complex.I * (φ : ℂ)) ≠ -1 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.neg_re, Complex.one_re] at hre
    linarith
  rw [isType1Equilibrium_iff, isReducedEquilibrium_iff_equilFn, equilFn_exp_I_mul κ φ hφ]
  simp only [hφ, hφ0, hne, ne_eq, not_false_eq_true, Complex.ofReal_inj, true_and]

/-- Characterization of type 1 equilibria via the cubic polynomial `P₁(cos φ) = 0`. -/
theorem isType1Equilibrium_iff_polyP1 {η κ φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) (hφ0 : φ ≠ 0) :
    IsType1Equilibrium η κ φ ↔ (polyP1 η κ).eval (Real.cos φ) = 0 := by
  have h1cos : 1 + Real.cos φ ≠ 0 := by linarith [cos_gt_neg_one_of_mem_Ioo hφ]
  rw [isType1Equilibrium_iff_type1EquilFn hφ hφ0, polyP1_eval_eq_mul_sub η κ (Real.cos φ) h1cos,
    mul_eq_zero, or_iff_right h1cos, sub_eq_zero, eq_comm]

/-- Type 1 equilibria occur in conjugate pairs `e^{±i φ⋆}`. -/
theorem isType1Equilibrium_neg_iff (η κ φ : ℝ) :
    IsType1Equilibrium η κ (-φ) ↔ IsType1Equilibrium η κ φ := by
  by_cases h : φ ∈ Ioo (-Real.pi) Real.pi ∧ φ ≠ 0
  · have hneg : -φ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [h.1.2], by linarith [h.1.1]⟩
    have hneg0 : -φ ≠ 0 := neg_ne_zero.mpr h.2
    rw [isType1Equilibrium_iff_polyP1 hneg hneg0, isType1Equilibrium_iff_polyP1 h.1 h.2,
      Real.cos_neg]
  · constructor <;> intro heq <;> exfalso <;> apply h
    · exact ⟨⟨by linarith [heq.1.2], by linarith [heq.1.1]⟩, neg_ne_zero.mp heq.2.1⟩
    · exact ⟨heq.1, heq.2.1⟩

/-! ### Type 2 equilibria (on the open real interval `(-1, 1)`) -/

/-- The quartic polynomial
`P₂(u) = (κ/2) u⁴ - κ u³ + (η - 2κ - 1) u² + (2η + κ + 2) u + (η + 3κ/2 - 1)`
governing type 2 equilibria `z⋆ = u ∈ (-1, 1)`. -/
noncomputable def polyP2 (η κ : ℝ) : Polynomial ℝ :=
  C (κ / 2) * X ^ 4 - C κ * X ^ 3 + C (η - 2 * κ - 1) * X ^ 2 +
    C (2 * η + κ + 2) * X + C (η + 3 * κ / 2 - 1)

lemma polyP2_def (η κ : ℝ) :
    polyP2 η κ =
      C (κ / 2) * X ^ 4 - C κ * X ^ 3 + C (η - 2 * κ - 1) * X ^ 2 +
        C (2 * η + κ + 2) * X + C (η + 3 * κ / 2 - 1) := by
  rfl

@[simp]
theorem polyP2_eval (η κ u : ℝ) :
    (polyP2 η κ).eval u =
      (κ / 2) * u ^ 4 - κ * u ^ 3 + (η - 2 * κ - 1) * u ^ 2 +
        (2 * η + κ + 2) * u + (η + 3 * κ / 2 - 1) := by
  simp [polyP2]

/-- Real equilibrium function `F_κ^{(2)}(u) = ((1 - u) / (1 + u))² - κ (3/2 - 2u + u²/2)` for
type 2 equilibria `u ∈ (-1, 1)`. -/
noncomputable def type2EquilFn (κ u : ℝ) : ℝ :=
  ((1 - u) / (1 + u)) ^ 2 - κ * (3 / 2 - 2 * u + u ^ 2 / 2)

lemma type2EquilFn_def (κ : ℝ) :
    type2EquilFn κ = fun u ↦ ((1 - u) / (1 + u)) ^ 2 - κ * (3 / 2 - 2 * u + u ^ 2 / 2) := by
  rfl

@[simp]
lemma type2EquilFn_apply (κ u : ℝ) :
    type2EquilFn κ u = ((1 - u) / (1 + u)) ^ 2 - κ * (3 / 2 - 2 * u + u ^ 2 / 2) := by
  rfl

/-- Factorization `P₂(u) = (1 + u)² (η - F_κ^{(2)}(u))` for `u ≠ -1`. -/
theorem polyP2_eval_eq_mul_sub (η κ u : ℝ) (hu : 1 + u ≠ 0) :
    (polyP2 η κ).eval u = (1 + u) ^ 2 * (η - type2EquilFn κ u) := by
  simp only [polyP2_eval, type2EquilFn]
  field_simp [hu]
  ring

/-- A type 2 equilibrium on the open real interval `(-1, 1)`. -/
def IsType2Equilibrium (η κ u : ℝ) : Prop :=
  u ∈ Ioo (-1 : ℝ) 1 ∧ IsReducedEquilibrium η κ (u : ℂ)

lemma isType2Equilibrium_def (η κ : ℝ) :
    IsType2Equilibrium η κ = fun u ↦ u ∈ Ioo (-1 : ℝ) 1 ∧ IsReducedEquilibrium η κ (u : ℂ) := by
  rfl

lemma isType2Equilibrium_iff (η κ u : ℝ) :
    IsType2Equilibrium η κ u ↔ u ∈ Ioo (-1 : ℝ) 1 ∧ IsReducedEquilibrium η κ (u : ℂ) := by
  rfl

/-- On the real axis, `equilFn κ (u : ℂ) = (type2EquilFn κ u : ℂ)`. -/
theorem equilFn_ofReal (κ u : ℝ) :
    equilFn κ (u : ℂ) = (type2EquilFn κ u : ℂ) := by
  simp [equilFn, type2EquilFn]

/-- Characterization of type 2 equilibria via `F_κ^{(2)}(u) = η`. -/
theorem isType2Equilibrium_iff_type2EquilFn {η κ u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    IsType2Equilibrium η κ u ↔ type2EquilFn κ u = η := by
  have hne : (u : ℂ) ≠ -1 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [hu.1]
  rw [isType2Equilibrium_iff, isReducedEquilibrium_iff_equilFn, equilFn_ofReal]
  simp only [hu, hne, ne_eq, not_false_eq_true, Complex.ofReal_inj, true_and]

/-- Characterization of type 2 equilibria via the quartic polynomial `P₂(u) = 0`. -/
theorem isType2Equilibrium_iff_polyP2 {η κ u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    IsType2Equilibrium η κ u ↔ (polyP2 η κ).eval u = 0 := by
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  rw [isType2Equilibrium_iff_type2EquilFn hu, polyP2_eval_eq_mul_sub η κ u h1u,
    mul_eq_zero, or_iff_right (pow_ne_zero 2 h1u), sub_eq_zero, eq_comm]

/-! ### Characteristic functions and spectral stability predicates -/

/-- General scalar characteristic function `Δ_p(s, τ) = s^p + a - b L(τ s)`. -/
noncomputable def charDelta (p : ℕ) (a b : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) : ℂ :=
  s ^ p + (a : ℂ) - (b : ℂ) * L ((τ : ℂ) * s)

lemma charDelta_def (p : ℕ) (a b : ℝ) (L : ℂ → ℂ) :
    charDelta p a b L = fun (s : ℂ) (τ : ℝ) ↦ s ^ p + (a : ℂ) - (b : ℂ) * L ((τ : ℂ) * s) := by
  rfl

@[simp]
lemma charDelta_apply (p : ℕ) (a b : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    charDelta p a b L s τ = s ^ p + (a : ℂ) - (b : ℂ) * L ((τ : ℂ) * s) := by
  rfl

/-- Type 1 characteristic coefficient `a₁(φ⋆) = -2 tan (φ⋆ / 2)`. -/
noncomputable def a1Coeff (φ : ℝ) : ℝ :=
  -2 * Real.tan (φ / 2)

lemma a1Coeff_def : a1Coeff = fun φ ↦ -2 * Real.tan (φ / 2) := by rfl

@[simp]
lemma a1Coeff_apply (φ : ℝ) : a1Coeff φ = -2 * Real.tan (φ / 2) := by rfl

/-- Type 1 characteristic coefficient `b₁(κ, φ⋆) = 2 κ sin³ φ⋆`. -/
noncomputable def b1Coeff (κ φ : ℝ) : ℝ :=
  2 * κ * Real.sin φ ^ 3

lemma b1Coeff_def (κ : ℝ) : b1Coeff κ = fun φ ↦ 2 * κ * Real.sin φ ^ 3 := by rfl

@[simp]
lemma b1Coeff_apply (κ φ : ℝ) : b1Coeff κ φ = 2 * κ * Real.sin φ ^ 3 := by rfl

/-- Reduced scalar characteristic function `Δ₁(s, τ) = s + a₁(φ⋆) - b₁(κ, φ⋆) L(τ s)` for a type 1
equilibrium `z⋆ = e^{i φ⋆}`. -/
noncomputable def type1CharDelta (κ φ : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) : ℂ :=
  charDelta 1 (a1Coeff φ) (b1Coeff κ φ) L s τ

lemma type1CharDelta_def (κ φ : ℝ) (L : ℂ → ℂ) :
    type1CharDelta κ φ L = charDelta 1 (a1Coeff φ) (b1Coeff κ φ) L := by
  rfl

@[simp]
lemma type1CharDelta_apply (κ φ : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    type1CharDelta κ φ L s τ = s + (a1Coeff φ : ℂ) - (b1Coeff κ φ : ℂ) * L ((τ : ℂ) * s) := by
  simp [type1CharDelta, charDelta]

/-- Type 2 characteristic coefficient `a₂(z⋆) = 4 ((1 - z⋆) / (1 + z⋆))²`. -/
noncomputable def a2Coeff (z : ℝ) : ℝ :=
  4 * ((1 - z) / (1 + z)) ^ 2

lemma a2Coeff_def : a2Coeff = fun z ↦ 4 * ((1 - z) / (1 + z)) ^ 2 := by rfl

@[simp]
lemma a2Coeff_apply (z : ℝ) : a2Coeff z = 4 * ((1 - z) / (1 + z)) ^ 2 := by rfl

/-- Type 2 characteristic coefficient `b₂(κ, z⋆) = κ (1 - z⋆²) (2 - z⋆)`. -/
noncomputable def b2Coeff (κ z : ℝ) : ℝ :=
  κ * (1 - z ^ 2) * (2 - z)

lemma b2Coeff_def (κ : ℝ) : b2Coeff κ = fun z ↦ κ * (1 - z ^ 2) * (2 - z) := by rfl

@[simp]
lemma b2Coeff_apply (κ z : ℝ) : b2Coeff κ z = κ * (1 - z ^ 2) * (2 - z) := by rfl

/-- Scalar characteristic function `Δ₂(s, τ) = s² + a₂(z⋆) - b₂(κ, z⋆) L(τ s)` for a type 2
equilibrium `z⋆ ∈ (-1, 1)`. -/
noncomputable def type2CharDelta (κ z : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) : ℂ :=
  charDelta 2 (a2Coeff z) (b2Coeff κ z) L s τ

lemma type2CharDelta_def (κ z : ℝ) (L : ℂ → ℂ) :
    type2CharDelta κ z L = charDelta 2 (a2Coeff z) (b2Coeff κ z) L := by
  rfl

@[simp]
lemma type2CharDelta_apply (κ z : ℝ) (L : ℂ → ℂ) (s : ℂ) (τ : ℝ) :
    type2CharDelta κ z L s τ = s ^ 2 + (a2Coeff z : ℂ) - (b2Coeff κ z : ℂ) * L ((τ : ℂ) * s) := by
  simp [type2CharDelta, charDelta]

/-- Spectral (linearized) asymptotic stability of a characteristic function `f : ℂ → ℂ`: every
characteristic root lies in the open left half-plane `Re s < 0`. -/
def IsSpectrallyAsympStable (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, f s = 0 → s.re < 0

lemma isSpectrallyAsympStable_def :
    IsSpectrallyAsympStable = fun f ↦ ∀ s : ℂ, f s = 0 → s.re < 0 := by
  rfl

lemma isSpectrallyAsympStable_iff (f : ℂ → ℂ) :
    IsSpectrallyAsympStable f ↔ ∀ s : ℂ, f s = 0 → s.re < 0 := by
  rfl

/-- Spectral (linearized) instability of a characteristic function `f : ℂ → ℂ`: there exists a
characteristic root in the open right half-plane `Re s > 0`. -/
def IsSpectrallyUnstable (f : ℂ → ℂ) : Prop :=
  ∃ s : ℂ, f s = 0 ∧ 0 < s.re

lemma isSpectrallyUnstable_def :
    IsSpectrallyUnstable = fun f ↦ ∃ s : ℂ, f s = 0 ∧ 0 < s.re := by
  rfl

lemma isSpectrallyUnstable_iff (f : ℂ → ℂ) :
    IsSpectrallyUnstable f ↔ ∃ s : ℂ, f s = 0 ∧ 0 < s.re := by
  rfl

end Papers.arxiv_2607_17645
