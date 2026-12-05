module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Di Patti, Duccio Fanelli, Perla
   Rosi, "Noise seeded oscillators: on the role of demographic fluctuations in a
   multi-populations model", arXiv:2606.19181 (v1), https://arxiv.org/abs/2606.19181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2606_19181.ModelAndMeanField

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Steady-State Jacobian Matrix, Eigenvalue Stability, and Linear Noise Approximation

This module formalizes the linear stability analysis around the deterministic equilibrium and
the linear noise approximation (LNA) of the three-species neuronal population model from Section 2
and Appendix B of Di Patti, Fanelli, and Rosi (`arXiv:2606.19181v1`).

## Main declarations

* `Papers.arxiv_2606_19181.jacobianSteadyState`: the `3 × 3` steady-state Jacobian matrix
  `J(x^*, y^*, z^*)` at `(1/2, 1/2, α_z / δ_z)`.
* `Papers.arxiv_2606_19181.hasDerivAt_meanFieldDrift_steadyState`,
  `Papers.arxiv_2606_19181.hasDerivAt_meanFieldDrift_dir_steadyState`: verification that
  `jacobianSteadyState` agrees with the exact partial and directional derivatives of
  `meanFieldDrift` at the steady state.
* `Papers.arxiv_2606_19181.charpoly_jacobianSteadyState`,
  `Papers.arxiv_2606_19181.charpoly_jacobianSteadyState_complex`: real and complex
  factorizations of the characteristic polynomial of `jacobianSteadyState`.
* `Papers.arxiv_2606_19181.eigenvalue1`, `Papers.arxiv_2606_19181.eigenvalue2`,
  `Papers.arxiv_2606_19181.eigenvalue3`, `Papers.arxiv_2606_19181.re_eigenvalue1_neg`,
  `Papers.arxiv_2606_19181.re_eigenvalue2_neg`, `Papers.arxiv_2606_19181.re_eigenvalue3_neg`,
  `Papers.arxiv_2606_19181.im_eigenvalue2_ne_zero`: closed-form eigenvalues, asymptotic linear
  stability (`Re λ_k < 0`), and oscillatory complex-conjugate eigenvalues (`Im λ_2 ≠ 0`).
* `Papers.arxiv_2606_19181.hasDerivAt_sigmoid_comp_argX_half`,
  `Papers.arxiv_2606_19181.hasDerivAt_sigmoid_comp_argY_half`,
  `Papers.arxiv_2606_19181.lnaDiffusionMatrix`,
  `Papers.arxiv_2606_19181.kramersMoyalNoiseScale_steadyState_eq`,
  `Papers.arxiv_2606_19181.lnaDiffusionMatrix_mul_transpose`: first-order expansion of the
  sigmoidal response functions and diagonal LNA diffusion matrix `G`.

## Source correspondence

* `main_JComplex.tex`, Section 2 (lines 141–154): Eq. `\eqref{eq:JfixedPoint}` and eigenvalue
  formulas for `λ_1` and `λ_{2,3}`.
* `main_JComplex.tex`, Section 3 (lines 186–201) and Appendix B (`\label{sec:LN}`, lines 505–538):
  Eqs. `\eqref{eq:Lang_lin}` and `\eqref{eq:matrixG}`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2606_19181

noncomputable section

/-! ### First-order derivatives of the composed sigmoidal responses -/

/-- Exact derivative of `y ↦ sigmoid b (sigmoidArgX r y)` at `y`. -/
theorem hasDerivAt_sigmoid_comp_argX {b : ℝ} (hb : 0 < b) (r y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ sigmoid b (sigmoidArgX r y'))
      (-r * (b * Real.exp (-sigmoidArgX r y) / (1 + b * Real.exp (-sigmoidArgX r y)) ^ 2)) y := by
  have harg : HasDerivAt (fun y' : ℝ ↦ sigmoidArgX r y') (-r) y := by
    have h1 : HasDerivAt (fun y' : ℝ ↦ y' - 1 / 2) 1 y := (hasDerivAt_id y).sub_const (1 / 2)
    have h2 : HasDerivAt (fun y' : ℝ ↦ -r * (y' - 1 / 2)) (-r * 1) y := h1.const_mul (-r)
    have hfun : (fun y' : ℝ ↦ -r * (y' - 1 / 2)) = fun y' ↦ sigmoidArgX r y' := by
      ext y'
      simp [sigmoidArgX_def]
    rw [hfun, mul_one] at h2
    exact h2
  have hcomp := (hasDerivAt_sigmoid hb (sigmoidArgX r y)).comp y harg
  have heq : (sigmoid b ∘ sigmoidArgX r) = fun y' : ℝ ↦ sigmoid b (sigmoidArgX r y') := rfl
  rw [heq, mul_comm] at hcomp
  exact hcomp

/-- First-order derivative of `y ↦ sigmoid b (sigmoidArgX r y)` at `y = 1 / 2`. -/
theorem hasDerivAt_sigmoid_comp_argX_half {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ sigmoid b (sigmoidArgX r y')) (-r * (b / (1 + b) ^ 2)) (1 / 2) := by
  have h := hasDerivAt_sigmoid_comp_argX hb r (1 / 2)
  rwa [sigmoidArgX_half, neg_zero, Real.exp_zero, mul_one] at h

/-- Exact derivative of `x ↦ sigmoid b (sigmoidArgY r x)` at `x`. -/
theorem hasDerivAt_sigmoid_comp_argY {b : ℝ} (hb : 0 < b) (r x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ sigmoid b (sigmoidArgY r x'))
      (r * (b * Real.exp (-sigmoidArgY r x) / (1 + b * Real.exp (-sigmoidArgY r x)) ^ 2)) x := by
  have harg : HasDerivAt (fun x' : ℝ ↦ sigmoidArgY r x') r x := by
    have h1 : HasDerivAt (fun x' : ℝ ↦ x' - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    have h2 : HasDerivAt (fun x' : ℝ ↦ r * (x' - 1 / 2)) (r * 1) x := h1.const_mul r
    have hfun : (fun x' : ℝ ↦ r * (x' - 1 / 2)) = fun x' ↦ sigmoidArgY r x' := by
      ext x'
      simp [sigmoidArgY_def]
    rw [hfun, mul_one] at h2
    exact h2
  have hcomp := (hasDerivAt_sigmoid hb (sigmoidArgY r x)).comp x harg
  have heq : (sigmoid b ∘ sigmoidArgY r) = fun x' : ℝ ↦ sigmoid b (sigmoidArgY r x') := rfl
  rw [heq, mul_comm] at hcomp
  exact hcomp

/-- First-order derivative of `x ↦ sigmoid b (sigmoidArgY r x)` at `x = 1 / 2`. -/
theorem hasDerivAt_sigmoid_comp_argY_half {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ sigmoid b (sigmoidArgY r x')) (r * (b / (1 + b) ^ 2)) (1 / 2) := by
  have h := hasDerivAt_sigmoid_comp_argY hb r (1 / 2)
  rwa [sigmoidArgY_half, neg_zero, Real.exp_zero, mul_one] at h

/-- Derivative of `y ↦ sigmoid b (sigmoidArgX r y)` at `y = 1 / 2` for tuned steepness `b`. -/
theorem hasDerivAt_sigmoid_comp_argX_half_steadyState {r γ α_z δ_z : ℝ}
    (hb : 0 < steadyStateSteepness γ α_z δ_z) (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    HasDerivAt (fun y' : ℝ ↦ sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgX r y'))
      (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) (1 / 2) := by
  have h := hasDerivAt_sigmoid_comp_argX_half hb r
  rw [deriv_sigmoid_zero_steadyStateSteepness hden] at h
  exact h.congr_deriv (by ring)

/-- Derivative of `x ↦ sigmoid b (sigmoidArgY r x)` at `x = 1 / 2` for tuned steepness `b`. -/
theorem hasDerivAt_sigmoid_comp_argY_half_steadyState {r γ α_z δ_z : ℝ}
    (hb : 0 < steadyStateSteepness γ α_z δ_z) (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    HasDerivAt (fun x' : ℝ ↦ sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgY r x'))
      ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) (1 / 2) := by
  have h := hasDerivAt_sigmoid_comp_argY_half hb r
  rw [deriv_sigmoid_zero_steadyStateSteepness hden] at h
  exact h.congr_deriv (by ring)

/-! ### Steady-state Jacobian matrix `J(x^*, y^*, z^*)` -/

/-- Steady-state Jacobian matrix `J(x^*, y^*, z^*)` of the deterministic mean-field system
evaluated at `(x^*, y^*, z^*) = (1/2, 1/2, α_z / δ_z)`. -/
def jacobianSteadyState (r γ α_z δ_z V V₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![(V₁ / V) * (-1 - γ * (α_z / δ_z)),
        (V₁ / V) * (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)),
        (V₁ / V) * (-γ / 2)],
      ![(V₁ / V) * ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)),
        (V₁ / V) * (-1 - γ * (α_z / δ_z)),
        (V₁ / V) * (-γ / 2)],
      ![0, 0, -δ_z]]

lemma jacobianSteadyState_def (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ =
      Matrix.of
        ![![(V₁ / V) * (-1 - γ * (α_z / δ_z)),
            (V₁ / V) * (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)),
            (V₁ / V) * (-γ / 2)],
          ![(V₁ / V) * ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)),
            (V₁ / V) * (-1 - γ * (α_z / δ_z)),
            (V₁ / V) * (-γ / 2)],
          ![0, 0, -δ_z]] := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_zero_zero (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 0 0 = (V₁ / V) * (-1 - γ * (α_z / δ_z)) := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_zero_one (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 0 1 =
      (V₁ / V) * (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_zero_two (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 0 2 = (V₁ / V) * (-γ / 2) := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_one_zero (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 1 0 =
      (V₁ / V) * ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_one_one (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 1 1 = (V₁ / V) * (-1 - γ * (α_z / δ_z)) := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_one_two (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 1 2 = (V₁ / V) * (-γ / 2) := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_two_zero (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 2 0 = 0 := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_two_one (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 2 1 = 0 := by
  simp [jacobianSteadyState]

@[simp]
lemma jacobianSteadyState_two_two (r γ α_z δ_z V V₁ : ℝ) :
    jacobianSteadyState r γ α_z δ_z V V₁ 2 2 = -δ_z := by
  simp [jacobianSteadyState]

/-- Equivalence of entry `(2, 2)` with the factored form `(V₁ / V) * (-δ_z * (V / V₁))` when
`V ≠ 0` and `V₁ ≠ 0`. -/
lemma jacobianSteadyState_two_two_factored (r γ α_z δ_z : ℝ) {V V₁ : ℝ}
    (hV : V ≠ 0) (hV₁ : V₁ ≠ 0) :
    (V₁ / V) * (-δ_z * (V / V₁)) = jacobianSteadyState r γ α_z δ_z V V₁ 2 2 := by
  simp only [jacobianSteadyState_two_two]
  field_simp [hV, hV₁]

/-- Exact partial derivatives of `meanFieldDrift` along each coordinate axis at the steady state
agree with the entries of `jacobianSteadyState`. -/
theorem hasDerivAt_meanFieldDrift_steadyState (r γ α_z δ_z V V₁ : ℝ)
    (hb : 0 < steadyStateSteepness γ α_z δ_z) (hden : 1 + γ * (α_z / δ_z) ≠ 0)
    (i j : Fin 3) :
    HasDerivAt
      (fun t : ℝ ↦
        meanFieldDrift r γ α_z δ_z V V₁ (steadyStateSteepness γ α_z δ_z)
          (steadyState α_z δ_z + t • Pi.single j 1) i)
      (jacobianSteadyState r γ α_z δ_z V V₁ i j) 0 := by
  set b := steadyStateSteepness γ α_z δ_z
  have hhalf0 : (1 / 2 : ℝ) + 0 = 1 / 2 := add_zero _
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp only [meanFieldDrift_zero, Pi.add_apply, Pi.smul_apply, steadyState_zero, steadyState_one,
      steadyState_two, Pi.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
      smul_eq_mul, mul_one, mul_zero, add_zero, jacobianSteadyState_zero_zero]
    have h1 : HasDerivAt (fun _ : ℝ ↦ sigmoid b (sigmoidArgX r (1 / 2))) 0 0 :=
      hasDerivAt_const (0 : ℝ) _
    have ha : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 / 2)
    have hb' := ha.const_mul (γ * (α_z / δ_z))
    have h3 := ((h1.sub ha).sub hb').mul_const (V₁ / V)
    have hf : (fun y : ℝ ↦
        (((fun _ : ℝ ↦ sigmoid b (sigmoidArgX r (1 / 2))) - fun t : ℝ ↦ 1 / 2 + t) -
          fun y : ℝ ↦ γ * (α_z / δ_z) * (1 / 2 + y)) y * (V₁ / V)) =
        fun t : ℝ ↦ (sigmoid b (sigmoidArgX r (1 / 2)) - (1 / 2 + t) -
          γ * (1 / 2 + t) * (α_z / δ_z)) * (V₁ / V) := by
      ext t
      dsimp only [Pi.sub_apply]
      ring
    have hd : (0 - 1 - γ * (α_z / δ_z) * 1) * (V₁ / V) =
        V₁ / V * (-1 - γ * (α_z / δ_z)) := by ring
    rw [hf, hd] at h3
    exact h3
  · simp only [meanFieldDrift_zero, Pi.add_apply, Pi.smul_apply, steadyState_zero, steadyState_one,
      steadyState_two, Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, Fin.reduceEq,
      smul_eq_mul, mul_one, mul_zero, add_zero, jacobianSteadyState_zero_one]
    have hs : HasDerivAt (fun t : ℝ ↦ sigmoid b (sigmoidArgX r (1 / 2 + t)))
        (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t) 1 (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).const_add (1 / 2)
      have hbase := hasDerivAt_sigmoid_comp_argX_half_steadyState (r := r) hb hden
      rw [← hhalf0] at hbase
      have hcomp := hbase.comp (0 : ℝ) hid
      have heq : ((fun y' ↦ sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgX r y')) ∘
          fun t ↦ 1 / 2 + t) = fun t ↦ sigmoid b (sigmoidArgX r (1 / 2 + t)) := rfl
      rw [heq, mul_one] at hcomp
      exact hcomp
    have hlin : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) + γ * (1 / 2) * (α_z / δ_z)) 0 0 :=
      hasDerivAt_const (0 : ℝ) _
    have h3 := (hs.sub hlin).mul_const (V₁ / V)
    have hf : (fun y : ℝ ↦
        ((fun t : ℝ ↦ sigmoid b (sigmoidArgX r (1 / 2 + t))) -
          fun _ : ℝ ↦ (1 / 2 : ℝ) + γ * (1 / 2) * (α_z / δ_z)) y * (V₁ / V)) =
        fun t : ℝ ↦ (sigmoid b (sigmoidArgX r (1 / 2 + t)) - 1 / 2 -
          γ * (1 / 2) * (α_z / δ_z)) * (V₁ / V) := by
      ext t
      dsimp only [Pi.sub_apply]
      ring
    have hd : (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) - 0) * (V₁ / V) =
        V₁ / V * (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) := by ring
    rw [hf, hd] at h3
    exact h3
  · simp only [meanFieldDrift_zero, Pi.add_apply, Pi.smul_apply, steadyState_zero, steadyState_one,
      steadyState_two, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      smul_eq_mul, mul_one, mul_zero, add_zero, jacobianSteadyState_zero_two]
    have h1 : HasDerivAt (fun _ : ℝ ↦ sigmoid b (sigmoidArgX r (1 / 2)) - 1 / 2) 0 0 :=
      hasDerivAt_const (0 : ℝ) _
    have h2 : HasDerivAt (fun t : ℝ ↦ γ * (1 / 2) * (α_z / δ_z + t))
        (γ * (1 / 2) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (α_z / δ_z)).const_mul (γ * (1 / 2))
    have h3 := (h1.sub h2).mul_const (V₁ / V)
    have hd : (0 - γ * (1 / 2) * 1) * (V₁ / V) = V₁ / V * (-γ / 2) := by ring
    rw [hd] at h3
    exact h3
  · simp only [meanFieldDrift_one, Pi.add_apply, Pi.smul_apply, steadyState_zero, steadyState_one,
      steadyState_two, Pi.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
      smul_eq_mul, mul_one, mul_zero, add_zero, jacobianSteadyState_one_zero]
    have hs : HasDerivAt (fun t : ℝ ↦ sigmoid b (sigmoidArgY r (1 / 2 + t)))
        ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t) 1 (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).const_add (1 / 2)
      have hbase := hasDerivAt_sigmoid_comp_argY_half_steadyState (r := r) hb hden
      rw [← hhalf0] at hbase
      have hcomp := hbase.comp (0 : ℝ) hid
      have heq : ((fun x' ↦ sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgY r x')) ∘
          fun t ↦ 1 / 2 + t) = fun t ↦ sigmoid b (sigmoidArgY r (1 / 2 + t)) := rfl
      rw [heq, mul_one] at hcomp
      exact hcomp
    have hlin : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) + γ * (1 / 2) * (α_z / δ_z)) 0 0 :=
      hasDerivAt_const (0 : ℝ) _
    have h3 := (hs.sub hlin).mul_const (V₁ / V)
    have hf : (fun y : ℝ ↦
        ((fun t : ℝ ↦ sigmoid b (sigmoidArgY r (1 / 2 + t))) -
          fun _ : ℝ ↦ (1 / 2 : ℝ) + γ * (1 / 2) * (α_z / δ_z)) y * (V₁ / V)) =
        fun t : ℝ ↦ (sigmoid b (sigmoidArgY r (1 / 2 + t)) - 1 / 2 -
          γ * (1 / 2) * (α_z / δ_z)) * (V₁ / V) := by
      ext t
      dsimp only [Pi.sub_apply]
      ring
    have hd : ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) - 0) * (V₁ / V) =
        V₁ / V * ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) := by ring
    rw [hf, hd] at h3
    exact h3
  · simp only [meanFieldDrift_one, Pi.add_apply, Pi.smul_apply, steadyState_zero, steadyState_one,
      steadyState_two, Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, Fin.reduceEq,
      smul_eq_mul, mul_one, mul_zero, add_zero, jacobianSteadyState_one_one]
    have h1 : HasDerivAt (fun _ : ℝ ↦ sigmoid b (sigmoidArgY r (1 / 2))) 0 0 :=
      hasDerivAt_const (0 : ℝ) _
    have ha : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 / 2)
    have hb' := ha.const_mul (γ * (α_z / δ_z))
    have h3 := ((h1.sub ha).sub hb').mul_const (V₁ / V)
    have hf : (fun y : ℝ ↦
        (((fun _ : ℝ ↦ sigmoid b (sigmoidArgY r (1 / 2))) - fun t : ℝ ↦ 1 / 2 + t) -
          fun y : ℝ ↦ γ * (α_z / δ_z) * (1 / 2 + y)) y * (V₁ / V)) =
        fun t : ℝ ↦ (sigmoid b (sigmoidArgY r (1 / 2)) - (1 / 2 + t) -
          γ * (1 / 2 + t) * (α_z / δ_z)) * (V₁ / V) := by
      ext t
      dsimp only [Pi.sub_apply]
      ring
    have hd : (0 - 1 - γ * (α_z / δ_z) * 1) * (V₁ / V) =
        V₁ / V * (-1 - γ * (α_z / δ_z)) := by ring
    rw [hf, hd] at h3
    exact h3
  · simp only [meanFieldDrift_one, Pi.add_apply, Pi.smul_apply, steadyState_zero, steadyState_one,
      steadyState_two, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      smul_eq_mul, mul_one, mul_zero, add_zero, jacobianSteadyState_one_two]
    have h1 : HasDerivAt (fun _ : ℝ ↦ sigmoid b (sigmoidArgY r (1 / 2)) - 1 / 2) 0 0 :=
      hasDerivAt_const (0 : ℝ) _
    have h2 : HasDerivAt (fun t : ℝ ↦ γ * (1 / 2) * (α_z / δ_z + t))
        (γ * (1 / 2) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (α_z / δ_z)).const_mul (γ * (1 / 2))
    have h3 := (h1.sub h2).mul_const (V₁ / V)
    have hd : (0 - γ * (1 / 2) * 1) * (V₁ / V) = V₁ / V * (-γ / 2) := by ring
    rw [hd] at h3
    exact h3
  · simp only [meanFieldDrift_two, Pi.add_apply, Pi.smul_apply, steadyState_two, Pi.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_zero, add_zero, jacobianSteadyState_two_zero]
    exact hasDerivAt_const (0 : ℝ) _
  · simp only [meanFieldDrift_two, Pi.add_apply, Pi.smul_apply, steadyState_two, Pi.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_zero, add_zero, jacobianSteadyState_two_one]
    exact hasDerivAt_const (0 : ℝ) _
  · simp only [meanFieldDrift_two, Pi.add_apply, Pi.smul_apply, steadyState_two, Pi.single_apply,
      Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, jacobianSteadyState_two_two]
    have h1 : HasDerivAt (fun _ : ℝ ↦ α_z) 0 0 := hasDerivAt_const (0 : ℝ) _
    have h2 : HasDerivAt (fun t : ℝ ↦ δ_z * (α_z / δ_z + t)) (δ_z * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (α_z / δ_z)).const_mul δ_z
    have h3 := h1.sub h2
    have hd : 0 - δ_z * 1 = -δ_z := by ring
    rw [hd] at h3
    exact h3

/-! ### Characteristic polynomial and eigenvalues of `J(x^*, y^*, z^*)` -/

/-- Exact factorization of the real characteristic polynomial of `jacobianSteadyState`. -/
theorem charpoly_jacobianSteadyState (r γ α_z δ_z V V₁ : ℝ) :
    (jacobianSteadyState r γ α_z δ_z V V₁).charpoly =
      (Polynomial.X + Polynomial.C δ_z) *
        ((Polynomial.X + Polynomial.C ((V₁ / V) * (1 + γ * (α_z / δ_z)))) ^ 2 +
          Polynomial.C (((V₁ / V) * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) ^ 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
    Fin.reduceEq, one_ne_zero, sub_zero, zero_sub, jacobianSteadyState_zero_zero,
    jacobianSteadyState_zero_one, jacobianSteadyState_one_zero, jacobianSteadyState_one_one,
    jacobianSteadyState_two_zero, jacobianSteadyState_two_one, jacobianSteadyState_two_two,
    map_zero, map_neg, map_add, map_sub, map_mul, map_pow]
  ring

/-- Real negative eigenvalue `λ_1 = -δ_z` of `jacobianSteadyState`. -/
def eigenvalue1 (δ_z : ℝ) : ℂ :=
  -(δ_z : ℂ)

/-- First complex-conjugate eigenvalue `λ_2` of `jacobianSteadyState`. -/
def eigenvalue2 (r γ α_z δ_z V V₁ : ℝ) : ℂ :=
  ((V₁ / V : ℝ) : ℂ) *
    (-(1 + (γ : ℂ) * ((α_z : ℂ) / (δ_z : ℂ))) +
      Complex.I * ((r / 4 : ℝ) : ℂ) * (1 - (γ : ℂ) ^ 2 * ((α_z : ℂ) / (δ_z : ℂ)) ^ 2))

/-- Second complex-conjugate eigenvalue `λ_3` of `jacobianSteadyState`. -/
def eigenvalue3 (r γ α_z δ_z V V₁ : ℝ) : ℂ :=
  ((V₁ / V : ℝ) : ℂ) *
    (-(1 + (γ : ℂ) * ((α_z : ℂ) / (δ_z : ℂ))) -
      Complex.I * ((r / 4 : ℝ) : ℂ) * (1 - (γ : ℂ) ^ 2 * ((α_z : ℂ) / (δ_z : ℂ)) ^ 2))

lemma eigenvalue1_def (δ_z : ℝ) : eigenvalue1 δ_z = -(δ_z : ℂ) := by
  simp [eigenvalue1]

lemma eigenvalue2_def (r γ α_z δ_z V V₁ : ℝ) :
    eigenvalue2 r γ α_z δ_z V V₁ =
      ((V₁ / V : ℝ) : ℂ) *
        (-(1 + (γ : ℂ) * ((α_z : ℂ) / (δ_z : ℂ))) +
          Complex.I * ((r / 4 : ℝ) : ℂ) * (1 - (γ : ℂ) ^ 2 * ((α_z : ℂ) / (δ_z : ℂ)) ^ 2)) := by
  simp [eigenvalue2]

lemma eigenvalue3_def (r γ α_z δ_z V V₁ : ℝ) :
    eigenvalue3 r γ α_z δ_z V V₁ =
      ((V₁ / V : ℝ) : ℂ) *
        (-(1 + (γ : ℂ) * ((α_z : ℂ) / (δ_z : ℂ))) -
          Complex.I * ((r / 4 : ℝ) : ℂ) * (1 - (γ : ℂ) ^ 2 * ((α_z : ℂ) / (δ_z : ℂ)) ^ 2)) := by
  simp [eigenvalue3]

/-- Complex conjugate relation `λ_3 = conj(λ_2)`. -/
theorem eigenvalue3_eq_conj_eigenvalue2 (r γ α_z δ_z V V₁ : ℝ) :
    eigenvalue3 r γ α_z δ_z V V₁ = starRingEnd ℂ (eigenvalue2 r γ α_z δ_z V V₁) := by
  simp only [eigenvalue2_def, eigenvalue3_def, map_mul, map_add, map_sub, map_neg, map_one,
    map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Complete linear factorization over `ℂ` of the characteristic polynomial of
`jacobianSteadyState`. -/
theorem charpoly_jacobianSteadyState_complex (r γ α_z δ_z V V₁ : ℝ) :
    ((jacobianSteadyState r γ α_z δ_z V V₁).map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - Polynomial.C (eigenvalue1 δ_z)) *
        (Polynomial.X - Polynomial.C (eigenvalue2 r γ α_z δ_z V V₁)) *
        (Polynomial.X - Polynomial.C (eigenvalue3 r γ α_z δ_z V V₁)) := by
  set a : ℂ := ((V₁ / V : ℝ) : ℂ) * (1 + (γ : ℂ) * ((α_z : ℂ) / (δ_z : ℂ)))
  set b : ℂ := ((V₁ / V : ℝ) : ℂ) * ((r / 4 : ℝ) : ℂ) *
    (1 - (γ : ℂ) ^ 2 * ((α_z : ℂ) / (δ_z : ℂ)) ^ 2)
  have he2 : eigenvalue2 r γ α_z δ_z V V₁ = -a + Complex.I * b := by
    simp only [eigenvalue2_def, a, b]
    ring
  have he3 : eigenvalue3 r γ α_z δ_z V V₁ = -a - Complex.I * b := by
    simp only [eigenvalue3_def, a, b]
    ring
  rw [Matrix.charpoly_map, charpoly_jacobianSteadyState, eigenvalue1_def, he2, he3]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow,
    map_neg, sub_neg_eq_add]
  conv_rhs => rw [mul_assoc]
  refine congr_arg₂ (· * ·) rfl ?_
  have hsq : (Polynomial.C (Complex.I * b)) ^ 2 = -Polynomial.C (b ^ 2) := by
    rw [← map_pow, mul_pow, Complex.I_sq, neg_one_mul, map_neg]
  dsimp only [a, b] at hsq ⊢
  simp only [map_add, map_sub, map_neg, Complex.ofReal_div] at hsq ⊢
  rw [← sub_neg_eq_add, ← hsq]
  ring

@[simp]
lemma re_eigenvalue1 (δ_z : ℝ) : (eigenvalue1 δ_z).re = -δ_z := by
  simp [eigenvalue1]

@[simp]
lemma im_eigenvalue1 (δ_z : ℝ) : (eigenvalue1 δ_z).im = 0 := by
  simp [eigenvalue1]

lemma re_eigenvalue2 (r γ α_z δ_z V V₁ : ℝ) :
    (eigenvalue2 r γ α_z δ_z V V₁).re = -(V₁ / V) * (1 + γ * (α_z / δ_z)) := by
  simp only [eigenvalue2, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im]
  ring

lemma im_eigenvalue2 (r γ α_z δ_z V V₁ : ℝ) :
    (eigenvalue2 r γ α_z δ_z V V₁).im =
      (V₁ / V) * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) := by
  simp only [eigenvalue2, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.mul_re, Complex.add_re]
  ring

lemma re_eigenvalue3 (r γ α_z δ_z V V₁ : ℝ) :
    (eigenvalue3 r γ α_z δ_z V V₁).re = -(V₁ / V) * (1 + γ * (α_z / δ_z)) := by
  rw [eigenvalue3_eq_conj_eigenvalue2, Complex.conj_re, re_eigenvalue2]

lemma im_eigenvalue3 (r γ α_z δ_z V V₁ : ℝ) :
    (eigenvalue3 r γ α_z δ_z V V₁).im =
      -((V₁ / V) * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) := by
  rw [eigenvalue3_eq_conj_eigenvalue2, Complex.conj_im, im_eigenvalue2]

/-- Strictly negative real part of `λ_1` for `δ_z > 0`. -/
theorem re_eigenvalue1_neg {δ_z : ℝ} (hδ : 0 < δ_z) :
    (eigenvalue1 δ_z).re < 0 := by
  rw [re_eigenvalue1]
  linarith

/-- Strictly negative real part of `λ_2` for positive volumes and nonnegative kinetic rates. -/
theorem re_eigenvalue2_neg {r γ α_z δ_z V V₁ : ℝ}
    (hδ : 0 < δ_z) (hα : 0 ≤ α_z) (hγ : 0 ≤ γ) (hV : 0 < V) (hV₁ : 0 < V₁) :
    (eigenvalue2 r γ α_z δ_z V V₁).re < 0 := by
  rw [re_eigenvalue2]
  have hvol : 0 < V₁ / V := div_pos hV₁ hV
  have hfac : 0 < 1 + γ * (α_z / δ_z) := by positivity
  have hpos : 0 < (V₁ / V) * (1 + γ * (α_z / δ_z)) := mul_pos hvol hfac
  linarith

/-- Strictly negative real part of `λ_3` for positive volumes and nonnegative kinetic rates. -/
theorem re_eigenvalue3_neg {r γ α_z δ_z V V₁ : ℝ}
    (hδ : 0 < δ_z) (hα : 0 ≤ α_z) (hγ : 0 ≤ γ) (hV : 0 < V) (hV₁ : 0 < V₁) :
    (eigenvalue3 r γ α_z δ_z V V₁).re < 0 := by
  rw [re_eigenvalue3]
  have hvol : 0 < V₁ / V := div_pos hV₁ hV
  have hfac : 0 < 1 + γ * (α_z / δ_z) := by positivity
  have hpos : 0 < (V₁ / V) * (1 + γ * (α_z / δ_z)) := mul_pos hvol hfac
  linarith

/-- Nonzero imaginary part of `λ_2` in the oscillatory regime `r > 0` and
`1 - γ * (α_z / δ_z) > 0`. -/
theorem im_eigenvalue2_ne_zero {r γ α_z δ_z V V₁ : ℝ}
    (hr : 0 < r) (hV : 0 < V) (hV₁ : 0 < V₁) (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 < δ_z)
    (hcond : 0 < 1 - γ * (α_z / δ_z)) :
    (eigenvalue2 r γ α_z δ_z V V₁).im ≠ 0 := by
  rw [im_eigenvalue2]
  have hvol : 0 < V₁ / V := div_pos hV₁ hV
  have hr4 : 0 < r / 4 := by linarith
  have hplus : 0 < 1 + γ * (α_z / δ_z) := by positivity
  have hdiff : 1 - γ ^ 2 * (α_z / δ_z) ^ 2 =
      (1 - γ * (α_z / δ_z)) * (1 + γ * (α_z / δ_z)) := by ring
  have hprod : 0 < 1 - γ ^ 2 * (α_z / δ_z) ^ 2 := by
    rw [hdiff]
    exact mul_pos hcond hplus
  have hpos : 0 < (V₁ / V) * (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) :=
    mul_pos (mul_pos hvol hr4) hprod
  exact hpos.ne'

/-! ### Linear noise approximation: linearized drift and diffusion matrix `G` -/

/-- Directional derivative of `meanFieldDrift` at `steadyState α_z δ_z` along a fluctuation vector
`ζ = (ξ_x, ξ_y, ξ_z)` equals `(J *ᵥ ζ) i`, giving the linearized LNA drift term. -/
theorem hasDerivAt_meanFieldDrift_dir_steadyState (r γ α_z δ_z V V₁ : ℝ)
    (hb : 0 < steadyStateSteepness γ α_z δ_z) (hden : 1 + γ * (α_z / δ_z) ≠ 0)
    (ζ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt
      (fun ε : ℝ ↦
        meanFieldDrift r γ α_z δ_z V V₁ (steadyStateSteepness γ α_z δ_z)
          (steadyState α_z δ_z + ε • ζ) i)
      ((jacobianSteadyState r γ α_z δ_z V V₁).mulVec ζ i) 0 := by
  set b := steadyStateSteepness γ α_z δ_z
  have hhalf0 : (1 / 2 : ℝ) + 0 * ζ 1 = 1 / 2 := by ring
  have hhalf0' : (1 / 2 : ℝ) + 0 * ζ 0 = 1 / 2 := by ring
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp only [meanFieldDrift_zero, Pi.add_apply, Pi.smul_apply, steadyState_zero, steadyState_one,
      steadyState_two, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      jacobianSteadyState_zero_zero, jacobianSteadyState_zero_one, jacobianSteadyState_zero_two]
    have hsig : HasDerivAt (fun ε : ℝ ↦ sigmoid b (sigmoidArgX r (1 / 2 + ε * ζ 1)))
        (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 1) 0 := by
      have hy : HasDerivAt (fun ε : ℝ ↦ 1 / 2 + ε * ζ 1) (1 * ζ 1) (0 : ℝ) :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (ζ 1)).const_add (1 / 2)
      have hbase := hasDerivAt_sigmoid_comp_argX_half_steadyState (r := r) hb hden
      rw [← hhalf0] at hbase
      have hcomp := hbase.comp (0 : ℝ) hy
      have heq : ((fun y' ↦ sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgX r y')) ∘
          fun ε ↦ 1 / 2 + ε * ζ 1) =
          fun ε ↦ sigmoid b (sigmoidArgX r (1 / 2 + ε * ζ 1)) := rfl
      have hd : (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) * (1 * ζ 1) =
          -(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 1 := by ring
      rw [heq, hd] at hcomp
      exact hcomp
    have hx : HasDerivAt (fun ε : ℝ ↦ 1 / 2 + ε * ζ 0) (1 * ζ 0) (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (ζ 0)).const_add (1 / 2)
    have hz : HasDerivAt (fun ε : ℝ ↦ α_z / δ_z + ε * ζ 2) (1 * ζ 2) (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (ζ 2)).const_add (α_z / δ_z)
    have hxz := hx.mul hz
    have htot := ((hsig.sub hx).sub (hxz.const_mul γ)).mul_const (V₁ / V)
    have hf : (fun y : ℝ ↦
        (((fun ε : ℝ ↦ sigmoid b (sigmoidArgX r (1 / 2 + ε * ζ 1))) -
          fun ε : ℝ ↦ 1 / 2 + ε * ζ 0) -
          fun y : ℝ ↦ γ * ((fun ε : ℝ ↦ 1 / 2 + ε * ζ 0) *
            fun ε : ℝ ↦ α_z / δ_z + ε * ζ 2) y) y * (V₁ / V)) =
        fun ε : ℝ ↦ (sigmoid b (sigmoidArgX r (1 / 2 + ε * ζ 1)) - (1 / 2 + ε * ζ 0) -
          γ * (1 / 2 + ε * ζ 0) * (α_z / δ_z + ε * ζ 2)) * (V₁ / V) := by
      ext ε
      dsimp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have hd : (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 1 - 1 * ζ 0 -
        γ * (1 * ζ 0 * (α_z / δ_z + 0 * ζ 2) + (1 / 2 + 0 * ζ 0) * (1 * ζ 2))) * (V₁ / V) =
        V₁ / V * (-1 - γ * (α_z / δ_z)) * ζ 0 +
          V₁ / V * (-(r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) * ζ 1 +
          V₁ / V * (-γ / 2) * ζ 2 := by ring
    rw [hf, hd] at htot
    exact htot
  · simp only [meanFieldDrift_one, Pi.add_apply, Pi.smul_apply, steadyState_zero, steadyState_one,
      steadyState_two, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      jacobianSteadyState_one_zero, jacobianSteadyState_one_one, jacobianSteadyState_one_two]
    have hsig : HasDerivAt (fun ε : ℝ ↦ sigmoid b (sigmoidArgY r (1 / 2 + ε * ζ 0)))
        ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 0) 0 := by
      have hx : HasDerivAt (fun ε : ℝ ↦ 1 / 2 + ε * ζ 0) (1 * ζ 0) (0 : ℝ) :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (ζ 0)).const_add (1 / 2)
      have hbase := hasDerivAt_sigmoid_comp_argY_half_steadyState (r := r) hb hden
      rw [← hhalf0'] at hbase
      have hcomp := hbase.comp (0 : ℝ) hx
      have heq : ((fun x' ↦ sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgY r x')) ∘
          fun ε ↦ 1 / 2 + ε * ζ 0) =
          fun ε ↦ sigmoid b (sigmoidArgY r (1 / 2 + ε * ζ 0)) := rfl
      have hd : ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) * (1 * ζ 0) =
          (r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 0 := by ring
      rw [heq, hd] at hcomp
      exact hcomp
    have hy : HasDerivAt (fun ε : ℝ ↦ 1 / 2 + ε * ζ 1) (1 * ζ 1) (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (ζ 1)).const_add (1 / 2)
    have hz : HasDerivAt (fun ε : ℝ ↦ α_z / δ_z + ε * ζ 2) (1 * ζ 2) (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (ζ 2)).const_add (α_z / δ_z)
    have hyz := hy.mul hz
    have htot := ((hsig.sub hy).sub (hyz.const_mul γ)).mul_const (V₁ / V)
    have hf : (fun y : ℝ ↦
        (((fun ε : ℝ ↦ sigmoid b (sigmoidArgY r (1 / 2 + ε * ζ 0))) -
          fun ε : ℝ ↦ 1 / 2 + ε * ζ 1) -
          fun y : ℝ ↦ γ * ((fun ε : ℝ ↦ 1 / 2 + ε * ζ 1) *
            fun ε : ℝ ↦ α_z / δ_z + ε * ζ 2) y) y * (V₁ / V)) =
        fun ε : ℝ ↦ (sigmoid b (sigmoidArgY r (1 / 2 + ε * ζ 0)) - (1 / 2 + ε * ζ 1) -
          γ * (1 / 2 + ε * ζ 1) * (α_z / δ_z + ε * ζ 2)) * (V₁ / V) := by
      ext ε
      dsimp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have hd : ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2) * ζ 0 - 1 * ζ 1 -
        γ * (1 * ζ 1 * (α_z / δ_z + 0 * ζ 2) + (1 / 2 + 0 * ζ 1) * (1 * ζ 2))) * (V₁ / V) =
        V₁ / V * ((r / 4) * (1 - γ ^ 2 * (α_z / δ_z) ^ 2)) * ζ 0 +
          V₁ / V * (-1 - γ * (α_z / δ_z)) * ζ 1 +
          V₁ / V * (-γ / 2) * ζ 2 := by ring
    rw [hf, hd] at htot
    exact htot
  · simp only [meanFieldDrift_two, Pi.add_apply, Pi.smul_apply, steadyState_two, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, jacobianSteadyState_two_zero,
      jacobianSteadyState_two_one, jacobianSteadyState_two_two]
    have h1 : HasDerivAt (fun _ : ℝ ↦ α_z) 0 0 := hasDerivAt_const (0 : ℝ) _
    have hz : HasDerivAt (fun ε : ℝ ↦ δ_z * (α_z / δ_z + ε * ζ 2)) (δ_z * (1 * ζ 2)) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (ζ 2)).const_add (α_z / δ_z)).const_mul δ_z
    have htot := h1.sub hz
    have hd : 0 - δ_z * (1 * ζ 2) = 0 * ζ 0 + 0 * ζ 1 + -δ_z * ζ 2 := by ring
    rw [hd] at htot
    exact htot

/-- Diagonal diffusion matrix `G` in the linear noise approximation evaluated at steady state. -/
def lnaDiffusionMatrix (γ α_z δ_z V V₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![
    (V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z)),
    (V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z)),
    Real.sqrt (2 * α_z)
  ]

lemma lnaDiffusionMatrix_def (γ α_z δ_z V V₁ : ℝ) :
    lnaDiffusionMatrix γ α_z δ_z V V₁ =
      Matrix.diagonal ![
        (V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z)),
        (V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z)),
        Real.sqrt (2 * α_z)
      ] := by
  simp [lnaDiffusionMatrix]

@[simp]
lemma lnaDiffusionMatrix_zero_zero (γ α_z δ_z V V₁ : ℝ) :
    lnaDiffusionMatrix γ α_z δ_z V V₁ 0 0 = (V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z)) := by
  simp [lnaDiffusionMatrix]

@[simp]
lemma lnaDiffusionMatrix_one_one (γ α_z δ_z V V₁ : ℝ) :
    lnaDiffusionMatrix γ α_z δ_z V V₁ 1 1 = (V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z)) := by
  simp [lnaDiffusionMatrix]

@[simp]
lemma lnaDiffusionMatrix_two_two (γ α_z δ_z V V₁ : ℝ) :
    lnaDiffusionMatrix γ α_z δ_z V V₁ 2 2 = Real.sqrt (2 * α_z) := by
  simp [lnaDiffusionMatrix]

@[simp]
lemma lnaDiffusionMatrix_of_ne (γ α_z δ_z V V₁ : ℝ) {i j : Fin 3} (h : i ≠ j) :
    lnaDiffusionMatrix γ α_z δ_z V V₁ i j = 0 := by
  simp [lnaDiffusionMatrix, h]

/-- Evaluating the nonlinear Kramers–Moyal noise-scale matrix `kramersMoyalNoiseScale` at the
equilibrium `(1/2, 1/2, α_z / δ_z)` and tuned steepness `b = steadyStateSteepness γ α_z δ_z`
yields the diagonal LNA diffusion matrix `G`. -/
theorem kramersMoyalNoiseScale_steadyState_eq {r γ α_z δ_z V V₁ : ℝ}
    (hδ : δ_z ≠ 0) (hden : 1 + γ * (α_z / δ_z) ≠ 0) :
    kramersMoyalNoiseScale r γ α_z δ_z V V₁ (steadyStateSteepness γ α_z δ_z)
      (steadyState α_z δ_z) = lnaDiffusionMatrix γ α_z δ_z V V₁ := by
  have hx : 1 / 2 + γ * (1 / 2) * (α_z / δ_z) +
      sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgX r (1 / 2)) =
      1 + γ * (α_z / δ_z) := by
    rw [sigmoidArgX_half, sigmoid_zero_steadyStateSteepness hden]
    ring
  have hy : 1 / 2 + γ * (1 / 2) * (α_z / δ_z) +
      sigmoid (steadyStateSteepness γ α_z δ_z) (sigmoidArgY r (1 / 2)) =
      1 + γ * (α_z / δ_z) := by
    rw [sigmoidArgY_half, sigmoid_zero_steadyStateSteepness hden]
    ring
  have hz : (α_z / δ_z) * δ_z + α_z = 2 * α_z := by
    field_simp [hδ]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kramersMoyalNoiseScale_def,
      lnaDiffusionMatrix_def, Matrix.diagonal_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
      Fin.reduceEq, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, steadyState_zero, steadyState_one, steadyState_two]
  · rw [hx]
  · rw [hy]
  · rw [hz]

/-- Outer-product identity
`G * Gᵀ = diag((V₁/V)^2 (1 + γ α_z/δ_z), (V₁/V)^2 (1 + γ α_z/δ_z), 2 α_z)` entering the LNA
power spectral density matrix `P(ω) = Φ⁻¹ G Gᵀ (Φ⁻¹)†`. -/
theorem lnaDiffusionMatrix_mul_transpose {γ α_z δ_z V V₁ : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α_z) (hδ : 0 < δ_z) :
    lnaDiffusionMatrix γ α_z δ_z V V₁ * (lnaDiffusionMatrix γ α_z δ_z V V₁).transpose =
      Matrix.diagonal ![
        (V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)),
        (V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)),
        2 * α_z
      ] := by
  have h1 : 0 ≤ 1 + γ * (α_z / δ_z) := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, lnaDiffusionMatrix, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_ne_one, ↓reduceIte, Fin.reduceEq, one_ne_zero, mul_zero, zero_mul,
      add_zero, zero_add]
  · calc ((V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z))) *
          ((V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z)))
      _ = (V₁ / V) ^ 2 *
          (Real.sqrt (1 + γ * (α_z / δ_z)) * Real.sqrt (1 + γ * (α_z / δ_z))) := by ring
      _ = (V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) := by rw [Real.mul_self_sqrt h1]
  · calc ((V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z))) *
          ((V₁ / V) * Real.sqrt (1 + γ * (α_z / δ_z)))
      _ = (V₁ / V) ^ 2 *
          (Real.sqrt (1 + γ * (α_z / δ_z)) * Real.sqrt (1 + γ * (α_z / δ_z))) := by ring
      _ = (V₁ / V) ^ 2 * (1 + γ * (α_z / δ_z)) := by rw [Real.mul_self_sqrt h1]
  · rw [Real.mul_self_sqrt (by positivity : 0 ≤ 2 * α_z)]

end

end Papers.arxiv_2606_19181
