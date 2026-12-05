module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripDirichlet

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Planar Strip Exit-Point Fourier Formulas, Matrix Modes, Parity, and BVP Uniqueness

Defines the explicit strip Fourier transform expressions (`stripFourierU{0,1,2,3}`), extended
continuously across `α = 0`, proves their algebraic Fourier identities (`\label{algebrain}`),
boundary conditions (`\label{stripboundarycon}`), conjugate parity (`ũ_j(-α) = star (ũ_j(α))`),
reduced and unreduced ODEs (`\label{bivFouriersys}`, `\label{bivFouriersys2}`), eigenvalue and
eigenvector equations (`\label{smallvi}`), and uniqueness on `[0, L]` for the coupled complex
boundary-value ODE system in Section 4 (`L478–550`) of `arXiv:2605.05430`.

## Main declarations

* `stripFourierFreq`, `stripFourierRate`, `stripFourierCoeffPlus`, `stripFourierCoeffMinus`,
  `stripFourierDenom`, `stripFourierU1`, `stripFourierU3`, `stripFourierU0`, `stripFourierU2`.
* `stripFourierU1_upper_bc`, `stripFourierU3_lower_bc`, `stripFourierU0_fourier_pde`,
  `stripFourierU2_fourier_pde`, `stripFourierU0_add_stripFourierU2`,
  `stripFourierU1_neg`, `stripFourierU3_neg`, `stripFourierU0_neg`, `stripFourierU2_neg`.
* `hasDerivAt_stripFourierU1`, `hasDerivAt_stripFourierU3`,
  `hasDerivAt_stripFourierU1_unreduced`, `hasDerivAt_stripFourierU3_unreduced`.
* `stripFourierMat`, `stripFourierEigval₀`, `stripFourierEigval₁`, `stripFourierEigvec₀`,
  `stripFourierEigvec₁`, `stripFourierMat_mulVec_eigvec₀`, `stripFourierMat_mulVec_eigvec₁`,
  `eqOn_Icc_of_complex_symm_coupled_bvp`.

## Source correspondence

Formalizes the analytic Fourier BVP framework in Section 4 (`L478–550`) of `arXiv:2605.05430`:
* `\label{algebrain}`: `stripFourierU0_fourier_pde`, `stripFourierU2_fourier_pde`,
  `stripFourierU0_add_stripFourierU2`.
* `\label{stripboundarycon}`, `\label{bivFouriersys}`, `\label{bivFouriersys2}`:
  `stripFourierU1_upper_bc`, `stripFourierU3_lower_bc`,
  `hasDerivAt_stripFourierU1_unreduced`, `hasDerivAt_stripFourierU3_unreduced`,
  `hasDerivAt_stripFourierU1`, `hasDerivAt_stripFourierU3`.
* `\label{smallvi}`, `\label{uhat1solu}`, `\label{uhat3solu}`:
  `stripFourierMat_mulVec_eigvec₀`, `stripFourierMat_mulVec_eigvec₁`,
  `eqOn_Icc_of_complex_symm_coupled_bvp`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter Matrix Set Topology
open scoped Matrix

/-! ### 1. Strip Fourier Formulas, Parity, ODEs, Matrix Modes, and BVP Uniqueness -/

section StripFourierTransform

/-- Characteristic frequency `κ(α) = √(λ² + α² c²)` in the strip Fourier transform. -/
@[expose] def stripFourierFreq (c lam α : ℝ) : ℝ :=
  Real.sqrt (lam ^ 2 + α ^ 2 * c ^ 2)

theorem stripFourierFreq_def (c lam α : ℝ) :
    stripFourierFreq c lam α = Real.sqrt (lam ^ 2 + α ^ 2 * c ^ 2) := rfl

/-- Exponential decay rate `θ(α) = |α| λ / √(λ² + α² c²)` in `y`. -/
@[expose] def stripFourierRate (c lam α : ℝ) : ℝ :=
  |α| * lam / stripFourierFreq c lam α

theorem stripFourierRate_def (c lam α : ℝ) :
    stripFourierRate c lam α = |α| * lam / stripFourierFreq c lam α := rfl

/-- Positive mode amplitude `(√(λ² + α² c²) + |α| c)²`. -/
@[expose] def stripFourierCoeffPlus (c lam α : ℝ) : ℝ :=
  (stripFourierFreq c lam α + |α| * c) ^ 2

theorem stripFourierCoeffPlus_def (c lam α : ℝ) :
    stripFourierCoeffPlus c lam α = (stripFourierFreq c lam α + |α| * c) ^ 2 := rfl

/-- Negative mode amplitude `(√(λ² + α² c²) - |α| c)²`. -/
@[expose] def stripFourierCoeffMinus (c lam α : ℝ) : ℝ :=
  (stripFourierFreq c lam α - |α| * c) ^ 2

theorem stripFourierCoeffMinus_def (c lam α : ℝ) :
    stripFourierCoeffMinus c lam α = (stripFourierFreq c lam α - |α| * c) ^ 2 := rfl

/-- Common denominator `A₊(α) exp(θ(α) L) - A₋(α) exp(-θ(α) L)` of the strip Fourier transforms. -/
@[expose] def stripFourierDenom (L c lam α : ℝ) : ℝ :=
  stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * L) -
    stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * L)

theorem stripFourierDenom_def (L c lam α : ℝ) :
    stripFourierDenom L c lam α =
      stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * L) -
        stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * L) := rfl

theorem stripFourierFreq_sq {c lam α : ℝ} :
    stripFourierFreq c lam α ^ 2 = lam ^ 2 + α ^ 2 * c ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem stripFourierFreq_pos (c : ℝ) {lam : ℝ} (α : ℝ) (hlam : 0 < lam) :
    0 < stripFourierFreq c lam α :=
  Real.sqrt_pos.mpr (by positivity)

theorem abs_mul_lt_stripFourierFreq {c lam α : ℝ} (hlam : 0 < lam) :
    |α| * |c| < stripFourierFreq c lam α := by
  have hsq : (|α| * |c|) ^ 2 < stripFourierFreq c lam α ^ 2 := by
    rw [stripFourierFreq_sq, mul_pow, sq_abs, sq_abs]; nlinarith [sq_pos_of_pos hlam]
  have hκ := stripFourierFreq_pos c α hlam
  nlinarith [abs_nonneg α, abs_nonneg c]

theorem stripFourierDenom_pos {L c lam α : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (hα : α ≠ 0) : 0 < stripFourierDenom L c lam α := by
  have hκ := stripFourierFreq_pos c α hlam
  have hlt : |α| * c < stripFourierFreq c lam α := by
    simpa [abs_of_pos hc] using abs_mul_lt_stripFourierFreq (c := c) (α := α) hlam
  have hA_lt : stripFourierCoeffMinus c lam α < stripFourierCoeffPlus c lam α := by
    have hdiff : stripFourierCoeffPlus c lam α - stripFourierCoeffMinus c lam α =
        4 * stripFourierFreq c lam α * |α| * c := by
      dsimp only [stripFourierCoeffPlus, stripFourierCoeffMinus]; ring
    linarith [show 0 < 4 * stripFourierFreq c lam α * |α| * c from
      mul_pos (mul_pos (mul_pos (by norm_num) hκ) (abs_pos.mpr hα)) hc]
  have hθ_pos : 0 < stripFourierRate c lam α * L :=
    mul_pos (div_pos (mul_pos (abs_pos.mpr hα) hlam) hκ) hL
  have hexp_lt : Real.exp (-stripFourierRate c lam α * L) <
      Real.exp (stripFourierRate c lam α * L) := by
    rw [neg_mul]; exact Real.exp_lt_exp.mpr (by linarith)
  dsimp only [stripFourierDenom, stripFourierCoeffMinus] at hA_lt ⊢
  nlinarith [sq_nonneg (stripFourierFreq c lam α - |α| * c),
    Real.exp_pos (-stripFourierRate c lam α * L)]

/-- Fourier transform `ũ₁(α, y; z)` for initial upward direction `d₁` (`\label{uhat1solu}`),
extended by its continuous limit `λ (L - y) / (λ L + 2 c)` at `α = 0`. -/
@[expose] def stripFourierU1 (L c lam α y z : ℝ) : ℂ :=
  if α = 0 then ((lam * (L - y) / (lam * L + 2 * c) : ℝ) : ℂ)
  else
    ((2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
        stripFourierDenom L c lam α : ℝ) : ℂ) *
      Complex.exp (Complex.I * α * z)

theorem stripFourierU1_zero (L c lam y z : ℝ) :
    stripFourierU1 L c lam 0 y z = ((lam * (L - y) / (lam * L + 2 * c) : ℝ) : ℂ) := by
  simp [stripFourierU1]

theorem stripFourierU1_of_ne_zero {L c lam α y z : ℝ} (hα : α ≠ 0) :
    stripFourierU1 L c lam α y z =
      ((2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
          stripFourierDenom L c lam α : ℝ) : ℂ) *
        Complex.exp (Complex.I * α * z) := by
  simp [stripFourierU1, hα]

/-- Fourier transform `ũ₃(α, y; z)` for initial downward direction `d₃` (`\label{uhat3solu}`),
extended by its continuous limit `(2 c + λ (L - y)) / (λ L + 2 c)` at `α = 0`. -/
@[expose] def stripFourierU3 (L c lam α y z : ℝ) : ℂ :=
  if α = 0 then (((2 * c + lam * (L - y)) / (lam * L + 2 * c) : ℝ) : ℂ)
  else
    Complex.exp (Complex.I * α * z) *
      (((stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
          stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
          stripFourierDenom L c lam α : ℝ) : ℂ)

theorem stripFourierU3_zero (L c lam y z : ℝ) :
    stripFourierU3 L c lam 0 y z = (((2 * c + lam * (L - y)) / (lam * L + 2 * c) : ℝ) : ℂ) := by
  simp [stripFourierU3]

theorem stripFourierU3_of_ne_zero {L c lam α y z : ℝ} (hα : α ≠ 0) :
    stripFourierU3 L c lam α y z =
      Complex.exp (Complex.I * α * z) *
        (((stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
            stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
            stripFourierDenom L c lam α : ℝ) : ℂ) := by
  simp [stripFourierU3, hα]

/-- Fourier transform `ũ₀(α, y; z)` for initial rightward direction `d₀` (`\label{algebrain}`). -/
@[expose] def stripFourierU0 (L c lam α y z : ℝ) : ℂ :=
  (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
    (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z)

theorem stripFourierU0_def (L c lam α y z : ℝ) :
    stripFourierU0 L c lam α y z =
      (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
        (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z) := rfl

/-- Fourier transform `ũ₂(α, y; z)` for initial leftward direction `d₂` (`\label{algebrain}`). -/
@[expose] def stripFourierU2 (L c lam α y z : ℝ) : ℂ :=
  (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
    (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z)

theorem stripFourierU2_def (L c lam α y z : ℝ) :
    stripFourierU2 L c lam α y z =
      (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
        (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z) := rfl

theorem stripFourierU0_zero {lam : ℝ} (hlam : 0 < lam) (L c y z : ℝ) :
    stripFourierU0 L c lam 0 y z = (((c + lam * (L - y)) / (lam * L + 2 * c) : ℝ) : ℂ) := by
  rw [stripFourierU0_def, stripFourierU1_zero, stripFourierU3_zero]
  have hlam' : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  push_cast; simp only [mul_zero, add_zero]
  field_simp [hlam']; ring

theorem stripFourierU2_zero {lam : ℝ} (hlam : 0 < lam) (L c y z : ℝ) :
    stripFourierU2 L c lam 0 y z = (((c + lam * (L - y)) / (lam * L + 2 * c) : ℝ) : ℂ) := by
  rw [stripFourierU2_def, stripFourierU1_zero, stripFourierU3_zero]
  have hlam' : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  push_cast; simp only [mul_zero, sub_zero]
  field_simp [hlam']; ring

/-- Upper boundary condition `ũ₁(α, L; z) = 0` (`\label{stripboundarycon}`) for all `α : ℝ`. -/
@[simp]
theorem stripFourierU1_upper_bc (L c lam α z : ℝ) :
    stripFourierU1 L c lam α L z = 0 := by
  by_cases hα : α = 0
  · subst hα; simp [stripFourierU1_zero]
  · simp [stripFourierU1_of_ne_zero hα]

/-- Lower boundary condition `ũ₃(α, 0; z) = exp(i α z)` (`\label{stripboundarycon}`) for all
`α : ℝ`. -/
theorem stripFourierU3_lower_bc {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α z : ℝ) :
    stripFourierU3 L c lam α 0 z = Complex.exp (Complex.I * α * z) := by
  by_cases hα : α = 0
  · subst hα
    have hden : lam * L + 2 * c ≠ 0 := by positivity
    rw [stripFourierU3_zero, sub_zero, show (2 * c + lam * L) / (lam * L + 2 * c) = 1 by
      field_simp [hden]; ring]
    simp
  · have hD : stripFourierDenom L c lam α ≠ 0 := (stripFourierDenom_pos hL hc hlam hα).ne'
    rw [stripFourierU3_of_ne_zero hα, sub_zero, ← stripFourierDenom_def, div_self hD,
      Complex.ofReal_one, mul_one]

/-- First-equation algebraic Fourier relation (`\label{algebrain}`, L482):
`-i α ũ₀ = -(λ / (2c)) (ũ₁ + ũ₃ - 2 ũ₀)`. -/
theorem stripFourierU0_fourier_pde {c lam : ℝ} (hc : c ≠ 0) (hlam : 0 < lam) (L α y z : ℝ) :
    -Complex.I * α * stripFourierU0 L c lam α y z =
      -((lam / (2 * c) : ℝ) : ℂ) *
        (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z -
          2 * stripFourierU0 L c lam α y z) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  set d : ℂ := (lam : ℂ) + Complex.I * c * α
  have hd : d ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp [d] at hre; linarith
  have hscalar : -Complex.I * α * ((lam : ℂ) / (2 * d)) =
      -((lam / (2 * c) : ℝ) : ℂ) * (1 - 2 * ((lam : ℂ) / (2 * d))) := by
    push_cast; field_simp [hc', hd]; dsimp only [d]; ring
  set S : ℂ := stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z
  dsimp only [stripFourierU0]
  change -Complex.I * (α : ℂ) * ((lam : ℂ) / (2 * d) * S) =
    -((lam / (2 * c) : ℝ) : ℂ) * (S - 2 * ((lam : ℂ) / (2 * d) * S))
  rw [← mul_assoc, hscalar]; ring

/-- Third-equation algebraic Fourier relation (`\label{algebrain}`, L483):
`-i α ũ₂ = (λ / (2c)) (ũ₁ + ũ₃ - 2 ũ₂)`. -/
theorem stripFourierU2_fourier_pde {c lam : ℝ} (hc : c ≠ 0) (hlam : 0 < lam) (L α y z : ℝ) :
    -Complex.I * α * stripFourierU2 L c lam α y z =
      ((lam / (2 * c) : ℝ) : ℂ) *
        (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z -
          2 * stripFourierU2 L c lam α y z) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  set d : ℂ := (lam : ℂ) - Complex.I * c * α
  have hd : d ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp [d] at hre; linarith
  have hscalar : -Complex.I * α * ((lam : ℂ) / (2 * d)) =
      ((lam / (2 * c) : ℝ) : ℂ) * (1 - 2 * ((lam : ℂ) / (2 * d))) := by
    push_cast; field_simp [hc', hd]; dsimp only [d]; ring
  set S : ℂ := stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z
  dsimp only [stripFourierU2]
  change -Complex.I * (α : ℂ) * ((lam : ℂ) / (2 * d) * S) =
    ((lam / (2 * c) : ℝ) : ℂ) * (S - 2 * ((lam : ℂ) / (2 * d) * S))
  rw [← mul_assoc, hscalar]; ring

/-- Algebraic sum `ũ₀ + ũ₂ = (λ² / (λ² + c² α²)) (ũ₁ + ũ₃)` (`\label{algebrain}`). -/
theorem stripFourierU0_add_stripFourierU2 {c lam α : ℝ} (hlam : 0 < lam) (L y z : ℝ) :
    stripFourierU0 L c lam α y z + stripFourierU2 L c lam α y z =
      ((lam ^ 2 / (lam ^ 2 + c ^ 2 * α ^ 2) : ℝ) : ℂ) *
        (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z) := by
  have h1 : ((lam : ℂ) + Complex.I * c * α) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have h2 : ((lam : ℂ) - Complex.I * c * α) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hsum : (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) +
      (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) =
      ((lam ^ 2 / (lam ^ 2 + c ^ 2 * α ^ 2) : ℝ) : ℂ) := by
    have hden : ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : lam ^ 2 + c ^ 2 * α ^ 2 ≠ 0)
    push_cast; field_simp [h1, h2, hden]
    linear_combination 2 * (lam : ℂ) ^ 2 * (c : ℂ) ^ 2 * (α : ℂ) ^ 2 * Complex.I_sq
  dsimp only [stripFourierU0, stripFourierU2]; rw [← add_mul, hsum]

private lemma stripFourier_params_neg (L c lam α : ℝ) :
    stripFourierFreq c lam (-α) = stripFourierFreq c lam α ∧
      stripFourierRate c lam (-α) = stripFourierRate c lam α ∧
      stripFourierCoeffPlus c lam (-α) = stripFourierCoeffPlus c lam α ∧
      stripFourierCoeffMinus c lam (-α) = stripFourierCoeffMinus c lam α ∧
      stripFourierDenom L c lam (-α) = stripFourierDenom L c lam α := by
  have hκ : stripFourierFreq c lam (-α) = stripFourierFreq c lam α := by
    simp [stripFourierFreq]
  have hθ : stripFourierRate c lam (-α) = stripFourierRate c lam α := by
    simp [stripFourierRate, hκ, abs_neg]
  have hAP : stripFourierCoeffPlus c lam (-α) = stripFourierCoeffPlus c lam α := by
    simp [stripFourierCoeffPlus, hκ, abs_neg]
  have hAM : stripFourierCoeffMinus c lam (-α) = stripFourierCoeffMinus c lam α := by
    simp [stripFourierCoeffMinus, hκ, abs_neg]
  have hD : stripFourierDenom L c lam (-α) = stripFourierDenom L c lam α := by
    simp [stripFourierDenom, hθ, hAP, hAM]
  exact ⟨hκ, hθ, hAP, hAM, hD⟩

theorem stripFourierU1_neg (L c lam α y z : ℝ) :
    stripFourierU1 L c lam (-α) y z = star (stripFourierU1 L c lam α y z) := by
  by_cases hα : α = 0
  · subst hα; simp [stripFourierU1_zero]
  · obtain ⟨_, hθ, _, _, hD⟩ := stripFourier_params_neg L c lam α
    rw [stripFourierU1_of_ne_zero (neg_ne_zero.mpr hα), stripFourierU1_of_ne_zero hα,
      star_mul, Complex.star_def, Complex.conj_ofReal, hθ, hD, ← Complex.exp_conj, mul_comm]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring

theorem stripFourierU3_neg (L c lam α y z : ℝ) :
    stripFourierU3 L c lam (-α) y z = star (stripFourierU3 L c lam α y z) := by
  by_cases hα : α = 0
  · subst hα; simp [stripFourierU3_zero]
  · obtain ⟨_, hθ, hAP, hAM, hD⟩ := stripFourier_params_neg L c lam α
    rw [stripFourierU3_of_ne_zero (neg_ne_zero.mpr hα), stripFourierU3_of_ne_zero hα,
      star_mul, Complex.star_def, Complex.conj_ofReal, hθ, hAP, hAM, hD, ← Complex.exp_conj,
      mul_comm]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring

theorem stripFourierU0_neg (L c lam α y z : ℝ) :
    stripFourierU0 L c lam (-α) y z = star (stripFourierU0 L c lam α y z) := by
  rw [stripFourierU0_def, stripFourierU0_def, star_mul, mul_comm _ (star _), star_div₀, star_add,
    ← stripFourierU1_neg, ← stripFourierU3_neg]
  congr 1
  simp only [Complex.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_ofNat,
    Complex.conj_I, Complex.ofReal_neg]
  ring_nf

theorem stripFourierU2_neg (L c lam α y z : ℝ) :
    stripFourierU2 L c lam (-α) y z = star (stripFourierU2 L c lam α y z) := by
  rw [stripFourierU2_def, stripFourierU2_def, star_mul, mul_comm _ (star _), star_div₀, star_add,
    ← stripFourierU1_neg, ← stripFourierU3_neg]
  congr 1
  simp only [Complex.star_def, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_ofNat,
    Complex.conj_I, Complex.ofReal_neg]
  ring_nf

/-- First equation of the reduced second-order Fourier ODE system (`\label{bivFouriersys2}`) for
`ũ₁(α, y; z)` (`Theorem 5`, `\label{tildeuthm}`), valid for all `α : ℝ`. -/
theorem hasDerivAt_stripFourierU1 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α z y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ stripFourierU1 L c lam α y' z)
      (((lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) *
          stripFourierU1 L c lam α y z -
        ((lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
          stripFourierU3 L c lam α y z) y := by
  by_cases hα : α = 0
  · subst hα
    simp_rw [stripFourierU1_zero, stripFourierU3_zero]
    have hden : lam * L + 2 * c ≠ 0 := by positivity
    have hd : HasDerivAt (fun y' : ℝ ↦ (lam * (L - y') / (lam * L + 2 * c) : ℝ))
        (-(lam / (lam * L + 2 * c))) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ lam * (L - t)) (-lam) y := by
        simpa using ((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul lam
      convert hlin.div_const (lam * L + 2 * c) using 1; ring
    have hrhs :
        (((lam ^ 3 + 2 * lam * c ^ 2 * (0 : ℝ) ^ 2) /
            (2 * c * (lam ^ 2 + c ^ 2 * (0 : ℝ) ^ 2)) : ℝ) : ℂ) *
            ((lam * (L - y) / (lam * L + 2 * c) : ℝ) : ℂ) -
          ((lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * (0 : ℝ) ^ 2)) : ℝ) : ℂ) *
            (((2 * c + lam * (L - y)) / (lam * L + 2 * c) : ℝ) : ℂ) =
          ((-(lam / (lam * L + 2 * c)) : ℝ) : ℂ) := by
      push_cast
      have hlam' : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hden' : (lam : ℂ) * L + 2 * c ≠ 0 := by exact_mod_cast hden
      field_simp [hlam', hc', hden']; ring
    rw [hrhs]; exact hd.ofReal_comp
  let θ := stripFourierRate c lam α
  let κ := stripFourierFreq c lam α
  let D := stripFourierDenom L c lam α
  have hD : D ≠ 0 := (stripFourierDenom_pos hL hc hlam hα).ne'
  have hκ_pos : 0 < κ := stripFourierFreq_pos c α hlam
  have hκ_sq : κ ^ 2 = lam ^ 2 + α ^ 2 * c ^ 2 := stripFourierFreq_sq
  have hden_ne : 2 * c * (lam ^ 2 + c ^ 2 * α ^ 2) ≠ 0 := by positivity
  have harg : HasDerivAt (fun y' : ℝ ↦ θ * (L - y')) (-θ) y := by
    simpa using ((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul θ
  have hreal : HasDerivAt (fun y' : ℝ ↦ 2 * lam ^ 2 * Real.sinh (θ * (L - y')) / D)
      (-(2 * lam ^ 2 * θ * Real.cosh (θ * (L - y))) / D) y := by
    convert ((harg.sinh.const_mul (2 * lam ^ 2)).div_const D) using 1; ring
  have hpoly : -(2 * lam ^ 2 * θ * Real.cosh (θ * (L - y))) / D =
      (lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) *
          (2 * lam ^ 2 * Real.sinh (θ * (L - y)) / D) -
        lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) *
          ((stripFourierCoeffPlus c lam α * Real.exp (θ * (L - y)) -
            stripFourierCoeffMinus c lam α * Real.exp (-θ * (L - y))) / D) := by
    rw [Real.cosh_eq, Real.sinh_eq, show -(θ * (L - y)) = -θ * (L - y) by ring]
    set E₁ := Real.exp (θ * (L - y))
    set E₂ := Real.exp (-θ * (L - y))
    have h1 : κ * θ = |α| * lam := mul_div_cancel₀ _ hκ_pos.ne'
    have h2 : stripFourierCoeffPlus c lam α = lam ^ 2 + 2 * c ^ 2 * α ^ 2 + 2 * κ * |α| * c := by
      dsimp only [stripFourierCoeffPlus]; linear_combination hκ_sq + c ^ 2 * sq_abs α
    have h3 : stripFourierCoeffMinus c lam α = lam ^ 2 + 2 * c ^ 2 * α ^ 2 - 2 * κ * |α| * c := by
      dsimp only [stripFourierCoeffMinus]; linear_combination hκ_sq + c ^ 2 * sq_abs α
    have h4 : θ * (lam ^ 2 + c ^ 2 * α ^ 2) = κ * |α| * lam := by
      linear_combination -θ * hκ_sq + κ * h1
    rw [h2, h3]; field_simp [hD, hden_ne]; linear_combination -2 * c * (E₁ + E₂) * h4
  have hrhs :
      (((lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
        stripFourierU1 L c lam α y z -
      ((lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
        stripFourierU3 L c lam α y z =
      ((-(2 * lam ^ 2 * θ * Real.cosh (θ * (L - y))) / D : ℝ) : ℂ) *
        Complex.exp (Complex.I * α * z) := by
    rw [hpoly, stripFourierU1_of_ne_zero hα, stripFourierU3_of_ne_zero hα]
    dsimp only [D, θ]; push_cast; ring
  have hfun : (fun y' : ℝ ↦ stripFourierU1 L c lam α y' z) =
      fun y' : ℝ ↦ ((2 * lam ^ 2 * Real.sinh (θ * (L - y')) / D : ℝ) : ℂ) *
        Complex.exp (Complex.I * α * z) :=
    funext fun y' ↦ stripFourierU1_of_ne_zero hα
  rw [hrhs, hfun]
  exact hreal.ofReal_comp.mul_const (Complex.exp (Complex.I * α * z))

/-- Second equation of the reduced second-order Fourier ODE system (`\label{bivFouriersys2}`) for
`ũ₃(α, y; z)` (`Theorem 5`, `\label{tildeuthm}`), valid for all `α : ℝ`. -/
theorem hasDerivAt_stripFourierU3 {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α z y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ stripFourierU3 L c lam α y' z)
      (((lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
          stripFourierU1 L c lam α y z -
        (((lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
          stripFourierU3 L c lam α y z) y := by
  by_cases hα : α = 0
  · subst hα
    simp_rw [stripFourierU1_zero, stripFourierU3_zero]
    have hden : lam * L + 2 * c ≠ 0 := by positivity
    have hd : HasDerivAt (fun y' : ℝ ↦ ((2 * c + lam * (L - y')) / (lam * L + 2 * c) : ℝ))
        (-(lam / (lam * L + 2 * c))) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * c + lam * (L - t)) (-lam) y :=
        ((hasDerivAt_const y (2 * c)).add
          (((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul lam)).congr_deriv (by ring)
      convert hlin.div_const (lam * L + 2 * c) using 1; ring
    have hrhs :
        ((lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * (0 : ℝ) ^ 2)) : ℝ) : ℂ) *
            ((lam * (L - y) / (lam * L + 2 * c) : ℝ) : ℂ) -
          (((lam ^ 3 + 2 * lam * c ^ 2 * (0 : ℝ) ^ 2) /
              (2 * c * (lam ^ 2 + c ^ 2 * (0 : ℝ) ^ 2)) : ℝ) : ℂ) *
            (((2 * c + lam * (L - y)) / (lam * L + 2 * c) : ℝ) : ℂ) =
          ((-(lam / (lam * L + 2 * c)) : ℝ) : ℂ) := by
      push_cast
      have hlam' : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hden' : (lam : ℂ) * L + 2 * c ≠ 0 := by exact_mod_cast hden
      field_simp [hlam', hc', hden']; ring
    rw [hrhs]; exact hd.ofReal_comp
  let θ := stripFourierRate c lam α
  let κ := stripFourierFreq c lam α
  let APlus := stripFourierCoeffPlus c lam α
  let AMinus := stripFourierCoeffMinus c lam α
  let D := stripFourierDenom L c lam α
  have hD : D ≠ 0 := (stripFourierDenom_pos hL hc hlam hα).ne'
  have hκ_pos : 0 < κ := stripFourierFreq_pos c α hlam
  have hκ_sq : κ ^ 2 = lam ^ 2 + α ^ 2 * c ^ 2 := stripFourierFreq_sq
  have hden_ne : 2 * c * (lam ^ 2 + c ^ 2 * α ^ 2) ≠ 0 := by positivity
  have harg1 : HasDerivAt (fun y' : ℝ ↦ θ * (L - y')) (-θ) y := by
    simpa using ((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul θ
  have harg2 : HasDerivAt (fun y' : ℝ ↦ -θ * (L - y')) θ y := by
    simpa using ((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul (-θ)
  have hreal : HasDerivAt
      (fun y' : ℝ ↦ (APlus * Real.exp (θ * (L - y')) - AMinus * Real.exp (-θ * (L - y'))) / D)
      ((-(θ * APlus * Real.exp (θ * (L - y))) - θ * AMinus * Real.exp (-θ * (L - y))) / D) y := by
    convert (((harg1.exp.const_mul APlus).sub (harg2.exp.const_mul AMinus)).div_const D) using 1
    ring
  have hpoly : (-(θ * APlus * Real.exp (θ * (L - y))) - θ * AMinus * Real.exp (-θ * (L - y))) / D =
      lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) *
          (2 * lam ^ 2 * Real.sinh (θ * (L - y)) / D) -
        (lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) *
          ((APlus * Real.exp (θ * (L - y)) - AMinus * Real.exp (-θ * (L - y))) / D) := by
    rw [Real.sinh_eq, show -(θ * (L - y)) = -θ * (L - y) by ring]
    set E₁ := Real.exp (θ * (L - y))
    set E₂ := Real.exp (-θ * (L - y))
    have h1 : κ * θ = |α| * lam := mul_div_cancel₀ _ hκ_pos.ne'
    have h2 : APlus = lam ^ 2 + 2 * c ^ 2 * α ^ 2 + 2 * κ * |α| * c := by
      dsimp only [APlus, stripFourierCoeffPlus]; linear_combination hκ_sq + c ^ 2 * sq_abs α
    have h3 : AMinus = lam ^ 2 + 2 * c ^ 2 * α ^ 2 - 2 * κ * |α| * c := by
      dsimp only [AMinus, stripFourierCoeffMinus]; linear_combination hκ_sq + c ^ 2 * sq_abs α
    have h4 : θ * (lam ^ 2 + c ^ 2 * α ^ 2) = κ * |α| * lam := by
      linear_combination -θ * hκ_sq + κ * h1
    have h5 : θ * κ * |α| = α ^ 2 * lam := by linear_combination |α| * h1 + lam * sq_abs α
    rw [h2, h3]; field_simp [hD, hden_ne]
    linear_combination -2 * c * (lam ^ 2 + 2 * c ^ 2 * α ^ 2) * (E₁ + E₂) * h4 -
      4 * c ^ 2 * (lam ^ 2 + c ^ 2 * α ^ 2) * (E₁ - E₂) * h5
  have hrhs : (((lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
        stripFourierU1 L c lam α y z -
      (((lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
        stripFourierU3 L c lam α y z) =
      Complex.exp (Complex.I * α * z) *
        (((-(θ * APlus * Real.exp (θ * (L - y))) -
            θ * AMinus * Real.exp (-θ * (L - y))) / D : ℝ) : ℂ) := by
    rw [hpoly, stripFourierU1_of_ne_zero hα, stripFourierU3_of_ne_zero hα]
    dsimp only [D, APlus, AMinus]; push_cast; ring
  have hfun : (fun y' : ℝ ↦ stripFourierU3 L c lam α y' z) =
      fun y' : ℝ ↦ Complex.exp (Complex.I * α * z) *
        (((APlus * Real.exp (θ * (L - y')) - AMinus * Real.exp (-θ * (L - y'))) / D : ℝ) : ℂ) :=
    funext fun y' ↦ stripFourierU3_of_ne_zero hα
  rw [hrhs, hfun]
  exact hreal.ofReal_comp.const_mul (Complex.exp (Complex.I * α * z))

/-- First equation of the unreduced Fourier ODE system (`\label{bivFouriersys}`, L503) for all
`α : ℝ`: `∂_y ũ₁ = -(λ / (2 c)) * (ũ₀ + ũ₂ - 2 ũ₁)`. -/
theorem hasDerivAt_stripFourierU1_unreduced {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α z y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ stripFourierU1 L c lam α y' z)
      (-((lam / (2 * c) : ℝ) : ℂ) *
        (stripFourierU0 L c lam α y z + stripFourierU2 L c lam α y z -
          2 * stripFourierU1 L c lam α y z)) y := by
  have hd := hasDerivAt_stripFourierU1 hL hc hlam α z y
  have hsum := stripFourierU0_add_stripFourierU2 (c := c) (α := α) hlam L y z
  have hden : ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : lam ^ 2 + c ^ 2 * α ^ 2 ≠ 0)
  have hden2 : (2 : ℂ) * (c : ℂ) * ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 2 * c * (lam ^ 2 + c ^ 2 * α ^ 2) ≠ 0)
  refine hd.congr_deriv ?_
  rw [hsum]; push_cast; field_simp [hden, hden2]; ring

/-- Second equation of the unreduced Fourier ODE system (`\label{bivFouriersys}`, L504) for all
`α : ℝ`: `∂_y ũ₃ = (λ / (2 c)) * (ũ₀ + ũ₂ - 2 ũ₃)`. -/
theorem hasDerivAt_stripFourierU3_unreduced {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α z y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ stripFourierU3 L c lam α y' z)
      (((lam / (2 * c) : ℝ) : ℂ) *
        (stripFourierU0 L c lam α y z + stripFourierU2 L c lam α y z -
          2 * stripFourierU3 L c lam α y z)) y := by
  have hd := hasDerivAt_stripFourierU3 hL hc hlam α z y
  have hsum := stripFourierU0_add_stripFourierU2 (c := c) (α := α) hlam L y z
  have hden : ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : lam ^ 2 + c ^ 2 * α ^ 2 ≠ 0)
  have hden2 : (2 : ℂ) * (c : ℂ) * ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 2 * c * (lam ^ 2 + c ^ 2 * α ^ 2) ≠ 0)
  refine hd.congr_deriv ?_
  rw [hsum]; push_cast; field_simp [hden, hden2]; ring

/-- Coefficient matrix `A` of the reduced Fourier ODE system (`\label{smallvi}`, L531). -/
@[expose] def stripFourierMat (c lam α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)),
      -(lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)));
     lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)),
      -((lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)))]

/-- First eigenvalue `θ₀ = |α| λ / √(λ² + α² c²)` of `stripFourierMat` (`L539`). -/
@[expose] def stripFourierEigval₀ (c lam α : ℝ) : ℝ := stripFourierRate c lam α

/-- Second eigenvalue `θ₁ = -|α| λ / √(λ² + α² c²)` of `stripFourierMat` (`L539`). -/
@[expose] def stripFourierEigval₁ (c lam α : ℝ) : ℝ := -stripFourierRate c lam α

/-- First eigenvector `v₀ = (|α| c + κ, -|α| c + κ)` of `stripFourierMat` (`L540`). -/
@[expose] def stripFourierEigvec₀ (c lam α : ℝ) : Fin 2 → ℝ :=
  ![|α| * c + stripFourierFreq c lam α, -(|α| * c) + stripFourierFreq c lam α]

/-- Second eigenvector `v₁ = (|α| c - κ, -|α| c - κ)` of `stripFourierMat` (`L540`). -/
@[expose] def stripFourierEigvec₁ (c lam α : ℝ) : Fin 2 → ℝ :=
  ![|α| * c - stripFourierFreq c lam α, -(|α| * c) - stripFourierFreq c lam α]

theorem stripFourierMat_mulVec_eigvec₀ {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (α : ℝ) :
    (stripFourierMat c lam α).mulVec (stripFourierEigvec₀ c lam α) =
      stripFourierEigval₀ c lam α • stripFourierEigvec₀ c lam α := by
  have hκ_pos : 0 < stripFourierFreq c lam α := stripFourierFreq_pos c α hlam
  have hκ_sq : stripFourierFreq c lam α ^ 2 = lam ^ 2 + α ^ 2 * c ^ 2 := stripFourierFreq_sq
  have hden : 2 * c * (lam ^ 2 + c ^ 2 * α ^ 2) ≠ 0 := by positivity
  have hlam2 : lam ^ 2 = stripFourierFreq c lam α ^ 2 - c ^ 2 * |α| ^ 2 := by
    linear_combination -hκ_sq + c ^ 2 * sq_abs α
  have hα2 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, stripFourierMat, Fin.zero_eta, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      stripFourierEigvec₀, Fin.sum_univ_two, Matrix.cons_val_one, stripFourierEigval₀,
      stripFourierRate, Pi.smul_apply, smul_eq_mul]
    field_simp [hden, hκ_pos.ne', hlam.ne']
    rw [hlam2, hα2]; ring
  · simp only [Matrix.mulVec, dotProduct, stripFourierMat, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      stripFourierEigvec₀, Fin.sum_univ_two, Matrix.cons_val_one, stripFourierEigval₀,
      stripFourierRate, Pi.smul_apply, smul_eq_mul]
    field_simp [hden, hκ_pos.ne', hlam.ne']
    rw [hlam2, hα2]; ring

theorem stripFourierMat_mulVec_eigvec₁ {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (α : ℝ) :
    (stripFourierMat c lam α).mulVec (stripFourierEigvec₁ c lam α) =
      stripFourierEigval₁ c lam α • stripFourierEigvec₁ c lam α := by
  have hκ_pos : 0 < stripFourierFreq c lam α := stripFourierFreq_pos c α hlam
  have hκ_sq : stripFourierFreq c lam α ^ 2 = lam ^ 2 + α ^ 2 * c ^ 2 := stripFourierFreq_sq
  have hden : 2 * c * (lam ^ 2 + c ^ 2 * α ^ 2) ≠ 0 := by positivity
  have hlam2 : lam ^ 2 = stripFourierFreq c lam α ^ 2 - c ^ 2 * |α| ^ 2 := by
    linear_combination -hκ_sq + c ^ 2 * sq_abs α
  have hα2 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, stripFourierMat, Fin.zero_eta, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      stripFourierEigvec₁, Fin.sum_univ_two, Matrix.cons_val_one, stripFourierEigval₁,
      stripFourierRate, Pi.smul_apply, smul_eq_mul]
    field_simp [hden, hκ_pos.ne', hlam.ne']
    rw [hlam2, hα2]; ring
  · simp only [Matrix.mulVec, dotProduct, stripFourierMat, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      stripFourierEigvec₁, Fin.sum_univ_two, Matrix.cons_val_one, stripFourierEigval₁,
      stripFourierRate, Pi.smul_apply, smul_eq_mul]
    field_simp [hden, hκ_pos.ne', hlam.ne']
    rw [hlam2, hα2]; ring

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {E E' : ℝ → ℝ}
    (hEc : ContinuousOn E (Set.Icc a b))
    (hEd : ∀ u ∈ Set.Ioo a b, HasDerivAt E (E' u) u)
    (hEnn : ∀ u ∈ Set.Ioo a b, 0 ≤ E' u)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    E x ≤ E y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E E' hlt
      (hEc.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (fun u hu ↦ hEd u ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩)
    have hEc_nn := hEnn c ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩
    have hdiv : 0 ≤ (E y - E x) / (y - x) := hslope ▸ hEc_nn
    have hsub := (div_nonneg_iff.mp hdiv).resolve_right
      (fun h ↦ (sub_pos.mpr hlt).not_ge h.2)
    linarith [hsub.1]

private lemma eq_zero_of_real_symm_coupled_bvp {L A B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (hAB : B ≤ A) {u₁ u₃ : ℝ → ℝ}
    (hu₁c : ContinuousOn u₁ (Set.Icc 0 L)) (hu₃c : ContinuousOn u₃ (Set.Icc 0 L))
    (hbc₁ : u₁ L = 0) (hbc₃ : u₃ 0 = 0)
    (hdu₁ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt u₁ (A * u₁ y - B * u₃ y) y)
    (hdu₃ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt u₃ (B * u₁ y - A * u₃ y) y) :
    ∀ y ∈ Set.Icc 0 L, u₁ y = 0 ∧ u₃ y = 0 := by
  let E : ℝ → ℝ := fun y ↦ u₁ y ^ 2 - u₃ y ^ 2
  let E' : ℝ → ℝ := fun y ↦ 2 * B * (u₁ y - u₃ y) ^ 2 + 2 * (A - B) * (u₁ y ^ 2 + u₃ y ^ 2)
  have hEc : ContinuousOn E (Set.Icc 0 L) := (hu₁c.pow 2).sub (hu₃c.pow 2)
  have hEd (y : ℝ) (hy : y ∈ Set.Ioo 0 L) : HasDerivAt E (E' y) y := by
    convert ((hdu₁ y hy).pow 2).sub ((hdu₃ y hy).pow 2) using 1
    dsimp only [E']; ring
  have hEnn (y : ℝ) (_ : y ∈ Set.Ioo 0 L) : 0 ≤ E' y := by
    dsimp only [E']
    have hsub : 0 ≤ A - B := sub_nonneg.mpr hAB
    positivity
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have hL_mem : L ∈ Set.Icc 0 L := ⟨hL.le, le_rfl⟩
  have hE0_nn : 0 ≤ E 0 := by
    dsimp only [E]; rw [hbc₃, zero_pow two_ne_zero, sub_zero]; exact sq_nonneg _
  have hEL_np : E L ≤ 0 := by
    dsimp only [E]; rw [hbc₁, zero_pow two_ne_zero, zero_sub, neg_nonpos]; exact sq_nonneg _
  have hE_eq_zero (y : ℝ) (hy : y ∈ Set.Icc 0 L) : E y = 0 := by
    have h1 := monotoneOn_Icc_of_hasDerivAt_nonneg hEc hEd hEnn h0_mem hy hy.1
    have h2 := monotoneOn_Icc_of_hasDerivAt_nonneg hEc hEd hEnn hy hL_mem hy.2
    linarith
  have hu₁_0 : u₁ 0 = 0 := by
    have h := hE_eq_zero 0 h0_mem
    dsimp only [E] at h; rw [hbc₃, zero_pow two_ne_zero, sub_zero, sq_eq_zero_iff] at h
    exact h
  have hu_eq (y : ℝ) (hy : y ∈ Set.Ioo 0 L) : u₁ y = u₃ y := by
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 y] E := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      exact (hE_eq_zero t (Set.Ioo_subset_Icc_self ht)).symm
    have hd0 : HasDerivAt E 0 y := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev.symm
    have hzero : E' y = 0 := (hEd y hy).unique hd0
    have h1 : 0 ≤ 2 * (A - B) * (u₁ y ^ 2 + u₃ y ^ 2) := by
      have hsub : 0 ≤ A - B := sub_nonneg.mpr hAB
      positivity
    have h2 : 2 * B * (u₁ y - u₃ y) ^ 2 ≤ 0 := by linarith [hzero]
    have hsq : (u₁ y - u₃ y) ^ 2 ≤ 0 := by nlinarith [h2, hB]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hF_deriv (y : ℝ) (hy : y ∈ Set.Ioo 0 L) :
      HasDerivAt (fun t ↦ Real.exp (-(A - B) * t) * u₁ t) 0 y := by
    have hexp : HasDerivAt (fun t ↦ Real.exp (-(A - B) * t))
        (-(A - B) * Real.exp (-(A - B) * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-(A - B))).exp
    convert hexp.mul (hdu₁ y hy) using 1
    rw [hu_eq y hy]; ring
  have hF_const : ∀ y ∈ Set.Icc 0 L, Real.exp (-(A - B) * y) * u₁ y = 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | h0y
    · simp [hu₁_0]
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ Real.exp (-(A - B) * t) * u₁ t) (fun _ ↦ (0 : ℝ)) h0y
        ((by fun_prop : ContinuousOn (fun t ↦ Real.exp (-(A - B) * t)) (Set.Icc 0 L)).mul
          hu₁c |>.mono (Set.Icc_subset_Icc_right hy.2))
        (fun u hu ↦ hF_deriv u ⟨hu.1, hu.2.trans_le hy.2⟩)
      simp only [mul_zero, Real.exp_zero, hu₁_0, sub_zero] at hslope
      exact (div_eq_zero_iff.mp hslope.symm).resolve_right h0y.ne'
  intro y hy
  have hu₁_y : u₁ y = 0 :=
    (mul_eq_zero.mp (hF_const y hy)).resolve_left (Real.exp_pos _).ne'
  have hu₃_y : u₃ y = 0 := by
    have hE := hE_eq_zero y hy
    simp only [E, hu₁_y, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      neg_eq_zero, sq_eq_zero_iff] at hE
    exact hE
  exact ⟨hu₁_y, hu₃_y⟩

/-- Uniqueness on `[0, L]` for the coupled complex linear boundary-value ODE system
`f₁' = A f₁ - B f₃`, `f₃' = B f₁ - A f₃` with `L > 0`, `0 < B ≤ A`, `f₁(L) = g₁(L)`, and
`f₃(0) = g₃(0)`. -/
theorem eqOn_Icc_of_complex_symm_coupled_bvp {L A B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (hAB : B ≤ A) {f₁ f₃ g₁ g₃ : ℝ → ℂ}
    (hf₁c : ContinuousOn f₁ (Set.Icc 0 L)) (hf₃c : ContinuousOn f₃ (Set.Icc 0 L))
    (hg₁c : ContinuousOn g₁ (Set.Icc 0 L)) (hg₃c : ContinuousOn g₃ (Set.Icc 0 L))
    (hbc₁ : f₁ L = g₁ L) (hbc₃ : f₃ 0 = g₃ 0)
    (hdf₁ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt f₁ ((A : ℂ) * f₁ y - (B : ℂ) * f₃ y) y)
    (hdg₁ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt g₁ ((A : ℂ) * g₁ y - (B : ℂ) * g₃ y) y)
    (hdf₃ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt f₃ ((B : ℂ) * f₁ y - (A : ℂ) * f₃ y) y)
    (hdg₃ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt g₃ ((B : ℂ) * g₁ y - (A : ℂ) * g₃ y) y) :
    ∀ y ∈ Set.Icc 0 L, f₁ y = g₁ y ∧ f₃ y = g₃ y := by
  let d₁ : ℝ → ℂ := fun y ↦ f₁ y - g₁ y
  let d₃ : ℝ → ℂ := fun y ↦ f₃ y - g₃ y
  have hd₁c : ContinuousOn d₁ (Set.Icc 0 L) := hf₁c.sub hg₁c
  have hd₃c : ContinuousOn d₃ (Set.Icc 0 L) := hf₃c.sub hg₃c
  have hdd₁ (y : ℝ) (hy : y ∈ Set.Ioo 0 L) :
      HasDerivAt d₁ ((A : ℂ) * d₁ y - (B : ℂ) * d₃ y) y := by
    convert (hdf₁ y hy).sub (hdg₁ y hy) using 1; dsimp only [d₁, d₃]; ring
  have hdd₃ (y : ℝ) (hy : y ∈ Set.Ioo 0 L) :
      HasDerivAt d₃ ((B : ℂ) * d₁ y - (A : ℂ) * d₃ y) y := by
    convert (hdf₃ y hy).sub (hdg₃ y hy) using 1; dsimp only [d₁, d₃]; ring
  have hre := eq_zero_of_real_symm_coupled_bvp hL hB hAB
    (Complex.continuous_re.comp_continuousOn hd₁c)
    (Complex.continuous_re.comp_continuousOn hd₃c)
    (by simp [d₁, hbc₁]) (by simp [d₃, hbc₃])
    (fun y hy ↦ by
      have hdr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hdd₁ y hy)
      refine hdr.congr_deriv ?_
      change Complex.reCLM ((A : ℂ) * d₁ y - (B : ℂ) * d₃ y) = A * (d₁ y).re - B * (d₃ y).re
      simp only [Complex.reCLM_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero])
    (fun y hy ↦ by
      have hdr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hdd₃ y hy)
      refine hdr.congr_deriv ?_
      change Complex.reCLM ((B : ℂ) * d₁ y - (A : ℂ) * d₃ y) = B * (d₁ y).re - A * (d₃ y).re
      simp only [Complex.reCLM_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero])
  have him := eq_zero_of_real_symm_coupled_bvp hL hB hAB
    (Complex.continuous_im.comp_continuousOn hd₁c)
    (Complex.continuous_im.comp_continuousOn hd₃c)
    (by simp [d₁, hbc₁]) (by simp [d₃, hbc₃])
    (fun y hy ↦ by
      have hdi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hdd₁ y hy)
      refine hdi.congr_deriv ?_
      change Complex.imCLM ((A : ℂ) * d₁ y - (B : ℂ) * d₃ y) = A * (d₁ y).im - B * (d₃ y).im
      simp only [Complex.imCLM_apply, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero])
    (fun y hy ↦ by
      have hdi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hdd₃ y hy)
      refine hdi.congr_deriv ?_
      change Complex.imCLM ((B : ℂ) * d₁ y - (A : ℂ) * d₃ y) = B * (d₁ y).im - A * (d₃ y).im
      simp only [Complex.imCLM_apply, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero])
  intro y hy
  refine ⟨sub_eq_zero.mp (Complex.ext (hre y hy).1 (him y hy).1),
    sub_eq_zero.mp (Complex.ext (hre y hy).2 (him y hy).2)⟩

end StripFourierTransform

end Papers.arxiv_2605_05430

end
