module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasanta Chatterjee, Nanda Kanan Pal, Dipan
   Saha, Santanu Raut, "Exact solution of the (2+1)-dimensional damping forcing coupled Burgers
   equation by using Darboux transformation", arXiv:2601.13634 (v1),
   https://arxiv.org/abs/2601.13634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2601_13634.Darboux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seed Lax Eigenfunctions and Closed-Form One-Fold Wave Solutions of the DFCB System

This module formalizes the three-wave exponential-trigonometric seed eigenfunction of the scalar
Lax pair over the spatially homogeneous background `u = v = H(t)`, its envelope factors and
logarithmic derivatives, and the resulting closed-form one-fold Darboux wave solution of the
`(2+1)`-dimensional damping forcing coupled Burgers (DFCB) system in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2601_13634.phaseXi1`, `Papers.arxiv_2601_13634.phaseXi2`,
  `Papers.arxiv_2601_13634.phaseXi3`, `Papers.arxiv_2601_13634.auxD1`,
  `Papers.arxiv_2601_13634.auxD2`, `Papers.arxiv_2601_13634.seedWaveEigen`: phase arguments,
  auxiliary `(y, t)`-exponents, and three-parameter seed Lax eigenfunction `ψ₁`.
- `Papers.arxiv_2601_13634.waveTheta`, `Papers.arxiv_2601_13634.waveTheta7`,
  `Papers.arxiv_2601_13634.waveAux2`, `Papers.arxiv_2601_13634.waveAux3`,
  `Papers.arxiv_2601_13634.partialX_seedWaveEigen`,
  `Papers.arxiv_2601_13634.partialX_two_seedWaveEigen`,
  `Papers.arxiv_2601_13634.partialX_three_seedWaveEigen`,
  `Papers.arxiv_2601_13634.isLaxPairSolutionAt_seedWaveEigen`,
  `Papers.arxiv_2601_13634.isLaxPairSolution_seedWaveEigen`: envelope factors for `ψ₁` and its
  first three `x`-derivatives, smoothness, and verification of the linear Lax pair equations over
  `u = v = H(t)`.
- `Papers.arxiv_2601_13634.waveTheta1`, `Papers.arxiv_2601_13634.waveTheta1Printed`,
  `Papers.arxiv_2601_13634.waveTheta2`, `Papers.arxiv_2601_13634.oneFoldWaveU`,
  `Papers.arxiv_2601_13634.oneFoldWaveUPrinted`, `Papers.arxiv_2601_13634.oneFoldWaveV`:
  numerator envelopes and closed-form one-fold wave fields `(u[1], v[1])`.
- `Papers.arxiv_2601_13634.partialX_logField_seedWaveEigen`,
  `Papers.arxiv_2601_13634.partialX_two_logField_seedWaveEigen`,
  `Papers.arxiv_2601_13634.logField_seedWaveEigen_cubic_combo`,
  `Papers.arxiv_2601_13634.oneFoldWaveU_eq_oneFoldDarbouxU`,
  `Papers.arxiv_2601_13634.oneFoldWaveV_eq_oneFoldDarbouxV`,
  `Papers.arxiv_2601_13634.isDfcbSolutionAt_oneFoldWave`,
  `Papers.arxiv_2601_13634.isDfcbSolution_oneFoldWave`,
  `Papers.arxiv_2601_13634.oneFoldWave_periodic_witness`: logarithmic-derivative identities,
  exact equivalence with the one-fold Darboux transformation, classical DFCB solution theorems,
  and a non-degenerate hybrid periodic-exponential witness.
- `Papers.arxiv_2601_13634.oneFoldWaveUPrinted_counterexample`: concrete disproof witness showing
  that the verbatim printed `Θ₁` expression differs from `oneFoldDarbouxU` and yields nonzero first
  DFCB residual `-9` at `(0, 0, 0)`.

## Source correspondence

- `Damping_FC_Burger..tex`, Section 4.1 (lines 276–298):
  `phaseXi1`, `phaseXi2`, `phaseXi3`, `auxD1`, `auxD2`, `seedWaveEigen`, `waveTheta`,
  `waveTheta1`, `waveTheta1Printed`, `waveTheta2`, `oneFoldWaveU`, `oneFoldWaveUPrinted`,
  `oneFoldWaveV`, `isLaxPairSolution_seedWaveEigen`, `oneFoldWaveU_eq_oneFoldDarbouxU`,
  `oneFoldWaveV_eq_oneFoldDarbouxV`, `isDfcbSolutionAt_oneFoldWave`.
- `Damping_FC_Burger..tex`, Section 4.2 (line 344): `waveTheta7`
  (`Θ₇`) and higher `x`-derivative envelopes `waveAux2`, `waveAux3`.

## Formalization Notes

- In `arXiv:2601.13634v1`, Section 4.1 (unnumbered display at line 294), the printed expression
  `Θ₁ = k₁² e^{d₂} [(c₂² + c₃²) e^{d₂} + c₁ c₃ e^{d₁} cos ξ₃ + c₁ c₂ e^{d₁} cos ξ₃]` repeats
  `cos ξ₃` on the `c₁ c₂ e^{d₁}` term instead of `sin ξ₃`. Computing `∂_x² log ψ₁` gives
  `sin ξ₃` on that term (`waveTheta1`). Both `waveTheta1` / `oneFoldWaveU` and the verbatim
  printed `waveTheta1Printed` / `oneFoldWaveUPrinted` are formalized; the theorem
  `oneFoldWaveUPrinted_counterexample` verifies on `(H, Λ) = (0, 1)` and
  `(c₁, c₂, c₃, k) = (1, 1, 0, 1)` at `(0, 0, 0)` that all standing assumptions hold while
  `oneFoldWaveUPrinted` evaluates to `-6` (versus `-3` for `oneFoldDarbouxU`) and fails the first
  DFCB equation with residual `-9`.
-/

@[expose] public section

namespace Papers.arxiv_2601_13634

open Filter
open scoped ContDiff Topology

/-! ### Phase Arguments, Envelope Factors, and Seed Lax Eigenfunction -/

section SeedEigenfunction

/-- First linear dispersion phase `ξ₁ = k x + k³ y + (2 k³ + (3/2) k²) t`. -/
noncomputable def phaseXi1 (k x y t : ℝ) : ℝ :=
  k * x + k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t

theorem phaseXi1_def (k : ℝ) :
    phaseXi1 k = fun x y t ↦ k * x + k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t := rfl

@[simp, grind =]
theorem phaseXi1_apply (k x y t : ℝ) :
    phaseXi1 k x y t = k * x + k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t := rfl

/-- Second real exponential phase `ξ₂ = k x - 2 k³ y - 4 k³ t`. -/
def phaseXi2 (k x y t : ℝ) : ℝ :=
  k * x - 2 * k ^ 3 * y - 4 * k ^ 3 * t

theorem phaseXi2_def (k : ℝ) :
    phaseXi2 k = fun x y t ↦ k * x - 2 * k ^ 3 * y - 4 * k ^ 3 * t := rfl

@[simp, grind =]
theorem phaseXi2_apply (k x y t : ℝ) :
    phaseXi2 k x y t = k * x - 2 * k ^ 3 * y - 4 * k ^ 3 * t := rfl

/-- Oscillatory trigonometric phase `ξ₃ = k x + 2 k³ y + (4 k³ + 3 k²) t`. -/
def phaseXi3 (k x y t : ℝ) : ℝ :=
  k * x + 2 * k ^ 3 * y + (4 * k ^ 3 + 3 * k ^ 2) * t

theorem phaseXi3_def (k : ℝ) :
    phaseXi3 k = fun x y t ↦ k * x + 2 * k ^ 3 * y + (4 * k ^ 3 + 3 * k ^ 2) * t := rfl

@[simp, grind =]
theorem phaseXi3_apply (k x y t : ℝ) :
    phaseXi3 k x y t = k * x + 2 * k ^ 3 * y + (4 * k ^ 3 + 3 * k ^ 2) * t := rfl

/-- First `x`-independent auxiliary exponent `d₁ = k³ y + (2 k³ + (3/2) k²) t` (`ξ₁ = k x + d₁`). -/
noncomputable def auxD1 (k y t : ℝ) : ℝ :=
  k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t

theorem auxD1_def (k : ℝ) :
    auxD1 k = fun y t ↦ k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t := rfl

@[simp, grind =]
theorem auxD1_apply (k y t : ℝ) :
    auxD1 k y t = k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t := rfl

/-- Second `x`-independent auxiliary exponent `d₂ = -2 k³ y - 4 k³ t` (`ξ₂ = k x + d₂`). -/
def auxD2 (k y t : ℝ) : ℝ :=
  -2 * k ^ 3 * y - 4 * k ^ 3 * t

theorem auxD2_def (k : ℝ) :
    auxD2 k = fun y t ↦ -2 * k ^ 3 * y - 4 * k ^ 3 * t := rfl

@[simp, grind =]
theorem auxD2_apply (k y t : ℝ) :
    auxD2 k y t = -2 * k ^ 3 * y - 4 * k ^ 3 * t := rfl

/-- Three-parameter exponential-trigonometric seed Lax eigenfunction
`ψ₁(x, y, t) = c₁ e^{ξ₁} + c₂ e^{ξ₂} sin ξ₃ + c₃ e^{ξ₂} cos ξ₃` over `u = v = H(t)`. -/
noncomputable def seedWaveEigen (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  c₁ * Real.exp (phaseXi1 k x y t) +
    c₂ * Real.exp (phaseXi2 k x y t) * Real.sin (phaseXi3 k x y t) +
    c₃ * Real.exp (phaseXi2 k x y t) * Real.cos (phaseXi3 k x y t)

theorem seedWaveEigen_def (c₁ c₂ c₃ k : ℝ) :
    seedWaveEigen c₁ c₂ c₃ k = fun x y t ↦
      c₁ * Real.exp (phaseXi1 k x y t) +
        c₂ * Real.exp (phaseXi2 k x y t) * Real.sin (phaseXi3 k x y t) +
        c₃ * Real.exp (phaseXi2 k x y t) * Real.cos (phaseXi3 k x y t) := rfl

@[simp, grind =]
theorem seedWaveEigen_apply (c₁ c₂ c₃ k x y t : ℝ) :
    seedWaveEigen c₁ c₂ c₃ k x y t =
      c₁ * Real.exp (phaseXi1 k x y t) +
        c₂ * Real.exp (phaseXi2 k x y t) * Real.sin (phaseXi3 k x y t) +
        c₃ * Real.exp (phaseXi2 k x y t) * Real.cos (phaseXi3 k x y t) := rfl

/-- Zeroth-order wave envelope `Θ = c₁ e^{d₁} + c₂ e^{d₂} sin ξ₃ + c₃ e^{d₂} cos ξ₃` obtained by
factoring `e^{k x}` out of `seedWaveEigen`. -/
noncomputable def waveTheta (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  c₁ * Real.exp (auxD1 k y t) +
    c₂ * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
    c₃ * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t)

theorem waveTheta_def (c₁ c₂ c₃ k : ℝ) :
    waveTheta c₁ c₂ c₃ k = fun x y t ↦
      c₁ * Real.exp (auxD1 k y t) +
        c₂ * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
        c₃ * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) := rfl

@[simp, grind =]
theorem waveTheta_apply (c₁ c₂ c₃ k x y t : ℝ) :
    waveTheta c₁ c₂ c₃ k x y t =
      c₁ * Real.exp (auxD1 k y t) +
        c₂ * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
        c₃ * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) := rfl

/-- First-derivative wave envelope
`Θ₇ = c₁ e^{d₁} + (c₂ + c₃) e^{d₂} cos ξ₃ + (c₂ - c₃) e^{d₂} sin ξ₃` satisfying
`∂_x ψ₁ = e^{k x} (k Θ₇)`. -/
noncomputable def waveTheta7 (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  c₁ * Real.exp (auxD1 k y t) +
    (c₂ + c₃) * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) +
    (c₂ - c₃) * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t)

theorem waveTheta7_def (c₁ c₂ c₃ k : ℝ) :
    waveTheta7 c₁ c₂ c₃ k = fun x y t ↦
      c₁ * Real.exp (auxD1 k y t) +
        (c₂ + c₃) * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) +
        (c₂ - c₃) * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) := rfl

@[simp, grind =]
theorem waveTheta7_apply (c₁ c₂ c₃ k x y t : ℝ) :
    waveTheta7 c₁ c₂ c₃ k x y t =
      c₁ * Real.exp (auxD1 k y t) +
        (c₂ + c₃) * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) +
        (c₂ - c₃) * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) := rfl

/-- Second-derivative wave envelope `c₁ e^{d₁} + 2 c₂ e^{d₂} cos ξ₃ - 2 c₃ e^{d₂} sin ξ₃`
satisfying `∂_x² ψ₁ = e^{k x} (k² waveAux2)`. -/
noncomputable def waveAux2 (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  c₁ * Real.exp (auxD1 k y t) +
    2 * c₂ * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) -
    2 * c₃ * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t)

theorem waveAux2_def (c₁ c₂ c₃ k : ℝ) :
    waveAux2 c₁ c₂ c₃ k = fun x y t ↦
      c₁ * Real.exp (auxD1 k y t) +
        2 * c₂ * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) -
        2 * c₃ * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) := rfl

@[simp, grind =]
theorem waveAux2_apply (c₁ c₂ c₃ k x y t : ℝ) :
    waveAux2 c₁ c₂ c₃ k x y t =
      c₁ * Real.exp (auxD1 k y t) +
        2 * c₂ * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) -
        2 * c₃ * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) := rfl

/-- Third-derivative wave envelope
`c₁ e^{d₁} + 2 (c₂ - c₃) e^{d₂} cos ξ₃ - 2 (c₂ + c₃) e^{d₂} sin ξ₃` satisfying
`∂_x³ ψ₁ = e^{k x} (k³ waveAux3)`. -/
noncomputable def waveAux3 (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  c₁ * Real.exp (auxD1 k y t) +
    2 * (c₂ - c₃) * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) -
    2 * (c₂ + c₃) * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t)

theorem waveAux3_def (c₁ c₂ c₃ k : ℝ) :
    waveAux3 c₁ c₂ c₃ k = fun x y t ↦
      c₁ * Real.exp (auxD1 k y t) +
        2 * (c₂ - c₃) * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) -
        2 * (c₂ + c₃) * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) := rfl

@[simp, grind =]
theorem waveAux3_apply (c₁ c₂ c₃ k x y t : ℝ) :
    waveAux3 c₁ c₂ c₃ k x y t =
      c₁ * Real.exp (auxD1 k y t) +
        2 * (c₂ - c₃) * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) -
        2 * (c₂ + c₃) * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t) := rfl

private lemma contDiff_phaseXi1 (k : ℝ) : ContDiff ℝ ∞ (uncurry3 (phaseXi1 k)) := by
  have heq : uncurry3 (phaseXi1 k) = fun p ↦
      k * p.1 + k ^ 3 * p.2.1 + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * p.2.2 := rfl
  rw [heq]
  exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd.fst)).add
    (contDiff_const.mul contDiff_snd.snd)

private lemma contDiff_phaseXi2 (k : ℝ) : ContDiff ℝ ∞ (uncurry3 (phaseXi2 k)) := by
  have heq : uncurry3 (phaseXi2 k) = fun p ↦
      k * p.1 - 2 * k ^ 3 * p.2.1 - 4 * k ^ 3 * p.2.2 := rfl
  rw [heq]
  exact ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd.fst)).sub
    (contDiff_const.mul contDiff_snd.snd)

private lemma contDiff_phaseXi3 (k : ℝ) : ContDiff ℝ ∞ (uncurry3 (phaseXi3 k)) := by
  have heq : uncurry3 (phaseXi3 k) = fun p ↦
      k * p.1 + 2 * k ^ 3 * p.2.1 + (4 * k ^ 3 + 3 * k ^ 2) * p.2.2 := rfl
  rw [heq]
  exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd.fst)).add
    (contDiff_const.mul contDiff_snd.snd)

private lemma contDiff_auxD1_uncurry (k : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ auxD1 k p.2.1 p.2.2) :=
  (contDiff_const.mul contDiff_snd.fst).add (contDiff_const.mul contDiff_snd.snd)

private lemma contDiff_auxD2_uncurry (k : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ auxD2 k p.2.1 p.2.2) :=
  (contDiff_const.mul contDiff_snd.fst).sub (contDiff_const.mul contDiff_snd.snd)

/-- Global `C^∞` smoothness of `seedWaveEigen` on `ℝ³`. -/
theorem contDiff_seedWaveEigen (c₁ c₂ c₃ k : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (seedWaveEigen c₁ c₂ c₃ k)) := by
  have heq : uncurry3 (seedWaveEigen c₁ c₂ c₃ k) = fun p ↦
      c₁ * Real.exp (uncurry3 (phaseXi1 k) p) +
        c₂ * Real.exp (uncurry3 (phaseXi2 k) p) * Real.sin (uncurry3 (phaseXi3 k) p) +
        c₃ * Real.exp (uncurry3 (phaseXi2 k) p) * Real.cos (uncurry3 (phaseXi3 k) p) := rfl
  rw [heq]
  exact ((contDiff_const.mul (contDiff_phaseXi1 k).exp).add
    ((contDiff_const.mul (contDiff_phaseXi2 k).exp).mul (contDiff_phaseXi3 k).sin)).add
    ((contDiff_const.mul (contDiff_phaseXi2 k).exp).mul (contDiff_phaseXi3 k).cos)

/-- Global `C^∞` smoothness of `waveTheta` on `ℝ³`. -/
theorem contDiff_waveTheta (c₁ c₂ c₃ k : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (waveTheta c₁ c₂ c₃ k)) := by
  have heq : uncurry3 (waveTheta c₁ c₂ c₃ k) = fun p ↦
      c₁ * Real.exp (auxD1 k p.2.1 p.2.2) +
        c₂ * Real.exp (auxD2 k p.2.1 p.2.2) * Real.sin (uncurry3 (phaseXi3 k) p) +
        c₃ * Real.exp (auxD2 k p.2.1 p.2.2) * Real.cos (uncurry3 (phaseXi3 k) p) := rfl
  rw [heq]
  exact ((contDiff_const.mul (contDiff_auxD1_uncurry k).exp).add
    ((contDiff_const.mul (contDiff_auxD2_uncurry k).exp).mul (contDiff_phaseXi3 k).sin)).add
    ((contDiff_const.mul (contDiff_auxD2_uncurry k).exp).mul (contDiff_phaseXi3 k).cos)

/-- Global `C^∞` smoothness of `waveTheta7` on `ℝ³`. -/
theorem contDiff_waveTheta7 (c₁ c₂ c₃ k : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (waveTheta7 c₁ c₂ c₃ k)) := by
  have heq : uncurry3 (waveTheta7 c₁ c₂ c₃ k) = fun p ↦
      c₁ * Real.exp (auxD1 k p.2.1 p.2.2) +
        (c₂ + c₃) * Real.exp (auxD2 k p.2.1 p.2.2) * Real.cos (uncurry3 (phaseXi3 k) p) +
        (c₂ - c₃) * Real.exp (auxD2 k p.2.1 p.2.2) * Real.sin (uncurry3 (phaseXi3 k) p) := rfl
  rw [heq]
  exact ((contDiff_const.mul (contDiff_auxD1_uncurry k).exp).add
    ((contDiff_const.mul (contDiff_auxD2_uncurry k).exp).mul (contDiff_phaseXi3 k).cos)).add
    ((contDiff_const.mul (contDiff_auxD2_uncurry k).exp).mul (contDiff_phaseXi3 k).sin)

/-- Global `C^∞` smoothness of `waveAux2` on `ℝ³`. -/
theorem contDiff_waveAux2 (c₁ c₂ c₃ k : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (waveAux2 c₁ c₂ c₃ k)) := by
  have heq : uncurry3 (waveAux2 c₁ c₂ c₃ k) = fun p ↦
      c₁ * Real.exp (auxD1 k p.2.1 p.2.2) +
        2 * c₂ * Real.exp (auxD2 k p.2.1 p.2.2) * Real.cos (uncurry3 (phaseXi3 k) p) -
        2 * c₃ * Real.exp (auxD2 k p.2.1 p.2.2) * Real.sin (uncurry3 (phaseXi3 k) p) := rfl
  rw [heq]
  exact ((contDiff_const.mul (contDiff_auxD1_uncurry k).exp).add
    ((contDiff_const.mul (contDiff_auxD2_uncurry k).exp).mul (contDiff_phaseXi3 k).cos)).sub
    ((contDiff_const.mul (contDiff_auxD2_uncurry k).exp).mul (contDiff_phaseXi3 k).sin)

/-- Global `C^∞` smoothness of `waveAux3` on `ℝ³`. -/
theorem contDiff_waveAux3 (c₁ c₂ c₃ k : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (waveAux3 c₁ c₂ c₃ k)) := by
  have heq : uncurry3 (waveAux3 c₁ c₂ c₃ k) = fun p ↦
      c₁ * Real.exp (auxD1 k p.2.1 p.2.2) +
        2 * (c₂ - c₃) * Real.exp (auxD2 k p.2.1 p.2.2) * Real.cos (uncurry3 (phaseXi3 k) p) -
        2 * (c₂ + c₃) * Real.exp (auxD2 k p.2.1 p.2.2) * Real.sin (uncurry3 (phaseXi3 k) p) := rfl
  rw [heq]
  exact ((contDiff_const.mul (contDiff_auxD1_uncurry k).exp).add
    ((contDiff_const.mul (contDiff_auxD2_uncurry k).exp).mul (contDiff_phaseXi3 k).cos)).sub
    ((contDiff_const.mul (contDiff_auxD2_uncurry k).exp).mul (contDiff_phaseXi3 k).sin)

/-- Exponential-envelope factorization `ψ₁(x, y, t) = e^{k x} Θ(x, y, t)`. -/
theorem seedWaveEigen_eq_exp_mul_waveTheta (c₁ c₂ c₃ k x y t : ℝ) :
    seedWaveEigen c₁ c₂ c₃ k x y t = Real.exp (k * x) * waveTheta c₁ c₂ c₃ k x y t := by
  have h1 : phaseXi1 k x y t = k * x + auxD1 k y t := by
    simp only [phaseXi1_apply, auxD1_apply]; ring
  have h2 : phaseXi2 k x y t = k * x + auxD2 k y t := by
    simp only [phaseXi2_apply, auxD2_apply]; ring
  rw [seedWaveEigen_apply, waveTheta_apply, h1, h2, Real.exp_add, Real.exp_add]
  ring

/-- `seedWaveEigen` is nonzero at `(x, y, t)` if and only if its envelope `waveTheta` is nonzero. -/
theorem seedWaveEigen_ne_zero_iff {c₁ c₂ c₃ k x y t : ℝ} :
    seedWaveEigen c₁ c₂ c₃ k x y t ≠ 0 ↔ waveTheta c₁ c₂ c₃ k x y t ≠ 0 := by
  rw [seedWaveEigen_eq_exp_mul_waveTheta, mul_ne_zero_iff, and_iff_right (Real.exp_ne_zero _)]

private lemma hasDerivAt_phaseXi3_sliceX (k x y t : ℝ) :
    HasDerivAt (fun x' ↦ phaseXi3 k x' y t) k x := by
  have heq : (fun x' ↦ phaseXi3 k x' y t) =
      fun x' ↦ k * x' + (2 * k ^ 3 * y + (4 * k ^ 3 + 3 * k ^ 2) * t) := by
    ext x'; simp only [phaseXi3_apply]; ring
  rw [heq]
  simpa only [mul_one] using
    ((hasDerivAt_id' x).const_mul k).add_const (2 * k ^ 3 * y + (4 * k ^ 3 + 3 * k ^ 2) * t)

private lemma hasDerivAt_trigEnvelope_sliceX (A Bs Bc k x y t : ℝ) :
    HasDerivAt
      (fun x' ↦ A + Bs * Real.sin (phaseXi3 k x' y t) + Bc * Real.cos (phaseXi3 k x' y t))
      (k * (Bs * Real.cos (phaseXi3 k x y t) - Bc * Real.sin (phaseXi3 k x y t))) x := by
  have hxi := hasDerivAt_phaseXi3_sliceX k x y t
  have hd := ((hasDerivAt_const x A).fun_add ((hxi.sin).const_mul Bs)).fun_add
    ((hxi.cos).const_mul Bc)
  exact hd.congr_deriv (by ring)

/-- First `x`-derivative of `waveTheta`: `∂_x Θ = k (Θ₇ - Θ)`. -/
theorem partialX_waveTheta (c₁ c₂ c₃ k x y t : ℝ) :
    partialX (waveTheta c₁ c₂ c₃ k) x y t =
      k * (waveTheta7 c₁ c₂ c₃ k x y t - waveTheta c₁ c₂ c₃ k x y t) := by
  have hd := hasDerivAt_trigEnvelope_sliceX (c₁ * Real.exp (auxD1 k y t))
    (c₂ * Real.exp (auxD2 k y t)) (c₃ * Real.exp (auxD2 k y t)) k x y t
  rw [partialX_apply, waveTheta_def, hd.deriv, waveTheta7_apply]
  ring

/-- First `x`-derivative of `waveTheta7`: `∂_x Θ₇ = k (waveAux2 - Θ₇)`. -/
theorem partialX_waveTheta7 (c₁ c₂ c₃ k x y t : ℝ) :
    partialX (waveTheta7 c₁ c₂ c₃ k) x y t =
      k * (waveAux2 c₁ c₂ c₃ k x y t - waveTheta7 c₁ c₂ c₃ k x y t) := by
  have heq : (fun x' ↦ waveTheta7 c₁ c₂ c₃ k x' y t) = fun x' ↦
      c₁ * Real.exp (auxD1 k y t) +
        ((c₂ - c₃) * Real.exp (auxD2 k y t)) * Real.sin (phaseXi3 k x' y t) +
        ((c₂ + c₃) * Real.exp (auxD2 k y t)) * Real.cos (phaseXi3 k x' y t) := by
    ext x'; simp only [waveTheta7_apply]; ring
  have hd := hasDerivAt_trigEnvelope_sliceX (c₁ * Real.exp (auxD1 k y t))
    ((c₂ - c₃) * Real.exp (auxD2 k y t)) ((c₂ + c₃) * Real.exp (auxD2 k y t)) k x y t
  rw [partialX_apply, heq, hd.deriv, waveAux2_apply, waveTheta7_apply]
  ring

/-- First `x`-derivative of `waveAux2`: `∂_x waveAux2 = k (waveAux3 - waveAux2)`. -/
theorem partialX_waveAux2 (c₁ c₂ c₃ k x y t : ℝ) :
    partialX (waveAux2 c₁ c₂ c₃ k) x y t =
      k * (waveAux3 c₁ c₂ c₃ k x y t - waveAux2 c₁ c₂ c₃ k x y t) := by
  have heq : (fun x' ↦ waveAux2 c₁ c₂ c₃ k x' y t) = fun x' ↦
      c₁ * Real.exp (auxD1 k y t) +
        (-2 * c₃ * Real.exp (auxD2 k y t)) * Real.sin (phaseXi3 k x' y t) +
        (2 * c₂ * Real.exp (auxD2 k y t)) * Real.cos (phaseXi3 k x' y t) := by
    ext x'; simp only [waveAux2_apply]; ring
  have hd := hasDerivAt_trigEnvelope_sliceX (c₁ * Real.exp (auxD1 k y t))
    (-2 * c₃ * Real.exp (auxD2 k y t)) (2 * c₂ * Real.exp (auxD2 k y t)) k x y t
  rw [partialX_apply, heq, hd.deriv, waveAux3_apply, waveAux2_apply]
  ring

/-- First `x`-derivative of `waveAux3`. -/
theorem partialX_waveAux3 (c₁ c₂ c₃ k x y t : ℝ) :
    partialX (waveAux3 c₁ c₂ c₃ k) x y t =
      k * (-2 * (c₂ + c₃) * Real.exp (auxD2 k y t) * Real.cos (phaseXi3 k x y t) -
        2 * (c₂ - c₃) * Real.exp (auxD2 k y t) * Real.sin (phaseXi3 k x y t)) := by
  have heq : (fun x' ↦ waveAux3 c₁ c₂ c₃ k x' y t) = fun x' ↦
      c₁ * Real.exp (auxD1 k y t) +
        (-2 * (c₂ + c₃) * Real.exp (auxD2 k y t)) * Real.sin (phaseXi3 k x' y t) +
        (2 * (c₂ - c₃) * Real.exp (auxD2 k y t)) * Real.cos (phaseXi3 k x' y t) := by
    ext x'; simp only [waveAux3_apply]; ring
  have hd := hasDerivAt_trigEnvelope_sliceX (c₁ * Real.exp (auxD1 k y t))
    (-2 * (c₂ + c₃) * Real.exp (auxD2 k y t)) (2 * (c₂ - c₃) * Real.exp (auxD2 k y t)) k x y t
  rw [partialX_apply, heq, hd.deriv]

private lemma deriv_exp_mul_sliceX {P : ℝ → ℝ → ℝ → ℝ} (hP : ContDiff ℝ ∞ (uncurry3 P))
    (k c x y t : ℝ) :
    deriv (fun x' ↦ Real.exp (k * x') * (c * P x' y t)) x =
      Real.exp (k * x) * (c * (k * P x y t + partialX P x y t)) := by
  have hexp : HasDerivAt (fun x' ↦ Real.exp (k * x')) (Real.exp (k * x) * k) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).exp
  have hPx : HasDerivAt (fun x' ↦ P x' y t) (partialX P x y t) x :=
    (differentiableAt_sliceX hP.contDiffAt).hasDerivAt
  rw [(hexp.fun_mul (hPx.const_mul c)).deriv]
  ring

/-- First `x`-derivative of `seedWaveEigen`: `∂_x ψ₁ = e^{k x} (k Θ₇)`. -/
theorem partialX_seedWaveEigen (c₁ c₂ c₃ k x y t : ℝ) :
    partialX (seedWaveEigen c₁ c₂ c₃ k) x y t =
      Real.exp (k * x) * (k * waveTheta7 c₁ c₂ c₃ k x y t) := by
  have heq : (fun x' ↦ seedWaveEigen c₁ c₂ c₃ k x' y t) =
      fun x' ↦ Real.exp (k * x') * (1 * waveTheta c₁ c₂ c₃ k x' y t) := by
    ext x'; rw [seedWaveEigen_eq_exp_mul_waveTheta, one_mul]
  rw [partialX_apply, heq, deriv_exp_mul_sliceX (contDiff_waveTheta c₁ c₂ c₃ k),
    partialX_waveTheta]
  ring

/-- Second `x`-derivative of `seedWaveEigen`: `∂_x² ψ₁ = e^{k x} (k² waveAux2)`. -/
theorem partialX_two_seedWaveEigen (c₁ c₂ c₃ k x y t : ℝ) :
    partialX (partialX (seedWaveEigen c₁ c₂ c₃ k)) x y t =
      Real.exp (k * x) * (k ^ 2 * waveAux2 c₁ c₂ c₃ k x y t) := by
  have heq : (fun x' ↦ partialX (seedWaveEigen c₁ c₂ c₃ k) x' y t) =
      fun x' ↦ Real.exp (k * x') * (k * waveTheta7 c₁ c₂ c₃ k x' y t) :=
    funext fun x' ↦ partialX_seedWaveEigen c₁ c₂ c₃ k x' y t
  rw [partialX_apply, heq, deriv_exp_mul_sliceX (contDiff_waveTheta7 c₁ c₂ c₃ k),
    partialX_waveTheta7]
  ring

/-- Third `x`-derivative of `seedWaveEigen`: `∂_x³ ψ₁ = e^{k x} (k³ waveAux3)`. -/
theorem partialX_three_seedWaveEigen (c₁ c₂ c₃ k x y t : ℝ) :
    partialX (partialX (partialX (seedWaveEigen c₁ c₂ c₃ k))) x y t =
      Real.exp (k * x) * (k ^ 3 * waveAux3 c₁ c₂ c₃ k x y t) := by
  have heq : (fun x' ↦ partialX (partialX (seedWaveEigen c₁ c₂ c₃ k)) x' y t) =
      fun x' ↦ Real.exp (k * x') * (k ^ 2 * waveAux2 c₁ c₂ c₃ k x' y t) :=
    funext fun x' ↦ partialX_two_seedWaveEigen c₁ c₂ c₃ k x' y t
  rw [partialX_apply, heq, deriv_exp_mul_sliceX (contDiff_waveAux2 c₁ c₂ c₃ k),
    partialX_waveAux2]
  ring

private lemma partialY_seedWaveEigen (c₁ c₂ c₃ k x y t : ℝ) :
    partialY (seedWaveEigen c₁ c₂ c₃ k) x y t =
      Real.exp (k * x) * (k ^ 3 * waveAux3 c₁ c₂ c₃ k x y t) := by
  have hd1 : HasDerivAt (fun y' ↦ auxD1 k y' t) (k ^ 3) y := by
    have heq : (fun y' ↦ auxD1 k y' t) =
        fun y' ↦ k ^ 3 * y' + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t := rfl
    rw [heq]
    simpa only [mul_one] using
      ((hasDerivAt_id' y).const_mul (k ^ 3)).add_const ((2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t)
  have hd2 : HasDerivAt (fun y' ↦ auxD2 k y' t) (-2 * k ^ 3) y := by
    have heq : (fun y' ↦ auxD2 k y' t) = fun y' ↦ (-2 * k ^ 3) * y' - 4 * k ^ 3 * t := rfl
    rw [heq]
    simpa only [mul_one] using
      ((hasDerivAt_id' y).const_mul (-2 * k ^ 3)).sub_const (4 * k ^ 3 * t)
  have hd3 : HasDerivAt (fun y' ↦ phaseXi3 k x y' t) (2 * k ^ 3) y := by
    have heq : (fun y' ↦ phaseXi3 k x y' t) =
        fun y' ↦ (2 * k ^ 3) * y' + (k * x + (4 * k ^ 3 + 3 * k ^ 2) * t) := by
      ext y'; simp only [phaseXi3_apply]; ring
    rw [heq]
    simpa only [mul_one] using
      ((hasDerivAt_id' y).const_mul (2 * k ^ 3)).add_const (k * x + (4 * k ^ 3 + 3 * k ^ 2) * t)
  have heq : (fun y' ↦ seedWaveEigen c₁ c₂ c₃ k x y' t) =
      fun y' ↦ Real.exp (k * x) *
        (c₁ * Real.exp (auxD1 k y' t) +
          c₂ * Real.exp (auxD2 k y' t) * Real.sin (phaseXi3 k x y' t) +
          c₃ * Real.exp (auxD2 k y' t) * Real.cos (phaseXi3 k x y' t)) := by
    ext y'; rw [seedWaveEigen_eq_exp_mul_waveTheta, waveTheta_apply]
  have hdΘ := (((hd1.exp).const_mul c₁).fun_add
    (((hd2.exp).const_mul c₂).fun_mul hd3.sin)).fun_add
    (((hd2.exp).const_mul c₃).fun_mul hd3.cos)
  rw [partialY_apply, heq, (hdΘ.const_mul (Real.exp (k * x))).deriv, waveAux3_apply]
  ring

private lemma partialT_seedWaveEigen (c₁ c₂ c₃ k x y t : ℝ) :
    partialT (seedWaveEigen c₁ c₂ c₃ k) x y t =
      Real.exp (k * x) *
        (2 * k ^ 3 * waveAux3 c₁ c₂ c₃ k x y t +
          (3 / 2 : ℝ) * k ^ 2 * waveAux2 c₁ c₂ c₃ k x y t) := by
  have hd1 : HasDerivAt (fun t' ↦ auxD1 k y t') (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) t := by
    have heq : (fun t' ↦ auxD1 k y t') =
        fun t' ↦ (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t' + k ^ 3 * y := by
      ext t'; simp only [auxD1_apply]; ring
    rw [heq]
    simpa only [mul_one] using
      ((hasDerivAt_id' t).const_mul (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2)).add_const (k ^ 3 * y)
  have hd2 : HasDerivAt (fun t' ↦ auxD2 k y t') (-4 * k ^ 3) t := by
    have heq : (fun t' ↦ auxD2 k y t') = fun t' ↦ (-4 * k ^ 3) * t' - 2 * k ^ 3 * y := by
      ext t'; simp only [auxD2_apply]; ring
    rw [heq]
    simpa only [mul_one] using
      ((hasDerivAt_id' t).const_mul (-4 * k ^ 3)).sub_const (2 * k ^ 3 * y)
  have hd3 : HasDerivAt (fun t' ↦ phaseXi3 k x y t') (4 * k ^ 3 + 3 * k ^ 2) t := by
    have heq : (fun t' ↦ phaseXi3 k x y t') =
        fun t' ↦ (4 * k ^ 3 + 3 * k ^ 2) * t' + (k * x + 2 * k ^ 3 * y) := by
      ext t'; simp only [phaseXi3_apply]; ring
    rw [heq]
    simpa only [mul_one] using
      ((hasDerivAt_id' t).const_mul (4 * k ^ 3 + 3 * k ^ 2)).add_const (k * x + 2 * k ^ 3 * y)
  have heq : (fun t' ↦ seedWaveEigen c₁ c₂ c₃ k x y t') =
      fun t' ↦ Real.exp (k * x) *
        (c₁ * Real.exp (auxD1 k y t') +
          c₂ * Real.exp (auxD2 k y t') * Real.sin (phaseXi3 k x y t') +
          c₃ * Real.exp (auxD2 k y t') * Real.cos (phaseXi3 k x y t')) := by
    ext t'; rw [seedWaveEigen_eq_exp_mul_waveTheta, waveTheta_apply]
  have hdΘ := (((hd1.exp).const_mul c₁).fun_add
    (((hd2.exp).const_mul c₂).fun_mul hd3.sin)).fun_add
    (((hd2.exp).const_mul c₃).fun_mul hd3.cos)
  rw [partialT_apply, heq, (hdΘ.const_mul (Real.exp (k * x))).deriv, waveAux3_apply,
    waveAux2_apply]
  ring

/-- Pointwise Lax pair solution theorem for `seedWaveEigen` over the homogeneous seed potentials
`u(x, y, t) = H(t)`, `v(x, y, t) = H(t)` whenever `Λ(t) ≠ 0`. -/
theorem isLaxPairSolutionAt_seedWaveEigen {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k x y t : ℝ} (hΛ0 : Λ t ≠ 0) :
    IsLaxPairSolutionAt H Λ (fun _ _ t' ↦ H t') (fun _ _ t' ↦ H t')
      (seedWaveEigen c₁ c₂ c₃ k) x y t := by
  have hcd := (contDiff_seedWaveEigen c₁ c₂ c₃ k).contDiffAt (x := (x, y, t))
  refine ⟨hΛ0, (contDiffAt_sliceX hcd).of_le (by simp), differentiableAt_sliceY hcd,
    differentiableAt_sliceT hcd, ?_, ?_⟩
  · rw [laxL_apply, partialX_three_seedWaveEigen, partialY_seedWaveEigen]
    simp only [sub_self, zero_div, zero_mul, add_zero]
  · rw [laxM_apply, partialX_three_seedWaveEigen, partialX_two_seedWaveEigen,
      partialY_seedWaveEigen, partialT_seedWaveEigen]
    have hH2 : H t + H t - 2 * H t = 0 := by ring
    rw [sub_self, hH2]
    simp only [zero_div, zero_mul, add_zero]
    ring

/-- Global Lax pair solution theorem for `seedWaveEigen` over `u(x, y, t) = H(t)`,
`v(x, y, t) = H(t)` whenever `Λ` is nowhere zero. -/
theorem isLaxPairSolution_seedWaveEigen {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k : ℝ} (hΛ0 : ∀ t, Λ t ≠ 0) :
    IsLaxPairSolution H Λ (fun _ _ t' ↦ H t') (fun _ _ t' ↦ H t')
      (seedWaveEigen c₁ c₂ c₃ k) :=
  fun _ _ t ↦ isLaxPairSolutionAt_seedWaveEigen (hΛ0 t)

end SeedEigenfunction

/-! ### Closed-Form One-Fold Wave Solution and Logarithmic-Derivative Identities -/

section OneFoldWaveSolution

/-- Repaired numerator envelope
`Θ₁ = k² e^{d₂} [(c₂² + c₃²) e^{d₂} + c₁ c₃ e^{d₁} cos ξ₃ + c₁ c₂ e^{d₁} sin ξ₃]`
such that `∂_x² log ψ₁ = -Θ₁ / Θ²`. -/
noncomputable def waveTheta1 (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  k ^ 2 * Real.exp (auxD2 k y t) *
    ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t) +
      c₁ * c₃ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t) +
      c₁ * c₂ * Real.exp (auxD1 k y t) * Real.sin (phaseXi3 k x y t))

theorem waveTheta1_def (c₁ c₂ c₃ k : ℝ) :
    waveTheta1 c₁ c₂ c₃ k = fun x y t ↦
      k ^ 2 * Real.exp (auxD2 k y t) *
        ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t) +
          c₁ * c₃ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t) +
          c₁ * c₂ * Real.exp (auxD1 k y t) * Real.sin (phaseXi3 k x y t)) := rfl

@[simp, grind =]
theorem waveTheta1_apply (c₁ c₂ c₃ k x y t : ℝ) :
    waveTheta1 c₁ c₂ c₃ k x y t =
      k ^ 2 * Real.exp (auxD2 k y t) *
        ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t) +
          c₁ * c₃ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t) +
          c₁ * c₂ * Real.exp (auxD1 k y t) * Real.sin (phaseXi3 k x y t)) := rfl

/-- Verbatim printed numerator envelope from the source preprint with `cos ξ₃` in place of
`sin ξ₃` on the `c₁ c₂ e^{d₁}` term. -/
noncomputable def waveTheta1Printed (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  k ^ 2 * Real.exp (auxD2 k y t) *
    ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t) +
      c₁ * c₃ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t) +
      c₁ * c₂ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t))

theorem waveTheta1Printed_def (c₁ c₂ c₃ k : ℝ) :
    waveTheta1Printed c₁ c₂ c₃ k = fun x y t ↦
      k ^ 2 * Real.exp (auxD2 k y t) *
        ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t) +
          c₁ * c₃ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t) +
          c₁ * c₂ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t)) := rfl

@[simp, grind =]
theorem waveTheta1Printed_apply (c₁ c₂ c₃ k x y t : ℝ) :
    waveTheta1Printed c₁ c₂ c₃ k x y t =
      k ^ 2 * Real.exp (auxD2 k y t) *
        ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t) +
          c₁ * c₃ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t) +
          c₁ * c₂ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t)) := rfl

/-- Cubic numerator envelope `Θ₂` appearing in `v[1] = H(t) - 3 Λ(t) Θ₂ / (2 Θ³)` via
`(∂_x log ψ₁)(∂_x² log ψ₁) + ∂_x³ log ψ₁ = -Θ₂ / (2 Θ³)`. -/
noncomputable def waveTheta2 (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  k ^ 3 * Real.exp (auxD2 k y t) *
    (3 * c₁ * c₂ ^ 2 * Real.exp (auxD1 k y t + auxD2 k y t) +
      3 * c₁ * c₃ ^ 2 * Real.exp (auxD1 k y t + auxD2 k y t) +
      2 * (c₁ ^ 2 * (c₂ + c₃) * Real.exp (2 * auxD1 k y t) +
          (c₃ ^ 3 - c₂ ^ 3 + c₂ ^ 2 * c₃ - c₂ * c₃ ^ 2) * Real.exp (2 * auxD2 k y t)) *
        Real.cos (phaseXi3 k x y t) -
      (c₁ * c₂ ^ 2 - c₁ * c₃ ^ 2) * Real.exp (auxD1 k y t + auxD2 k y t) *
        Real.cos (2 * phaseXi3 k x y t) +
      2 * (c₁ ^ 2 * c₂ - c₁ ^ 2 * c₃) * Real.exp (2 * auxD1 k y t) *
        Real.sin (phaseXi3 k x y t) +
      2 * c₂ ^ 3 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
      2 * c₂ ^ 2 * c₃ * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
      2 * c₂ * c₃ ^ 2 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
      2 * c₃ ^ 3 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
      2 * c₁ * c₂ * c₃ * Real.exp (auxD1 k y t + auxD2 k y t) *
        Real.sin (2 * phaseXi3 k x y t))

theorem waveTheta2_def (c₁ c₂ c₃ k : ℝ) :
    waveTheta2 c₁ c₂ c₃ k = fun x y t ↦
      k ^ 3 * Real.exp (auxD2 k y t) *
        (3 * c₁ * c₂ ^ 2 * Real.exp (auxD1 k y t + auxD2 k y t) +
          3 * c₁ * c₃ ^ 2 * Real.exp (auxD1 k y t + auxD2 k y t) +
          2 * (c₁ ^ 2 * (c₂ + c₃) * Real.exp (2 * auxD1 k y t) +
              (c₃ ^ 3 - c₂ ^ 3 + c₂ ^ 2 * c₃ - c₂ * c₃ ^ 2) * Real.exp (2 * auxD2 k y t)) *
            Real.cos (phaseXi3 k x y t) -
          (c₁ * c₂ ^ 2 - c₁ * c₃ ^ 2) * Real.exp (auxD1 k y t + auxD2 k y t) *
            Real.cos (2 * phaseXi3 k x y t) +
          2 * (c₁ ^ 2 * c₂ - c₁ ^ 2 * c₃) * Real.exp (2 * auxD1 k y t) *
            Real.sin (phaseXi3 k x y t) +
          2 * c₂ ^ 3 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
          2 * c₂ ^ 2 * c₃ * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
          2 * c₂ * c₃ ^ 2 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
          2 * c₃ ^ 3 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
          2 * c₁ * c₂ * c₃ * Real.exp (auxD1 k y t + auxD2 k y t) *
            Real.sin (2 * phaseXi3 k x y t)) := rfl

@[simp, grind =]
theorem waveTheta2_apply (c₁ c₂ c₃ k x y t : ℝ) :
    waveTheta2 c₁ c₂ c₃ k x y t =
      k ^ 3 * Real.exp (auxD2 k y t) *
        (3 * c₁ * c₂ ^ 2 * Real.exp (auxD1 k y t + auxD2 k y t) +
          3 * c₁ * c₃ ^ 2 * Real.exp (auxD1 k y t + auxD2 k y t) +
          2 * (c₁ ^ 2 * (c₂ + c₃) * Real.exp (2 * auxD1 k y t) +
              (c₃ ^ 3 - c₂ ^ 3 + c₂ ^ 2 * c₃ - c₂ * c₃ ^ 2) * Real.exp (2 * auxD2 k y t)) *
            Real.cos (phaseXi3 k x y t) -
          (c₁ * c₂ ^ 2 - c₁ * c₃ ^ 2) * Real.exp (auxD1 k y t + auxD2 k y t) *
            Real.cos (2 * phaseXi3 k x y t) +
          2 * (c₁ ^ 2 * c₂ - c₁ ^ 2 * c₃) * Real.exp (2 * auxD1 k y t) *
            Real.sin (phaseXi3 k x y t) +
          2 * c₂ ^ 3 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
          2 * c₂ ^ 2 * c₃ * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
          2 * c₂ * c₃ ^ 2 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
          2 * c₃ ^ 3 * Real.exp (2 * auxD2 k y t) * Real.sin (phaseXi3 k x y t) +
          2 * c₁ * c₂ * c₃ * Real.exp (auxD1 k y t + auxD2 k y t) *
            Real.sin (2 * phaseXi3 k x y t)) := rfl

/-- Closed-form first component `u[1] = H(t) - 3 Λ(t) Θ₁ / Θ²` of the one-fold wave solution. -/
noncomputable def oneFoldWaveU (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  H t - 3 * Λ t * waveTheta1 c₁ c₂ c₃ k x y t / (waveTheta c₁ c₂ c₃ k x y t) ^ 2

theorem oneFoldWaveU_def (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k : ℝ) :
    oneFoldWaveU H Λ c₁ c₂ c₃ k = fun x y t ↦
      H t - 3 * Λ t * waveTheta1 c₁ c₂ c₃ k x y t / (waveTheta c₁ c₂ c₃ k x y t) ^ 2 := rfl

@[simp, grind =]
theorem oneFoldWaveU_apply (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k x y t : ℝ) :
    oneFoldWaveU H Λ c₁ c₂ c₃ k x y t =
      H t - 3 * Λ t * waveTheta1 c₁ c₂ c₃ k x y t / (waveTheta c₁ c₂ c₃ k x y t) ^ 2 := rfl

/-- Verbatim printed first component `H(t) - 3 Λ(t) Θ_{1,printed} / Θ²` from the source text. -/
noncomputable def oneFoldWaveUPrinted (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  H t - 3 * Λ t * waveTheta1Printed c₁ c₂ c₃ k x y t / (waveTheta c₁ c₂ c₃ k x y t) ^ 2

theorem oneFoldWaveUPrinted_def (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k : ℝ) :
    oneFoldWaveUPrinted H Λ c₁ c₂ c₃ k = fun x y t ↦
      H t - 3 * Λ t * waveTheta1Printed c₁ c₂ c₃ k x y t /
        (waveTheta c₁ c₂ c₃ k x y t) ^ 2 := rfl

@[simp, grind =]
theorem oneFoldWaveUPrinted_apply (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k x y t : ℝ) :
    oneFoldWaveUPrinted H Λ c₁ c₂ c₃ k x y t =
      H t - 3 * Λ t * waveTheta1Printed c₁ c₂ c₃ k x y t /
        (waveTheta c₁ c₂ c₃ k x y t) ^ 2 := rfl

/-- Closed-form second component `v[1] = H(t) - 3 Λ(t) Θ₂ / (2 Θ³)` of the one-fold wave
solution. -/
noncomputable def oneFoldWaveV (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k x y t : ℝ) : ℝ :=
  H t - 3 * Λ t * waveTheta2 c₁ c₂ c₃ k x y t / (2 * (waveTheta c₁ c₂ c₃ k x y t) ^ 3)

theorem oneFoldWaveV_def (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k : ℝ) :
    oneFoldWaveV H Λ c₁ c₂ c₃ k = fun x y t ↦
      H t - 3 * Λ t * waveTheta2 c₁ c₂ c₃ k x y t / (2 * (waveTheta c₁ c₂ c₃ k x y t) ^ 3) := rfl

@[simp, grind =]
theorem oneFoldWaveV_apply (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k x y t : ℝ) :
    oneFoldWaveV H Λ c₁ c₂ c₃ k x y t =
      H t - 3 * Λ t * waveTheta2 c₁ c₂ c₃ k x y t / (2 * (waveTheta c₁ c₂ c₃ k x y t) ^ 3) := rfl

/-- Global `C^∞` smoothness of `waveTheta1` on `ℝ³`. -/
theorem contDiff_waveTheta1 (c₁ c₂ c₃ k : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (waveTheta1 c₁ c₂ c₃ k)) := by
  have heq : uncurry3 (waveTheta1 c₁ c₂ c₃ k) = fun p ↦
      k ^ 2 * Real.exp (auxD2 k p.2.1 p.2.2) *
        ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k p.2.1 p.2.2) +
          c₁ * c₃ * Real.exp (auxD1 k p.2.1 p.2.2) * Real.cos (uncurry3 (phaseXi3 k) p) +
          c₁ * c₂ * Real.exp (auxD1 k p.2.1 p.2.2) * Real.sin (uncurry3 (phaseXi3 k) p)) := rfl
  rw [heq]
  have hd1 := (contDiff_auxD1_uncurry k).exp
  have hd2 := (contDiff_auxD2_uncurry k).exp
  have hxi := contDiff_phaseXi3 k
  exact (contDiff_const.mul hd2).mul
    (((contDiff_const.mul hd2).add ((contDiff_const.mul hd1).mul hxi.cos)).add
      ((contDiff_const.mul hd1).mul hxi.sin))

/-- Global `C^∞` smoothness of `waveTheta2` on `ℝ³`. -/
theorem contDiff_waveTheta2 (c₁ c₂ c₃ k : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (waveTheta2 c₁ c₂ c₃ k)) := by
  have heq : uncurry3 (waveTheta2 c₁ c₂ c₃ k) = fun p ↦
      k ^ 3 * Real.exp (auxD2 k p.2.1 p.2.2) *
        (3 * c₁ * c₂ ^ 2 * Real.exp (auxD1 k p.2.1 p.2.2 + auxD2 k p.2.1 p.2.2) +
          3 * c₁ * c₃ ^ 2 * Real.exp (auxD1 k p.2.1 p.2.2 + auxD2 k p.2.1 p.2.2) +
          2 * (c₁ ^ 2 * (c₂ + c₃) * Real.exp (2 * auxD1 k p.2.1 p.2.2) +
              (c₃ ^ 3 - c₂ ^ 3 + c₂ ^ 2 * c₃ - c₂ * c₃ ^ 2) *
                Real.exp (2 * auxD2 k p.2.1 p.2.2)) *
            Real.cos (uncurry3 (phaseXi3 k) p) -
          (c₁ * c₂ ^ 2 - c₁ * c₃ ^ 2) * Real.exp (auxD1 k p.2.1 p.2.2 + auxD2 k p.2.1 p.2.2) *
            Real.cos (2 * uncurry3 (phaseXi3 k) p) +
          2 * (c₁ ^ 2 * c₂ - c₁ ^ 2 * c₃) * Real.exp (2 * auxD1 k p.2.1 p.2.2) *
            Real.sin (uncurry3 (phaseXi3 k) p) +
          2 * c₂ ^ 3 * Real.exp (2 * auxD2 k p.2.1 p.2.2) * Real.sin (uncurry3 (phaseXi3 k) p) +
          2 * c₂ ^ 2 * c₃ * Real.exp (2 * auxD2 k p.2.1 p.2.2) *
            Real.sin (uncurry3 (phaseXi3 k) p) +
          2 * c₂ * c₃ ^ 2 * Real.exp (2 * auxD2 k p.2.1 p.2.2) *
            Real.sin (uncurry3 (phaseXi3 k) p) +
          2 * c₃ ^ 3 * Real.exp (2 * auxD2 k p.2.1 p.2.2) * Real.sin (uncurry3 (phaseXi3 k) p) +
          2 * c₁ * c₂ * c₃ * Real.exp (auxD1 k p.2.1 p.2.2 + auxD2 k p.2.1 p.2.2) *
            Real.sin (2 * uncurry3 (phaseXi3 k) p)) := rfl
  rw [heq]
  have hd1 := contDiff_auxD1_uncurry k
  have hd2 := contDiff_auxD2_uncurry k
  have hxi := contDiff_phaseXi3 k
  have he12 := (hd1.add hd2).exp
  have he21 := ((contDiff_const (c := (2 : ℝ))).mul hd1).exp
  have he22 := ((contDiff_const (c := (2 : ℝ))).mul hd2).exp
  have h2xi := (contDiff_const (c := (2 : ℝ))).mul hxi
  refine (contDiff_const.mul hd2.exp).mul ?_
  refine (((((((((contDiff_const.mul he12).add (contDiff_const.mul he12)).add
    ((contDiff_const.mul ((contDiff_const.mul he21).add (contDiff_const.mul he22))).mul
      hxi.cos)).sub
    ((contDiff_const.mul he12).mul h2xi.cos)).add
    ((contDiff_const.mul he21).mul hxi.sin)).add
    ((contDiff_const.mul he22).mul hxi.sin)).add
    ((contDiff_const.mul he22).mul hxi.sin)).add
    ((contDiff_const.mul he22).mul hxi.sin)).add
    ((contDiff_const.mul he22).mul hxi.sin)).add
    ((contDiff_const.mul he12).mul h2xi.sin)

/-- First `x`-derivative of `waveTheta1`. -/
theorem partialX_waveTheta1 (c₁ c₂ c₃ k x y t : ℝ) :
    partialX (waveTheta1 c₁ c₂ c₃ k) x y t =
      k ^ 3 * Real.exp (auxD2 k y t) *
        (c₁ * c₂ * Real.exp (auxD1 k y t) * Real.cos (phaseXi3 k x y t) -
          c₁ * c₃ * Real.exp (auxD1 k y t) * Real.sin (phaseXi3 k x y t)) := by
  have heq : (fun x' ↦ waveTheta1 c₁ c₂ c₃ k x' y t) = fun x' ↦
      k ^ 2 * Real.exp (auxD2 k y t) *
        ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t) +
          (c₁ * c₂ * Real.exp (auxD1 k y t)) * Real.sin (phaseXi3 k x' y t) +
          (c₁ * c₃ * Real.exp (auxD1 k y t)) * Real.cos (phaseXi3 k x' y t)) := by
    ext x'; simp only [waveTheta1_apply]; ring
  have hd := hasDerivAt_trigEnvelope_sliceX ((c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t))
    (c₁ * c₂ * Real.exp (auxD1 k y t)) (c₁ * c₃ * Real.exp (auxD1 k y t)) k x y t
  rw [partialX_apply, heq, (hd.const_mul (k ^ 2 * Real.exp (auxD2 k y t))).deriv]
  ring

/-- First logarithmic `x`-derivative of `seedWaveEigen`: `∂_x log ψ₁ = k Θ₇ / Θ` whenever
`Θ ≠ 0`. -/
theorem partialX_logField_seedWaveEigen {c₁ c₂ c₃ k x y t : ℝ}
    (hΘ : waveTheta c₁ c₂ c₃ k x y t ≠ 0) :
    partialX (logField (seedWaveEigen c₁ c₂ c₃ k)) x y t =
      k * waveTheta7 c₁ c₂ c₃ k x y t / waveTheta c₁ c₂ c₃ k x y t := by
  have hψ_ne : seedWaveEigen c₁ c₂ c₃ k x y t ≠ 0 := seedWaveEigen_ne_zero_iff.mpr hΘ
  have hψ_diff : DifferentiableAt ℝ (fun x' ↦ seedWaveEigen c₁ c₂ c₃ k x' y t) x :=
    differentiableAt_sliceX (contDiff_seedWaveEigen c₁ c₂ c₃ k).contDiffAt
  rw [partialX_logField hψ_diff hψ_ne, partialX_seedWaveEigen, seedWaveEigen_eq_exp_mul_waveTheta,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Second logarithmic `x`-derivative of `seedWaveEigen`: `∂_x² log ψ₁ = -Θ₁ / Θ²` whenever
`Θ ≠ 0`. -/
theorem partialX_two_logField_seedWaveEigen {c₁ c₂ c₃ k x y t : ℝ}
    (hΘ : waveTheta c₁ c₂ c₃ k x y t ≠ 0) :
    partialX (partialX (logField (seedWaveEigen c₁ c₂ c₃ k))) x y t =
      -waveTheta1 c₁ c₂ c₃ k x y t / (waveTheta c₁ c₂ c₃ k x y t) ^ 2 := by
  have hΘ_cont : ContinuousAt (fun x' ↦ waveTheta c₁ c₂ c₃ k x' y t) x :=
    (differentiableAt_sliceX (contDiff_waveTheta c₁ c₂ c₃ k).contDiffAt).continuousAt
  have hev : (fun x' ↦ partialX (logField (seedWaveEigen c₁ c₂ c₃ k)) x' y t) =ᶠ[𝓝 x]
      fun x' ↦ k * waveTheta7 c₁ c₂ c₃ k x' y t / waveTheta c₁ c₂ c₃ k x' y t := by
    filter_upwards [hΘ_cont.tendsto.eventually_ne hΘ] with x' hx'
    exact partialX_logField_seedWaveEigen hx'
  have hd7 : HasDerivAt (fun x' ↦ k * waveTheta7 c₁ c₂ c₃ k x' y t)
      (k * partialX (waveTheta7 c₁ c₂ c₃ k) x y t) x :=
    ((differentiableAt_sliceX (contDiff_waveTheta7 c₁ c₂ c₃ k).contDiffAt).hasDerivAt).const_mul k
  have hd0 : HasDerivAt (fun x' ↦ waveTheta c₁ c₂ c₃ k x' y t)
      (partialX (waveTheta c₁ c₂ c₃ k) x y t) x :=
    (differentiableAt_sliceX (contDiff_waveTheta c₁ c₂ c₃ k).contDiffAt).hasDerivAt
  rw [partialX_apply, hev.deriv_eq, (hd7.fun_div hd0 hΘ).deriv]
  congr 1
  rw [partialX_waveTheta7, partialX_waveTheta, waveAux2_apply, waveTheta7_apply, waveTheta_apply,
    waveTheta1_apply]
  have hsc := Real.sin_sq_add_cos_sq (phaseXi3 k x y t)
  linear_combination -k ^ 2 * (c₂ ^ 2 + c₃ ^ 2) * Real.exp (auxD2 k y t) ^ 2 * hsc

/-- Third logarithmic `x`-derivative of `seedWaveEigen` when `Θ ≠ 0`:
`∂_x³ log ψ₁ = (-∂_x Θ₁ · Θ + 2 Θ₁ · ∂_x Θ) / Θ³`. -/
theorem partialX_three_logField_seedWaveEigen {c₁ c₂ c₃ k x y t : ℝ}
    (hΘ : waveTheta c₁ c₂ c₃ k x y t ≠ 0) :
    partialX (partialX (partialX (logField (seedWaveEigen c₁ c₂ c₃ k)))) x y t =
      (-partialX (waveTheta1 c₁ c₂ c₃ k) x y t * waveTheta c₁ c₂ c₃ k x y t +
        2 * waveTheta1 c₁ c₂ c₃ k x y t * partialX (waveTheta c₁ c₂ c₃ k) x y t) /
        (waveTheta c₁ c₂ c₃ k x y t) ^ 3 := by
  have hΘ_cont : ContinuousAt (fun x' ↦ waveTheta c₁ c₂ c₃ k x' y t) x :=
    (differentiableAt_sliceX (contDiff_waveTheta c₁ c₂ c₃ k).contDiffAt).continuousAt
  have hev : (fun x' ↦ partialX (partialX (logField (seedWaveEigen c₁ c₂ c₃ k))) x' y t) =ᶠ[𝓝 x]
      fun x' ↦ -waveTheta1 c₁ c₂ c₃ k x' y t / (waveTheta c₁ c₂ c₃ k x' y t) ^ 2 := by
    filter_upwards [hΘ_cont.tendsto.eventually_ne hΘ] with x' hx'
    exact partialX_two_logField_seedWaveEigen hx'
  have hd1 : HasDerivAt (fun x' ↦ -waveTheta1 c₁ c₂ c₃ k x' y t)
      (-partialX (waveTheta1 c₁ c₂ c₃ k) x y t) x :=
    ((differentiableAt_sliceX (contDiff_waveTheta1 c₁ c₂ c₃ k).contDiffAt).hasDerivAt).fun_neg
  have hd0 : HasDerivAt (fun x' ↦ waveTheta c₁ c₂ c₃ k x' y t)
      (partialX (waveTheta c₁ c₂ c₃ k) x y t) x :=
    (differentiableAt_sliceX (contDiff_waveTheta c₁ c₂ c₃ k).contDiffAt).hasDerivAt
  have hd0_sq : HasDerivAt (fun x' ↦ (waveTheta c₁ c₂ c₃ k x' y t) ^ 2)
      (2 * waveTheta c₁ c₂ c₃ k x y t * partialX (waveTheta c₁ c₂ c₃ k) x y t) x := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc] using hd0.fun_pow 2
  rw [partialX_apply, hev.deriv_eq, (hd1.fun_div hd0_sq (pow_ne_zero 2 hΘ)).deriv]
  field_simp [hΘ]
  ring

/-- Cubic logarithmic-derivative identity for `seedWaveEigen`:
`(∂_x log ψ₁)(∂_x² log ψ₁) + ∂_x³ log ψ₁ = -Θ₂ / (2 Θ³)` whenever `Θ ≠ 0`. -/
theorem logField_seedWaveEigen_cubic_combo {c₁ c₂ c₃ k x y t : ℝ}
    (hΘ : waveTheta c₁ c₂ c₃ k x y t ≠ 0) :
    partialX (logField (seedWaveEigen c₁ c₂ c₃ k)) x y t *
        partialX (partialX (logField (seedWaveEigen c₁ c₂ c₃ k))) x y t +
      partialX (partialX (partialX (logField (seedWaveEigen c₁ c₂ c₃ k)))) x y t =
      -waveTheta2 c₁ c₂ c₃ k x y t / (2 * (waveTheta c₁ c₂ c₃ k x y t) ^ 3) := by
  rw [partialX_logField_seedWaveEigen hΘ, partialX_two_logField_seedWaveEigen hΘ,
    partialX_three_logField_seedWaveEigen hΘ]
  have hcombine :
      k * waveTheta7 c₁ c₂ c₃ k x y t / waveTheta c₁ c₂ c₃ k x y t *
          (-waveTheta1 c₁ c₂ c₃ k x y t / (waveTheta c₁ c₂ c₃ k x y t) ^ 2) +
        (-partialX (waveTheta1 c₁ c₂ c₃ k) x y t * waveTheta c₁ c₂ c₃ k x y t +
          2 * waveTheta1 c₁ c₂ c₃ k x y t * partialX (waveTheta c₁ c₂ c₃ k) x y t) /
          (waveTheta c₁ c₂ c₃ k x y t) ^ 3 =
      (2 * (-k * waveTheta7 c₁ c₂ c₃ k x y t * waveTheta1 c₁ c₂ c₃ k x y t -
          partialX (waveTheta1 c₁ c₂ c₃ k) x y t * waveTheta c₁ c₂ c₃ k x y t +
          2 * waveTheta1 c₁ c₂ c₃ k x y t * partialX (waveTheta c₁ c₂ c₃ k) x y t)) /
        (2 * (waveTheta c₁ c₂ c₃ k x y t) ^ 3) := by
    field_simp [hΘ]; ring
  rw [hcombine]
  congr 1
  have hexp12 : Real.exp (auxD1 k y t + auxD2 k y t) =
      Real.exp (auxD1 k y t) * Real.exp (auxD2 k y t) := Real.exp_add _ _
  have hexp21 : Real.exp (2 * auxD1 k y t) = Real.exp (auxD1 k y t) ^ 2 := by
    rw [show 2 * auxD1 k y t = auxD1 k y t + auxD1 k y t by ring, Real.exp_add]; ring
  have hexp22 : Real.exp (2 * auxD2 k y t) = Real.exp (auxD2 k y t) ^ 2 := by
    rw [show 2 * auxD2 k y t = auxD2 k y t + auxD2 k y t by ring, Real.exp_add]; ring
  rw [partialX_waveTheta1, partialX_waveTheta, waveTheta2_apply, waveTheta1_apply,
    waveTheta7_apply, waveTheta_apply, hexp12, hexp21, hexp22, Real.cos_two_mul',
    Real.sin_two_mul]
  have hs2 : Real.sin (phaseXi3 k x y t) ^ 2 = 1 - Real.cos (phaseXi3 k x y t) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (phaseXi3 k x y t)
  ring_nf; rw [hs2]; ring

/-- Exact agreement of `oneFoldWaveU` with the one-fold Darboux transformation `oneFoldDarbouxU`
applied to `u = H(t)` and `seedWaveEigen` whenever `waveTheta ≠ 0`. -/
theorem oneFoldWaveU_eq_oneFoldDarbouxU {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k x y t : ℝ}
    (hΘ : waveTheta c₁ c₂ c₃ k x y t ≠ 0) :
    oneFoldWaveU H Λ c₁ c₂ c₃ k x y t =
      oneFoldDarbouxU Λ (fun _ _ t' ↦ H t') (seedWaveEigen c₁ c₂ c₃ k) x y t := by
  rw [oneFoldWaveU_apply, oneFoldDarbouxU_apply, partialX_two_logField_seedWaveEigen hΘ]
  ring

/-- Exact agreement of `oneFoldWaveV` with the one-fold Darboux transformation `oneFoldDarbouxV`
applied to `u = v = H(t)` and `seedWaveEigen` whenever `waveTheta ≠ 0`. -/
theorem oneFoldWaveV_eq_oneFoldDarbouxV {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k x y t : ℝ}
    (hΘ : waveTheta c₁ c₂ c₃ k x y t ≠ 0) :
    oneFoldWaveV H Λ c₁ c₂ c₃ k x y t =
      oneFoldDarbouxV Λ (fun _ _ t' ↦ H t') (fun _ _ t' ↦ H t')
        (seedWaveEigen c₁ c₂ c₃ k) x y t := by
  rw [oneFoldWaveV_apply, oneFoldDarbouxV_apply, logField_seedWaveEigen_cubic_combo hΘ]
  simp only [partialX_apply, deriv_const]
  ring

/-- **Pointwise DFCB solution theorem for the closed-form one-fold wave solution**: whenever
`Λ(t) ≠ 0`, `H` and `Λ` are differentiable at `t`, and `waveTheta c₁ c₂ c₃ k x y t ≠ 0`, the
closed-form pair `(oneFoldWaveU, oneFoldWaveV)` satisfies `IsDfcbSolutionAt` at `(x, y, t)`. -/
theorem isDfcbSolutionAt_oneFoldWave {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k x y t : ℝ}
    (hΛ0 : Λ t ≠ 0) (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t)
    (hΘ : waveTheta c₁ c₂ c₃ k x y t ≠ 0) :
    IsDfcbSolutionAt H Λ (oneFoldWaveU H Λ c₁ c₂ c₃ k) (oneFoldWaveV H Λ c₁ c₂ c₃ k) x y t := by
  have hnorm0 : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ fun _ _ t' ↦ H t')) (x, y, t) := by
    have heq : uncurry3 (normPotential H Λ fun _ _ t' ↦ H t') = fun _ ↦ 0 := by
      ext p; exact normPotential_seed H Λ p.1 p.2.1 p.2.2
    rw [heq]; exact contDiffAt_const
  have hlax : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (x, y, t),
      IsLaxPairSolutionAt H Λ (fun _ _ t' ↦ H t') (fun _ _ t' ↦ H t')
        (seedWaveEigen c₁ c₂ c₃ k) p.1 p.2.1 p.2.2 := by
    filter_upwards [(continuousAt_snd.snd :
      ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (x, y, t)).eventually
        (hΛ.continuousAt.tendsto.eventually_ne hΛ0)] with p hp
    exact isLaxPairSolutionAt_seedWaveEigen hp
  have hdarb := isDfcbSolutionAt_oneFoldDarboux hH hΛ hnorm0 hnorm0
    (contDiff_seedWaveEigen c₁ c₂ c₃ k).contDiffAt (seedWaveEigen_ne_zero_iff.mpr hΘ)
    (Eventually.of_forall fun x' ↦ isDfcbSolutionAt_seed hΛ0 hH hΛ) hlax
  have hΘ_ev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (x, y, t), waveTheta c₁ c₂ c₃ k p.1 p.2.1 p.2.2 ≠ 0 :=
    (contDiff_waveTheta c₁ c₂ c₃ k).continuous.continuousAt.tendsto.eventually_ne hΘ
  exact hdarb.congr_nhds
    (hΘ_ev.mono fun _ hp ↦ (oneFoldWaveU_eq_oneFoldDarbouxU hp).symm)
    (hΘ_ev.mono fun _ hp ↦ (oneFoldWaveV_eq_oneFoldDarbouxV hp).symm)

/-- **Global DFCB solution theorem for nowhere-singular one-fold wave envelopes**: when `Λ` is
nowhere zero, `H` and `Λ` are differentiable, and `waveTheta c₁ c₂ c₃ k` vanishes nowhere on `ℝ³`,
`(oneFoldWaveU, oneFoldWaveV)` is a global classical DFCB solution. -/
theorem isDfcbSolution_oneFoldWave {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k : ℝ}
    (hΛ0 : ∀ t, Λ t ≠ 0) (hH : Differentiable ℝ H) (hΛ : Differentiable ℝ Λ)
    (hΘ : ∀ x y t, waveTheta c₁ c₂ c₃ k x y t ≠ 0) :
    IsDfcbSolution H Λ (oneFoldWaveU H Λ c₁ c₂ c₃ k) (oneFoldWaveV H Λ c₁ c₂ c₃ k) :=
  fun x y t ↦ isDfcbSolutionAt_oneFoldWave (hΛ0 t) (hH t) (hΛ t) (hΘ x y t)

/-- Non-degenerate hybrid periodic-exponential benchmark witness with time-dependent forcing
`H(t) = t` and damping scaling `Λ(t) = e^t` at `(c₁, c₂, c₃, k) = (2, 1, 0, 1)` and `(0, 0, 0)`. -/
theorem oneFoldWave_periodic_witness :
    waveTheta 2 1 0 1 0 0 0 = 2 ∧
      IsDfcbSolutionAt (fun t ↦ t) Real.exp
        (oneFoldWaveU (fun t ↦ t) Real.exp 2 1 0 1)
        (oneFoldWaveV (fun t ↦ t) Real.exp 2 1 0 1) 0 0 0 ∧
      oneFoldWaveU (fun t ↦ t) Real.exp 2 1 0 1 0 0 0 = -3 / 4 := by
  have hΘ2 : waveTheta 2 1 0 1 0 0 0 = 2 := by
    simp only [waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  refine ⟨hΘ2, isDfcbSolutionAt_oneFoldWave (Real.exp_ne_zero 0) differentiableAt_id
    Real.differentiableAt_exp (by rw [hΘ2]; norm_num), ?_⟩
  rw [oneFoldWaveU_apply, hΘ2, waveTheta1_apply]
  simp only [auxD1_apply, auxD2_apply, phaseXi3_apply]
  norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]

end OneFoldWaveSolution

/-! ### Disproof Witness for the Verbatim Printed `Θ₁` Envelope -/

section PrintedTheta1Counterexample

private noncomputable def printedDeltaU (x y t : ℝ) : ℝ :=
  -3 * Real.exp (auxD2 1 y t + auxD1 1 y t) *
    (Real.cos (phaseXi3 1 x y t) - Real.sin (phaseXi3 1 x y t)) /
    (waveTheta 1 1 0 1 x y t) ^ 2

private lemma oneFoldWaveUPrinted_eq_add_delta (x y t : ℝ) :
    oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1 x y t =
      oneFoldWaveU (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1 x y t + printedDeltaU x y t := by
  simp only [oneFoldWaveUPrinted_apply, oneFoldWaveU_apply, printedDeltaU,
    waveTheta1Printed_apply, waveTheta1_apply, Real.exp_add]
  ring

private lemma contDiffAt_printedDeltaU_origin (hΘ0 : waveTheta 1 1 0 1 0 0 0 ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 printedDeltaU) (0, 0, 0) := by
  have heq : uncurry3 printedDeltaU = fun p ↦
      (-3 * Real.exp (auxD2 1 p.2.1 p.2.2 + auxD1 1 p.2.1 p.2.2) *
        (Real.cos (uncurry3 (phaseXi3 1) p) - Real.sin (uncurry3 (phaseXi3 1) p))) /
        (uncurry3 (waveTheta 1 1 0 1) p) ^ 2 := rfl
  rw [heq]
  have hexp :=
    ((contDiff_auxD2_uncurry 1).add (contDiff_auxD1_uncurry 1)).exp.contDiffAt (x := (0, 0, 0))
  have htrig :=
    ((contDiff_phaseXi3 1).cos.sub (contDiff_phaseXi3 1).sin).contDiffAt (x := (0, 0, 0))
  exact ((contDiffAt_const.mul hexp).mul htrig).div
    (((contDiff_waveTheta 1 1 0 1).pow 2).contDiffAt) (pow_ne_zero 2 hΘ0)

private lemma contDiffAt_oneFoldWaveU_zero_one_origin (hΘ0 : waveTheta 1 1 0 1 0 0 0 ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry3 (oneFoldWaveU (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1)) (0, 0, 0) := by
  have heq : uncurry3 (oneFoldWaveU (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1) = fun p ↦
      0 - 3 * 1 * uncurry3 (waveTheta1 1 1 0 1) p / (uncurry3 (waveTheta 1 1 0 1) p) ^ 2 := rfl
  rw [heq]
  exact contDiffAt_const.sub
    ((contDiffAt_const.mul (contDiff_waveTheta1 1 1 0 1).contDiffAt).div
      (((contDiff_waveTheta 1 1 0 1).pow 2).contDiffAt) (pow_ne_zero 2 hΘ0))

private lemma partialT_printedDeltaU_origin : partialT printedDeltaU 0 0 0 = 171 / 2 := by
  have heq : (fun t' ↦ printedDeltaU 0 0 t') = fun t' ↦
      (-3 * Real.exp (-(1 / 2 : ℝ) * t') * (Real.cos (7 * t') - Real.sin (7 * t'))) /
        (Real.exp ((7 / 2 : ℝ) * t') + Real.exp (-4 * t') * Real.sin (7 * t')) ^ 2 := by
    ext t'
    simp only [printedDeltaU, waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    have ha : (-2 * 1 ^ 3 * 0 - 4 * 1 ^ 3 * t') +
        (1 ^ 3 * 0 + (2 * 1 ^ 3 + 3 / 2 * 1 ^ 2) * t') = -(1 / 2 : ℝ) * t' := by ring
    have hb : 1 * 0 + 2 * 1 ^ 3 * 0 + (4 * 1 ^ 3 + 3 * 1 ^ 2) * t' = 7 * t' := by ring
    have hc : 1 ^ 3 * 0 + (2 * 1 ^ 3 + 3 / 2 * 1 ^ 2) * t' = (7 / 2 : ℝ) * t' := by ring
    have hd : -2 * 1 ^ 3 * 0 - 4 * 1 ^ 3 * t' = -4 * t' := by ring
    rw [ha, hb, hc, hd]; ring
  have hd_lin (c : ℝ) : HasDerivAt (fun t' : ℝ ↦ c * t') c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have hnum : HasDerivAt
      (fun t' ↦ -3 * Real.exp (-(1 / 2 : ℝ) * t') * (Real.cos (7 * t') - Real.sin (7 * t')))
      (45 / 2 : ℝ) 0 := by
    have hd := (((hd_lin (-(1 / 2 : ℝ))).exp).const_mul (-3)).fun_mul
      ((hd_lin 7).cos.fun_sub (hd_lin 7).sin)
    exact hd.congr_deriv (by norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero])
  have hden0 : HasDerivAt
      (fun t' ↦ Real.exp ((7 / 2 : ℝ) * t') + Real.exp (-4 * t') * Real.sin (7 * t'))
      (21 / 2 : ℝ) 0 := by
    have hd := (hd_lin (7 / 2 : ℝ)).exp.fun_add ((hd_lin (-4)).exp.fun_mul (hd_lin 7).sin)
    exact hd.congr_deriv (by norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero])
  have hden : HasDerivAt
      (fun t' ↦ (Real.exp ((7 / 2 : ℝ) * t') + Real.exp (-4 * t') * Real.sin (7 * t')) ^ 2)
      21 0 := by
    exact (hden0.fun_pow 2).congr_deriv
      (by norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero])
  have hden_ne :
      (Real.exp ((7 / 2 : ℝ) * 0) + Real.exp (-4 * 0) * Real.sin (7 * 0)) ^ 2 ≠ 0 := by
    norm_num [Real.exp_zero, Real.sin_zero]
  rw [partialT_apply, heq, (hnum.fun_div hden hden_ne).deriv]
  norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]

private lemma partialY_printedDeltaU_origin : partialY printedDeltaU 0 0 0 = 27 := by
  have heq : (fun y' ↦ printedDeltaU 0 y' 0) = fun y' ↦
      (-3 * Real.exp (-1 * y') * (Real.cos (2 * y') - Real.sin (2 * y'))) /
        (Real.exp (1 * y') + Real.exp (-2 * y') * Real.sin (2 * y')) ^ 2 := by
    ext y'
    simp only [printedDeltaU, waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    have ha : (-2 * 1 ^ 3 * y' - 4 * 1 ^ 3 * 0) +
        (1 ^ 3 * y' + (2 * 1 ^ 3 + 3 / 2 * 1 ^ 2) * 0) = -1 * y' := by ring
    have hb : 1 * 0 + 2 * 1 ^ 3 * y' + (4 * 1 ^ 3 + 3 * 1 ^ 2) * 0 = 2 * y' := by ring
    have hc : 1 ^ 3 * y' + (2 * 1 ^ 3 + 3 / 2 * 1 ^ 2) * 0 = 1 * y' := by ring
    have hd : -2 * 1 ^ 3 * y' - 4 * 1 ^ 3 * 0 = -2 * y' := by ring
    rw [ha, hb, hc, hd]; ring
  have hd_lin (c : ℝ) : HasDerivAt (fun y' : ℝ ↦ c * y') c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have hnum : HasDerivAt
      (fun y' ↦ -3 * Real.exp (-1 * y') * (Real.cos (2 * y') - Real.sin (2 * y'))) 9 0 := by
    have hd := (((hd_lin (-1)).exp).const_mul (-3)).fun_mul
      ((hd_lin 2).cos.fun_sub (hd_lin 2).sin)
    exact hd.congr_deriv (by norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero])
  have hden0 : HasDerivAt
      (fun y' ↦ Real.exp (1 * y') + Real.exp (-2 * y') * Real.sin (2 * y')) 3 0 := by
    have hd := (hd_lin 1).exp.fun_add ((hd_lin (-2)).exp.fun_mul (hd_lin 2).sin)
    exact hd.congr_deriv (by norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero])
  have hden : HasDerivAt
      (fun y' ↦ (Real.exp (1 * y') + Real.exp (-2 * y') * Real.sin (2 * y')) ^ 2) 6 0 := by
    exact (hden0.fun_pow 2).congr_deriv
      (by norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero])
  have hden_ne : (Real.exp (1 * 0) + Real.exp (-2 * 0) * Real.sin (2 * 0)) ^ 2 ≠ 0 := by
    norm_num [Real.exp_zero, Real.sin_zero]
  rw [partialY_apply, heq, (hnum.fun_div hden hden_ne).deriv]
  norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]

private lemma partialX_two_printedDeltaU_origin :
    partialX (partialX printedDeltaU) 0 0 0 = -27 := by
  have hslice : ∀ x', printedDeltaU x' 0 0 =
      (-3 * (Real.cos x' - Real.sin x')) / (1 + Real.sin x') ^ 2 := by
    intro x'
    simp only [printedDeltaU, waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero]
  have hcont : ContinuousAt (fun x' : ℝ ↦ 1 + Real.sin x') 0 :=
    continuousAt_const.add Real.continuous_sin.continuousAt
  have hne0 : (1 : ℝ) + Real.sin 0 ≠ 0 := by norm_num [Real.sin_zero]
  have hev1 : (fun x' ↦ partialX printedDeltaU x' 0 0) =ᶠ[𝓝 0] fun x' ↦
      (3 * ((Real.sin x' + Real.cos x') * (1 + Real.sin x') +
        2 * (Real.cos x' - Real.sin x') * Real.cos x')) / (1 + Real.sin x') ^ 3 := by
    filter_upwards [hcont.tendsto.eventually_ne hne0] with x' hx'
    rw [partialX_apply, funext hslice]
    have hnum1 : HasDerivAt (fun z ↦ -3 * (Real.cos z - Real.sin z))
        (3 * (Real.sin x' + Real.cos x')) x' := by
      exact (((Real.hasDerivAt_cos x').fun_sub (Real.hasDerivAt_sin x')).const_mul (-3)).congr_deriv
        (by ring)
    have hden1 : HasDerivAt (fun z ↦ (1 + Real.sin z) ^ 2)
        (2 * (1 + Real.sin x') * Real.cos x') x' := by
      exact (((hasDerivAt_const x' (1 : ℝ)).fun_add (Real.hasDerivAt_sin x')).fun_pow 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    rw [(hnum1.fun_div hden1 (pow_ne_zero 2 hx')).deriv]
    field_simp [hx']; ring
  have hnum2 : HasDerivAt
      (fun x' ↦ 3 * ((Real.sin x' + Real.cos x') * (1 + Real.sin x') +
        2 * (Real.cos x' - Real.sin x') * Real.cos x')) 0 0 := by
    have hd := (((Real.hasDerivAt_sin 0).fun_add (Real.hasDerivAt_cos 0)).fun_mul
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (Real.hasDerivAt_sin 0))).fun_add
      ((((Real.hasDerivAt_cos 0).fun_sub (Real.hasDerivAt_sin 0)).const_mul 2).fun_mul
        (Real.hasDerivAt_cos 0))
    exact (hd.const_mul 3).congr_deriv (by norm_num [Real.sin_zero, Real.cos_zero])
  have hden2 : HasDerivAt (fun x' ↦ (1 + Real.sin x') ^ 3) 3 0 := by
    exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      (Real.hasDerivAt_sin 0)).fun_pow 3).congr_deriv
      (by norm_num [Real.sin_zero, Real.cos_zero])
  rw [partialX_apply, hev1.deriv_eq, (hnum2.fun_div hden2 (pow_ne_zero 3 hne0)).deriv]
  norm_num [Real.sin_zero, Real.cos_zero]

/-- **Erratum counterexample for the verbatim printed `Θ₁` envelope**: with `H ≡ 0`, `Λ ≡ 1`,
`(c₁, c₂, c₃, k) = (1, 1, 0, 1)` at `(x, y, t) = (0, 0, 0)`, all standing seed DFCB, Lax pair,
and nonvanishing assumptions hold, yet `oneFoldWaveUPrinted` evaluates to `-6` whereas
`oneFoldDarbouxU` evaluates to `-3`, and `(oneFoldWaveUPrinted, oneFoldWaveV)` fails to solve the
DFCB system at `(0, 0, 0)` (having first DFCB residual `-9 ≠ 0`). -/
theorem oneFoldWaveUPrinted_counterexample :
    IsDfcbSolution (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) ∧
      IsLaxPairSolution (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (seedWaveEigen 1 1 0 1) ∧
      seedWaveEigen 1 1 0 1 0 0 0 = 1 ∧
      waveTheta 1 1 0 1 0 0 0 = 1 ∧
      oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1 0 0 0 = -6 ∧
      oneFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0) (seedWaveEigen 1 1 0 1) 0 0 0 = -3 ∧
      oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1 0 0 0 ≠
        oneFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0) (seedWaveEigen 1 1 0 1) 0 0 0 ∧
      ¬ IsDfcbSolutionAt (fun _ ↦ 0) (fun _ ↦ 1)
          (oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1)
          (oneFoldWaveV (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1) 0 0 0 := by
  have hΘ1 : waveTheta 1 1 0 1 0 0 0 = 1 := by
    simp only [waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have hΘ0 : waveTheta 1 1 0 1 0 0 0 ≠ 0 := by rw [hΘ1]; exact one_ne_zero
  have hψ1 : seedWaveEigen 1 1 0 1 0 0 0 = 1 := by
    rw [seedWaveEigen_eq_exp_mul_waveTheta, hΘ1]; norm_num [Real.exp_zero]
  have hu_prt : oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1 0 0 0 = -6 := by
    rw [oneFoldWaveUPrinted_apply, hΘ1, waveTheta1Printed_apply]
    simp only [auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.cos_zero]
  have hu_darb :
      oneFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0) (seedWaveEigen 1 1 0 1) 0 0 0 = -3 := by
    rw [← oneFoldWaveU_eq_oneFoldDarbouxU (H := fun _ ↦ 0) hΘ0, oneFoldWaveU_apply, hΘ1,
      waveTheta1_apply]
    simp only [auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  refine ⟨isDfcbSolution_seed (fun _ ↦ one_ne_zero) (differentiable_const 0)
      (differentiable_const 1),
    isLaxPairSolution_seedWaveEigen (fun _ ↦ one_ne_zero),
    hψ1, hΘ1, hu_prt, hu_darb, by rw [hu_prt, hu_darb]; norm_num, ?_⟩
  intro hsol
  let u₀ := oneFoldWaveU (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1
  let v₀ := oneFoldWaveV (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1
  have hu₀_cd := contDiffAt_oneFoldWaveU_zero_one_origin hΘ0
  have hδ_cd := contDiffAt_printedDeltaU_origin hΘ0
  have hsol_rep := isDfcbSolutionAt_oneFoldWave (H := fun _ ↦ 0) (Λ := fun _ ↦ 1)
    one_ne_zero (differentiableAt_const 0) (differentiableAt_const 1) hΘ0
  have hres_rep : dfcbEq1Residual (fun _ ↦ 0) (fun _ ↦ 1) u₀ v₀ 0 0 0 = 0 :=
    hsol_rep.2.2.2.2.2.2.2.2.2.1
  have hadd_fn : oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1 =
      fun x y t ↦ u₀ x y t + printedDeltaU x y t := by
    ext x y t; exact oneFoldWaveUPrinted_eq_add_delta x y t
  have hpt : partialT (oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1) 0 0 0 =
      partialT u₀ 0 0 0 + partialT printedDeltaU 0 0 0 := by
    rw [hadd_fn, partialT_apply,
      deriv_fun_add (differentiableAt_sliceT hu₀_cd) (differentiableAt_sliceT hδ_cd),
      ← partialT_apply, ← partialT_apply]
  have hpy : partialY (oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1) 0 0 0 =
      partialY u₀ 0 0 0 + partialY printedDeltaU 0 0 0 := by
    rw [hadd_fn, partialY_apply,
      deriv_fun_add (differentiableAt_sliceY hu₀_cd) (differentiableAt_sliceY hδ_cd),
      ← partialY_apply, ← partialY_apply]
  have hpxx : partialX (partialX (oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1)) 0 0 0 =
      partialX (partialX u₀) 0 0 0 + partialX (partialX printedDeltaU) 0 0 0 := by
    have hev1 : (fun x' ↦ partialX (oneFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 1 0 1) x' 0 0)
        =ᶠ[𝓝 0] fun x' ↦ partialX u₀ x' 0 0 + partialX printedDeltaU x' 0 0 := by
      filter_upwards [((contDiffAt_sliceX hu₀_cd).of_le (m := 1) (by simp)).eventually (by simp),
        ((contDiffAt_sliceX hδ_cd).of_le (m := 1) (by simp)).eventually (by simp)] with x' hx₀ hxδ
      rw [hadd_fn, partialX_apply,
        deriv_fun_add (hx₀.differentiableAt one_ne_zero) (hxδ.differentiableAt one_ne_zero),
        ← partialX_apply, ← partialX_apply]
    rw [partialX_apply, hev1.deriv_eq,
      deriv_fun_add (differentiableAt_sliceX (contDiffAt_partialX hu₀_cd))
        (differentiableAt_sliceX (contDiffAt_partialX hδ_cd)),
      ← partialX_apply, ← partialX_apply]
  have hres_prt := hsol.2.2.2.2.2.2.2.2.2.1
  rw [dfcbEq1Residual_apply, hpt, hpy, hpxx, partialT_printedDeltaU_origin,
    partialY_printedDeltaU_origin, partialX_two_printedDeltaU_origin] at hres_prt
  rw [dfcbEq1Residual_apply] at hres_rep
  simp only [coeffS_apply, coeffT_apply, deriv_const, zero_div, zero_mul, sub_zero]
    at hres_prt hres_rep
  have hfalse : (-9 : ℝ) = 0 := by linear_combination hres_prt - hres_rep
  norm_num at hfalse

end PrintedTheta1Counterexample

end Papers.arxiv_2601_13634
