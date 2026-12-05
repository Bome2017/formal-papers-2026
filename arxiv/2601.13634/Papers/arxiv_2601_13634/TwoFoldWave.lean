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

public import Papers.arxiv_2601_13634.NFoldDarboux
public import Papers.arxiv_2601_13634.OneFoldWave

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Two-Fold Darboux Wave Solutions of the (2+1)-Dimensional DFCB System

This module formalizes Section 4.2 of `arXiv:2601.13634v1`: the closed-form envelope functions
`Θ₃, Θ₄, Θ₅, Θ₆, Γ` and two-fold Darboux wave fields `(u[2], v[2])` generated from a pair of
three-wave seed eigenfunctions `(ψ₁, ψ₂)` over `u = v = H(t)`, their exact agreement with the
two-fold Wronskian Darboux transformation `nFoldDarbouxU` / `nFoldDarbouxV`, pointwise and global
classical DFCB solution theorems, a non-degenerate benchmark witness, and concrete disproof
witnesses for the three typographical errors in the printed `Θ₄`, `Θ₆`, and `v[2]`/`Γ` formulas.

## Main declarations

- `Papers.arxiv_2601_13634.twoFoldTheta6`, `Papers.arxiv_2601_13634.twoFoldTheta5`,
  `Papers.arxiv_2601_13634.twoFoldTheta4`, `Papers.arxiv_2601_13634.twoFoldTheta3`,
  `Papers.arxiv_2601_13634.twoFoldGamma`, `Papers.arxiv_2601_13634.twoFoldWaveU`,
  `Papers.arxiv_2601_13634.twoFoldWaveV`: repaired closed-form two-fold wave envelopes and
  dressed potentials `(u[2], v[2])`.
- `Papers.arxiv_2601_13634.twoFoldTheta6Printed`,
  `Papers.arxiv_2601_13634.twoFoldTheta4Printed`,
  `Papers.arxiv_2601_13634.twoFoldGammaPrinted`, `Papers.arxiv_2601_13634.twoFoldWaveUPrinted`,
  `Papers.arxiv_2601_13634.twoFoldWaveVPrinted`: verbatim printed formulas from Section 4.2.
- `Papers.arxiv_2601_13634.spatialWronskian_twoFoldSeed`,
  `Papers.arxiv_2601_13634.partialX_two_logField_wronskian_twoFoldSeed`,
  `Papers.arxiv_2601_13634.partialX_three_logField_wronskian_twoFoldSeed`,
  `Papers.arxiv_2601_13634.twoFoldWaveU_eq_nFoldDarbouxU`,
  `Papers.arxiv_2601_13634.twoFoldWaveV_eq_nFoldDarbouxV`,
  `Papers.arxiv_2601_13634.isDfcbSolutionAt_twoFoldWave`,
  `Papers.arxiv_2601_13634.isDfcbSolution_twoFoldWave`,
  `Papers.arxiv_2601_13634.twoFoldWave_witness`: Wronskian factorization, logarithmic-derivative
  identities, agreement with `N = 2` Darboux dressing, classical DFCB solution theorems, and a
  non-degenerate time-dependent witness.
- `Papers.arxiv_2601_13634.twoFoldWave_printed_counterexamples`: concrete counterexamples under
  all standing assumptions falsifying the verbatim printed `Θ₄`, `Θ₆`, and `v[2]`/`Γ` expressions.

## Source correspondence

- `Damping_FC_Burger..tex`, Section 4.2 (`\label{2S}`, lines
  299–348): `twoFoldTheta6`, `twoFoldTheta5`, `twoFoldTheta4`, `twoFoldTheta3`, `twoFoldGamma`,
  `twoFoldWaveU`, `twoFoldWaveV`, `twoFoldWaveU_eq_nFoldDarbouxU`, `twoFoldWaveV_eq_nFoldDarbouxV`,
  `isDfcbSolutionAt_twoFoldWave`, `isDfcbSolution_twoFoldWave`.

## Formalization Notes

- In `arXiv:2601.13634v1`, Section 4.2 (lines 318, 324, 339, 343):
  1. Line 343 (`Θ₆`): the final trigonometric factor prints `\cos\xi_3` and `\sin\xi_3` instead
     of `\cos\delta_3` and `\sin\delta_3` (`twoFoldTheta6` vs. `twoFoldTheta6Printed`).
  2. Line 339 (`Θ₄`): the final term inside the square prints `+2 p_3 e^{r_2} (\cos\delta_3 -
     \sin\delta_3)` with an extraneous factor of `2`, so `Θ₄^{\mathrm{printed}} \ne Θ_6^2`
     whenever `p_3 \ne 0` and `\cos\delta_3 \ne \sin\delta_3` (`twoFoldTheta4` vs.
     `twoFoldTheta4Printed`).
  3. Lines 318 & 324 (`v[2]` and `Γ`): the denominator of `v[2]` contains an extraneous factor
     `Θ_3`, while `Γ` omits the factor `k_1` from `\partial_x \log \psi_1 = k_1 Θ_7 / Θ`, omits the
     factor `1/2` on `Θ_2`, and distributes `Θ_3` inconsistently across terms (`twoFoldGamma` /
     `twoFoldWaveV` vs. `twoFoldGammaPrinted` / `twoFoldWaveVPrinted`).
  All three discrepancies are proved in `twoFoldWave_printed_counterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2601_13634

open Filter
open scoped ContDiff Topology

/-! ### Closed-Form Two-Fold Wave Envelopes and Dressed Potentials -/

section TwoFoldWaveDefs

/-- Wronskian envelope `Θ₆ = k₂ Θ^{(1)} Θ₇^{(2)} - k₁ Θ₇^{(1)} Θ^{(2)}` satisfying
`W(ψ₁, ψ₂) = e^{(k₁ + k₂) x} Θ₆`. -/
noncomputable def twoFoldTheta6 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  -k₁ * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t +
    k₂ * waveTheta c₁ c₂ c₃ k₁ x y t * waveTheta7 p₁ p₂ p₃ k₂ x y t

theorem twoFoldTheta6_def (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x y t ↦
      -k₁ * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t +
        k₂ * waveTheta c₁ c₂ c₃ k₁ x y t * waveTheta7 p₁ p₂ p₃ k₂ x y t := rfl

@[simp, grind =]
theorem twoFoldTheta6_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      -k₁ * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t +
        k₂ * waveTheta c₁ c₂ c₃ k₁ x y t * waveTheta7 p₁ p₂ p₃ k₂ x y t := rfl

/-- First-derivative Wronskian envelope
`Θ₅ = -k₁² waveAux2^{(1)} Θ^{(2)} + k₂² Θ^{(1)} waveAux2^{(2)}` satisfying
`∂_x W(ψ₁, ψ₂) = e^{(k₁ + k₂) x} Θ₅`. -/
noncomputable def twoFoldTheta5 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  -k₁ ^ 2 * waveAux2 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t +
    k₂ ^ 2 * waveTheta c₁ c₂ c₃ k₁ x y t * waveAux2 p₁ p₂ p₃ k₂ x y t

theorem twoFoldTheta5_def (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x y t ↦
      -k₁ ^ 2 * waveAux2 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t +
        k₂ ^ 2 * waveTheta c₁ c₂ c₃ k₁ x y t * waveAux2 p₁ p₂ p₃ k₂ x y t := rfl

@[simp, grind =]
theorem twoFoldTheta5_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      -k₁ ^ 2 * waveAux2 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t +
        k₂ ^ 2 * waveTheta c₁ c₂ c₃ k₁ x y t * waveAux2 p₁ p₂ p₃ k₂ x y t := rfl

/-- Second-derivative Wronskian envelope satisfying
`∂_x² W(ψ₁, ψ₂) = e^{(k₁ + k₂) x} twoFoldWxxEnv`. -/
noncomputable def twoFoldWxxEnv (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  -k₁ ^ 3 * waveAux3 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t -
    k₁ ^ 2 * k₂ * waveAux2 c₁ c₂ c₃ k₁ x y t * waveTheta7 p₁ p₂ p₃ k₂ x y t +
    k₁ * k₂ ^ 2 * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveAux2 p₁ p₂ p₃ k₂ x y t +
    k₂ ^ 3 * waveTheta c₁ c₂ c₃ k₁ x y t * waveAux3 p₁ p₂ p₃ k₂ x y t

theorem twoFoldWxxEnv_def (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x y t ↦
      -k₁ ^ 3 * waveAux3 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t -
        k₁ ^ 2 * k₂ * waveAux2 c₁ c₂ c₃ k₁ x y t * waveTheta7 p₁ p₂ p₃ k₂ x y t +
        k₁ * k₂ ^ 2 * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveAux2 p₁ p₂ p₃ k₂ x y t +
        k₂ ^ 3 * waveTheta c₁ c₂ c₃ k₁ x y t * waveAux3 p₁ p₂ p₃ k₂ x y t := rfl

@[simp, grind =]
theorem twoFoldWxxEnv_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      -k₁ ^ 3 * waveAux3 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t -
        k₁ ^ 2 * k₂ * waveAux2 c₁ c₂ c₃ k₁ x y t * waveTheta7 p₁ p₂ p₃ k₂ x y t +
        k₁ * k₂ ^ 2 * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveAux2 p₁ p₂ p₃ k₂ x y t +
        k₂ ^ 3 * waveTheta c₁ c₂ c₃ k₁ x y t * waveAux3 p₁ p₂ p₃ k₂ x y t := rfl

/-- Squared Wronskian denominator envelope `Θ₄ = Θ₆²`. -/
noncomputable def twoFoldTheta4 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  (twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) ^ 2

theorem twoFoldTheta4_def (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x y t ↦
      (twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) ^ 2 := rfl

@[simp, grind =]
theorem twoFoldTheta4_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      (twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) ^ 2 := rfl

/-- Two-fold `u[2]` numerator envelope `Θ₃ = -Θ₅² + Θ₆ · twoFoldWxxEnv` satisfying
`∂_x² log W(ψ₁, ψ₂) = Θ₃ / Θ₄`. -/
noncomputable def twoFoldTheta3 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  -(twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) ^ 2 +
    twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
      twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t

theorem twoFoldTheta3_def (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x y t ↦
      -(twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) ^ 2 +
        twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := rfl

@[simp, grind =]
theorem twoFoldTheta3_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      -(twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) ^ 2 +
        twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := rfl

/-- Repaired numerator envelope `Γ` for `v[2] = H(t) + 3 Λ(t) Γ / (Θ³ Θ₄² Θ₆)`. -/
noncomputable def twoFoldGamma (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  let th := waveTheta c₁ c₂ c₃ k₁ x y t
  let th1 := waveTheta1 c₁ c₂ c₃ k₁ x y t
  let th2 := waveTheta2 c₁ c₂ c₃ k₁ x y t
  let th7 := waveTheta7 c₁ c₂ c₃ k₁ x y t
  let th3 := twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
  let th4 := twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
  let th5 := twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
  let th6 := twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
  let th3x := partialX (twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t
  let th4x := partialX (twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t
  th ^ 3 * th3 * th4 * th5 - k₁ * th ^ 2 * th3 * th4 * th6 * th7 +
    th * th1 * th4 ^ 2 * th5 - k₁ * th1 * th4 ^ 2 * th6 * th7 -
    (1 / 2 : ℝ) * th2 * th4 ^ 2 * th6 +
    th ^ 3 * th4 * th6 * th3x - th ^ 3 * th3 * th6 * th4x

theorem twoFoldGamma_def (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    twoFoldGamma c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x y t ↦
      let th := waveTheta c₁ c₂ c₃ k₁ x y t
      let th1 := waveTheta1 c₁ c₂ c₃ k₁ x y t
      let th2 := waveTheta2 c₁ c₂ c₃ k₁ x y t
      let th7 := waveTheta7 c₁ c₂ c₃ k₁ x y t
      let th3 := twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
      let th4 := twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
      let th5 := twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
      let th6 := twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
      let th3x := partialX (twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t
      let th4x := partialX (twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t
      th ^ 3 * th3 * th4 * th5 - k₁ * th ^ 2 * th3 * th4 * th6 * th7 +
        th * th1 * th4 ^ 2 * th5 - k₁ * th1 * th4 ^ 2 * th6 * th7 -
        (1 / 2 : ℝ) * th2 * th4 ^ 2 * th6 +
        th ^ 3 * th4 * th6 * th3x - th ^ 3 * th3 * th6 * th4x := rfl

@[simp, grind =]
theorem twoFoldGamma_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldGamma c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t -
        k₁ * waveTheta c₁ c₂ c₃ k₁ x y t ^ 2 * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t * waveTheta7 c₁ c₂ c₃ k₁ x y t +
        waveTheta c₁ c₂ c₃ k₁ x y t * waveTheta1 c₁ c₂ c₃ k₁ x y t *
          twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t -
        k₁ * waveTheta1 c₁ c₂ c₃ k₁ x y t *
          twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t * waveTheta7 c₁ c₂ c₃ k₁ x y t -
        (1 / 2 : ℝ) * waveTheta2 c₁ c₂ c₃ k₁ x y t *
          twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t +
        waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 * twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          partialX (twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t -
        waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          partialX (twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t := rfl

/-- Closed-form two-fold wave potential `u[2] = H(t) + 3 Λ(t) Θ₃ / Θ₄`. -/
noncomputable def twoFoldWaveU (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  H t + 3 * Λ t * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
    twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t

theorem twoFoldWaveU_def (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    twoFoldWaveU H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x y t ↦
      H t + 3 * Λ t * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
        twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := rfl

@[simp, grind =]
theorem twoFoldWaveU_apply (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldWaveU H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      H t + 3 * Λ t * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
        twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := rfl

/-- Closed-form two-fold wave potential `v[2] = H(t) + 3 Λ(t) Γ / (Θ³ Θ₄² Θ₆)`. -/
noncomputable def twoFoldWaveV (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  H t + 3 * Λ t * twoFoldGamma c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
    (waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 *
      twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
      twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t)

theorem twoFoldWaveV_def (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    twoFoldWaveV H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x y t ↦
      H t + 3 * Λ t * twoFoldGamma c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
        (waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 *
          twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) := rfl

@[simp, grind =]
theorem twoFoldWaveV_apply (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldWaveV H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      H t + 3 * Λ t * twoFoldGamma c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
        (waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 *
          twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) := rfl

/-- Verbatim printed `Θ₆` from Section 4.2 (line 343), which prints `\cos\xi_3` and `\sin\xi_3`
instead of `\cos\delta_3` and `\sin\delta_3` in the last factor. -/
noncomputable def twoFoldTheta6Printed (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  -k₁ * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t +
    k₂ * waveTheta c₁ c₂ c₃ k₁ x y t *
      (p₁ * Real.exp (auxD1 k₂ y t) +
        (p₂ + p₃) * Real.exp (auxD2 k₂ y t) * Real.cos (phaseXi3 k₁ x y t) +
        (p₂ - p₃) * Real.exp (auxD2 k₂ y t) * Real.sin (phaseXi3 k₁ x y t))

@[simp, grind =]
theorem twoFoldTheta6Printed_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      -k₁ * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t +
        k₂ * waveTheta c₁ c₂ c₃ k₁ x y t *
          (p₁ * Real.exp (auxD1 k₂ y t) +
            (p₂ + p₃) * Real.exp (auxD2 k₂ y t) * Real.cos (phaseXi3 k₁ x y t) +
            (p₂ - p₃) * Real.exp (auxD2 k₂ y t) * Real.sin (phaseXi3 k₁ x y t)) := rfl

/-- Verbatim printed `Θ₄` from Section 4.2 (line 339), which includes an extraneous factor `2` in
`+2 p_3 e^{r_2} (\cos\delta_3 - \sin\delta_3)`. -/
noncomputable def twoFoldTheta4Printed (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  (k₁ * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t -
    k₂ * waveTheta c₁ c₂ c₃ k₁ x y t *
      (p₁ * Real.exp (auxD1 k₂ y t) +
        p₂ * Real.exp (auxD2 k₂ y t) *
          (Real.cos (phaseXi3 k₂ x y t) + Real.sin (phaseXi3 k₂ x y t)) +
        2 * p₃ * Real.exp (auxD2 k₂ y t) *
          (Real.cos (phaseXi3 k₂ x y t) - Real.sin (phaseXi3 k₂ x y t)))) ^ 2

@[simp, grind =]
theorem twoFoldTheta4Printed_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      (k₁ * waveTheta7 c₁ c₂ c₃ k₁ x y t * waveTheta p₁ p₂ p₃ k₂ x y t -
        k₂ * waveTheta c₁ c₂ c₃ k₁ x y t *
          (p₁ * Real.exp (auxD1 k₂ y t) +
            p₂ * Real.exp (auxD2 k₂ y t) *
              (Real.cos (phaseXi3 k₂ x y t) + Real.sin (phaseXi3 k₂ x y t)) +
            2 * p₃ * Real.exp (auxD2 k₂ y t) *
              (Real.cos (phaseXi3 k₂ x y t) - Real.sin (phaseXi3 k₂ x y t)))) ^ 2 := rfl

/-- Verbatim printed `Γ` from Section 4.2 (line 324). -/
noncomputable def twoFoldGammaPrinted (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  let th := waveTheta c₁ c₂ c₃ k₁ x y t
  let th1 := waveTheta1 c₁ c₂ c₃ k₁ x y t
  let th2 := waveTheta2 c₁ c₂ c₃ k₁ x y t
  let th7 := waveTheta7 c₁ c₂ c₃ k₁ x y t
  let th3 := twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
  let th4 := twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
  let th5 := twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
  let th6 := twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t
  let th3x := partialX (twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t
  let th4x := partialX (twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t
  th * th3 ^ 2 * th4 * th5 - th ^ 2 * th3 ^ 2 * th4 * th6 * th7 +
    th * th1 * th3 * th4 * th4 ^ 2 * th5 - th1 * th3 * th4 ^ 2 * th6 * th7 -
    th ^ 3 * th2 * th4 ^ 2 * th6 +
    th ^ 3 * th3 * th4 * th6 * th3x - th ^ 3 * th3 ^ 2 * th6 * th4x

@[simp, grind =]
theorem twoFoldGammaPrinted_apply (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldGammaPrinted c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      waveTheta c₁ c₂ c₃ k₁ x y t * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t -
        waveTheta c₁ c₂ c₃ k₁ x y t ^ 2 * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t * waveTheta7 c₁ c₂ c₃ k₁ x y t +
        waveTheta c₁ c₂ c₃ k₁ x y t * waveTheta1 c₁ c₂ c₃ k₁ x y t *
          twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t -
        waveTheta1 c₁ c₂ c₃ k₁ x y t * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t * waveTheta7 c₁ c₂ c₃ k₁ x y t -
        waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 * waveTheta2 c₁ c₂ c₃ k₁ x y t *
          twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t +
        waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          partialX (twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t -
        waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          partialX (twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t := rfl

/-- Verbatim printed `u[2] = H(t) + 3 Λ(t) Θ₃ / Θ₄^{\mathrm{printed}}` from line 317. -/
noncomputable def twoFoldWaveUPrinted (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  H t + 3 * Λ t * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
    twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t

@[simp, grind =]
theorem twoFoldWaveUPrinted_apply (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldWaveUPrinted H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      H t + 3 * Λ t * twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
        twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := rfl

/-- Verbatim printed `v[2] = H(t) + 3 Λ(t) Γ^{\mathrm{printed}} /
(Θ³ Θ₃ (Θ₄^{\mathrm{printed}})² Θ₆^{\mathrm{printed}})` from line 318. -/
noncomputable def twoFoldWaveVPrinted (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) : ℝ :=
  H t + 3 * Λ t * twoFoldGammaPrinted c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
    (waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 *
      twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
      twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
      twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t)

@[simp, grind =]
theorem twoFoldWaveVPrinted_apply (H Λ : ℝ → ℝ) (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    twoFoldWaveVPrinted H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      H t + 3 * Λ t * twoFoldGammaPrinted c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
        (waveTheta c₁ c₂ c₃ k₁ x y t ^ 3 *
          twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          twoFoldTheta4Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 *
          twoFoldTheta6Printed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) := rfl

end TwoFoldWaveDefs

/-! ### Smoothness, Wronskian Factorization, and Logarithmic Derivatives -/

section TwoFoldWaveCalculus

/-- Global `C^∞` smoothness of `twoFoldTheta6` on `ℝ³`. -/
theorem contDiff_twoFoldTheta6 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂)) := by
  have heq : uncurry3 (twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) = fun p ↦
      -k₁ * uncurry3 (waveTheta7 c₁ c₂ c₃ k₁) p * uncurry3 (waveTheta p₁ p₂ p₃ k₂) p +
        k₂ * uncurry3 (waveTheta c₁ c₂ c₃ k₁) p * uncurry3 (waveTheta7 p₁ p₂ p₃ k₂) p := rfl
  rw [heq]
  exact ((contDiff_const.mul (contDiff_waveTheta7 c₁ c₂ c₃ k₁)).mul
      (contDiff_waveTheta p₁ p₂ p₃ k₂)).add
    ((contDiff_const.mul (contDiff_waveTheta c₁ c₂ c₃ k₁)).mul
      (contDiff_waveTheta7 p₁ p₂ p₃ k₂))

/-- Global `C^∞` smoothness of `twoFoldTheta5` on `ℝ³`. -/
theorem contDiff_twoFoldTheta5 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂)) := by
  have heq : uncurry3 (twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) = fun p ↦
      -k₁ ^ 2 * uncurry3 (waveAux2 c₁ c₂ c₃ k₁) p * uncurry3 (waveTheta p₁ p₂ p₃ k₂) p +
        k₂ ^ 2 * uncurry3 (waveTheta c₁ c₂ c₃ k₁) p * uncurry3 (waveAux2 p₁ p₂ p₃ k₂) p := rfl
  rw [heq]
  exact ((contDiff_const.mul (contDiff_waveAux2 c₁ c₂ c₃ k₁)).mul
      (contDiff_waveTheta p₁ p₂ p₃ k₂)).add
    ((contDiff_const.mul (contDiff_waveTheta c₁ c₂ c₃ k₁)).mul
      (contDiff_waveAux2 p₁ p₂ p₃ k₂))

/-- Global `C^∞` smoothness of `twoFoldWxxEnv` on `ℝ³`. -/
theorem contDiff_twoFoldWxxEnv (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂)) := by
  have heq : uncurry3 (twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) = fun p ↦
      -k₁ ^ 3 * uncurry3 (waveAux3 c₁ c₂ c₃ k₁) p * uncurry3 (waveTheta p₁ p₂ p₃ k₂) p -
        k₁ ^ 2 * k₂ * uncurry3 (waveAux2 c₁ c₂ c₃ k₁) p * uncurry3 (waveTheta7 p₁ p₂ p₃ k₂) p +
        k₁ * k₂ ^ 2 * uncurry3 (waveTheta7 c₁ c₂ c₃ k₁) p * uncurry3 (waveAux2 p₁ p₂ p₃ k₂) p +
        k₂ ^ 3 * uncurry3 (waveTheta c₁ c₂ c₃ k₁) p * uncurry3 (waveAux3 p₁ p₂ p₃ k₂) p := rfl
  rw [heq]
  exact ((((contDiff_const.mul (contDiff_waveAux3 c₁ c₂ c₃ k₁)).mul
        (contDiff_waveTheta p₁ p₂ p₃ k₂)).sub
      ((contDiff_const.mul (contDiff_waveAux2 c₁ c₂ c₃ k₁)).mul
        (contDiff_waveTheta7 p₁ p₂ p₃ k₂))).add
    ((contDiff_const.mul (contDiff_waveTheta7 c₁ c₂ c₃ k₁)).mul
      (contDiff_waveAux2 p₁ p₂ p₃ k₂))).add
    ((contDiff_const.mul (contDiff_waveTheta c₁ c₂ c₃ k₁)).mul
      (contDiff_waveAux3 p₁ p₂ p₃ k₂))

/-- Global `C^∞` smoothness of `twoFoldTheta4` on `ℝ³`. -/
theorem contDiff_twoFoldTheta4 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂)) :=
  (contDiff_twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).pow 2

/-- Global `C^∞` smoothness of `twoFoldTheta3` on `ℝ³`. -/
theorem contDiff_twoFoldTheta3 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ) :
    ContDiff ℝ ∞ (uncurry3 (twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂)) :=
  ((contDiff_twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).pow 2).neg.add
    ((contDiff_twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).mul
      (contDiff_twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂))

/-- Spatial Wronskian factorization `W(ψ₁, ψ₂)(x, y, t) = e^{(k₁ + k₂) x} Θ₆(x, y, t)`. -/
theorem spatialWronskian_twoFoldSeed (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    spatialWronskian
        ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂] x y t =
      Real.exp ((k₁ + k₂) * x) * twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := by
  rw [spatialWronskian_pair, seedWaveEigen_eq_exp_mul_waveTheta, seedWaveEigen_eq_exp_mul_waveTheta,
    partialX_seedWaveEigen, partialX_seedWaveEigen, twoFoldTheta6_apply, add_mul, Real.exp_add]
  ring

/-- `W(ψ₁, ψ₂)(x, y, t) ≠ 0` if and only if `Θ₆(x, y, t) ≠ 0`. -/
theorem spatialWronskian_twoFoldSeed_ne_zero_iff {c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ} :
    spatialWronskian
        ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂] x y t ≠ 0 ↔
      twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0 := by
  rw [spatialWronskian_twoFoldSeed, mul_ne_zero_iff, and_iff_right (Real.exp_ne_zero _)]

private lemma partialX_prod3 {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry3 f)) (hg : ContDiff ℝ ∞ (uncurry3 g)) (x y t : ℝ) :
    partialX (fun x' y' t' ↦ f x' y' t' * g x' y' t') x y t =
      partialX f x y t * g x y t + f x y t * partialX g x y t := by
  rw [partialX_apply]
  exact ((differentiableAt_sliceX hf.contDiffAt).hasDerivAt.fun_mul
    (differentiableAt_sliceX hg.contDiffAt).hasDerivAt).deriv

private lemma partialX_const_mul3 (c : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry3 f)) (x y t : ℝ) :
    partialX (fun x' y' t' ↦ c * f x' y' t') x y t = c * partialX f x y t := by
  rw [partialX_apply]
  exact ((differentiableAt_sliceX hf.contDiffAt).hasDerivAt.const_mul c).deriv

/-- First `x`-derivative of `twoFoldTheta6`: `∂_x Θ₆ = Θ₅ - (k₁ + k₂) Θ₆`. -/
theorem partialX_twoFoldTheta6 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    partialX (twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t =
      twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t -
        (k₁ + k₂) * twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := by
  have heq : twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x' y' t' ↦
      -k₁ * (waveTheta7 c₁ c₂ c₃ k₁ x' y' t' * waveTheta p₁ p₂ p₃ k₂ x' y' t') +
        k₂ * (waveTheta c₁ c₂ c₃ k₁ x' y' t' * waveTheta7 p₁ p₂ p₃ k₂ x' y' t') := by
    ext x' y' t'; simp only [twoFoldTheta6_apply]; ring
  have h1 : ContDiff ℝ ∞ (uncurry3 fun x' y' t' ↦
      waveTheta7 c₁ c₂ c₃ k₁ x' y' t' * waveTheta p₁ p₂ p₃ k₂ x' y' t') :=
    (contDiff_waveTheta7 c₁ c₂ c₃ k₁).mul (contDiff_waveTheta p₁ p₂ p₃ k₂)
  have h2 : ContDiff ℝ ∞ (uncurry3 fun x' y' t' ↦
      waveTheta c₁ c₂ c₃ k₁ x' y' t' * waveTheta7 p₁ p₂ p₃ k₂ x' y' t') :=
    (contDiff_waveTheta c₁ c₂ c₃ k₁).mul (contDiff_waveTheta7 p₁ p₂ p₃ k₂)
  have hd1 : DifferentiableAt ℝ
      (fun x' ↦ -k₁ * (waveTheta7 c₁ c₂ c₃ k₁ x' y t * waveTheta p₁ p₂ p₃ k₂ x' y t)) x :=
    differentiableAt_sliceX
      (f := fun x' y' t' ↦ -k₁ * (waveTheta7 c₁ c₂ c₃ k₁ x' y' t' * waveTheta p₁ p₂ p₃ k₂ x' y' t'))
      (contDiff_const.mul h1).contDiffAt
  have hd2 : DifferentiableAt ℝ
      (fun x' ↦ k₂ * (waveTheta c₁ c₂ c₃ k₁ x' y t * waveTheta7 p₁ p₂ p₃ k₂ x' y t)) x :=
    differentiableAt_sliceX
      (f := fun x' y' t' ↦ k₂ * (waveTheta c₁ c₂ c₃ k₁ x' y' t' * waveTheta7 p₁ p₂ p₃ k₂ x' y' t'))
      (contDiff_const.mul h2).contDiffAt
  rw [heq, partialX_apply, deriv_fun_add hd1 hd2]
  change partialX
      (fun x' y' t' ↦ -k₁ * (waveTheta7 c₁ c₂ c₃ k₁ x' y' t' * waveTheta p₁ p₂ p₃ k₂ x' y' t'))
      x y t +
    partialX
      (fun x' y' t' ↦ k₂ * (waveTheta c₁ c₂ c₃ k₁ x' y' t' * waveTheta7 p₁ p₂ p₃ k₂ x' y' t'))
      x y t = _
  rw [partialX_const_mul3 (-k₁) h1, partialX_const_mul3 k₂ h2,
    partialX_prod3 (contDiff_waveTheta7 c₁ c₂ c₃ k₁) (contDiff_waveTheta p₁ p₂ p₃ k₂),
    partialX_prod3 (contDiff_waveTheta c₁ c₂ c₃ k₁) (contDiff_waveTheta7 p₁ p₂ p₃ k₂),
    partialX_waveTheta7, partialX_waveTheta, partialX_waveTheta7, partialX_waveTheta,
    twoFoldTheta5_apply]
  dsimp only; ring

/-- First `x`-derivative of `twoFoldTheta5`: `∂_x Θ₅ = twoFoldWxxEnv - (k₁ + k₂) Θ₅`. -/
theorem partialX_twoFoldTheta5 (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    partialX (twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t =
      twoFoldWxxEnv c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t -
        (k₁ + k₂) * twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := by
  have heq : twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ = fun x' y' t' ↦
      -k₁ ^ 2 * (waveAux2 c₁ c₂ c₃ k₁ x' y' t' * waveTheta p₁ p₂ p₃ k₂ x' y' t') +
        k₂ ^ 2 * (waveTheta c₁ c₂ c₃ k₁ x' y' t' * waveAux2 p₁ p₂ p₃ k₂ x' y' t') := by
    ext x' y' t'; simp only [twoFoldTheta5_apply]; ring
  have h1 : ContDiff ℝ ∞ (uncurry3 fun x' y' t' ↦
      waveAux2 c₁ c₂ c₃ k₁ x' y' t' * waveTheta p₁ p₂ p₃ k₂ x' y' t') :=
    (contDiff_waveAux2 c₁ c₂ c₃ k₁).mul (contDiff_waveTheta p₁ p₂ p₃ k₂)
  have h2 : ContDiff ℝ ∞ (uncurry3 fun x' y' t' ↦
      waveTheta c₁ c₂ c₃ k₁ x' y' t' * waveAux2 p₁ p₂ p₃ k₂ x' y' t') :=
    (contDiff_waveTheta c₁ c₂ c₃ k₁).mul (contDiff_waveAux2 p₁ p₂ p₃ k₂)
  have hd1 : DifferentiableAt ℝ
      (fun x' ↦ -k₁ ^ 2 * (waveAux2 c₁ c₂ c₃ k₁ x' y t * waveTheta p₁ p₂ p₃ k₂ x' y t)) x :=
    differentiableAt_sliceX
      (f := fun x' y' t' ↦
        -k₁ ^ 2 * (waveAux2 c₁ c₂ c₃ k₁ x' y' t' * waveTheta p₁ p₂ p₃ k₂ x' y' t'))
      (contDiff_const.mul h1).contDiffAt
  have hd2 : DifferentiableAt ℝ
      (fun x' ↦ k₂ ^ 2 * (waveTheta c₁ c₂ c₃ k₁ x' y t * waveAux2 p₁ p₂ p₃ k₂ x' y t)) x :=
    differentiableAt_sliceX
      (f := fun x' y' t' ↦
        k₂ ^ 2 * (waveTheta c₁ c₂ c₃ k₁ x' y' t' * waveAux2 p₁ p₂ p₃ k₂ x' y' t'))
      (contDiff_const.mul h2).contDiffAt
  rw [heq, partialX_apply, deriv_fun_add hd1 hd2]
  change partialX
      (fun x' y' t' ↦ -k₁ ^ 2 * (waveAux2 c₁ c₂ c₃ k₁ x' y' t' * waveTheta p₁ p₂ p₃ k₂ x' y' t'))
      x y t +
    partialX
      (fun x' y' t' ↦ k₂ ^ 2 * (waveTheta c₁ c₂ c₃ k₁ x' y' t' * waveAux2 p₁ p₂ p₃ k₂ x' y' t'))
      x y t = _
  rw [partialX_const_mul3 (-k₁ ^ 2) h1, partialX_const_mul3 (k₂ ^ 2) h2,
    partialX_prod3 (contDiff_waveAux2 c₁ c₂ c₃ k₁) (contDiff_waveTheta p₁ p₂ p₃ k₂),
    partialX_prod3 (contDiff_waveTheta c₁ c₂ c₃ k₁) (contDiff_waveAux2 p₁ p₂ p₃ k₂),
    partialX_waveAux2, partialX_waveTheta, partialX_waveAux2, partialX_waveTheta,
    twoFoldWxxEnv_apply]
  dsimp only; ring

/-- First `x`-derivative of `W(ψ₁, ψ₂)`: `∂_x W(ψ₁, ψ₂) = e^{(k₁ + k₂) x} Θ₅`. -/
theorem partialX_spatialWronskian_twoFoldSeed (c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ) :
    partialX (spatialWronskian
        ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂]) x y t =
      Real.exp ((k₁ + k₂) * x) * twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := by
  have heq : (fun x' ↦ spatialWronskian
      ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂] x' y t) =
      fun x' ↦ Real.exp ((k₁ + k₂) * x') * twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t := by
    ext x'; exact spatialWronskian_twoFoldSeed c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t
  have hexp : HasDerivAt (fun x' ↦ Real.exp ((k₁ + k₂) * x'))
      (Real.exp ((k₁ + k₂) * x) * (k₁ + k₂)) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (k₁ + k₂)).exp
  have h6 : HasDerivAt (fun x' ↦ twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t)
      (partialX (twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t) x :=
    (differentiableAt_sliceX (contDiff_twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).contDiffAt).hasDerivAt
  rw [partialX_apply, heq, (hexp.fun_mul h6).deriv, partialX_twoFoldTheta6]
  ring

/-- First logarithmic `x`-derivative of `W(ψ₁, ψ₂)`: `∂_x log W = Θ₅ / Θ₆` when `Θ₆ ≠ 0`. -/
theorem partialX_logField_wronskian_twoFoldSeed {c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ}
    (hΘ₆ : twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0) :
    partialX (logField (spatialWronskian
        ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂])) x y t =
      twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
        twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := by
  have hW_ne : spatialWronskian
      ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂] x y t ≠ 0 :=
    spatialWronskian_twoFoldSeed_ne_zero_iff.mpr hΘ₆
  have hW_cd : ContDiff ℝ ∞ (uncurry3 (spatialWronskian
      ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂])) :=
    contDiff_spatialWronskian fun j ↦ by
      fin_cases j
      · exact contDiff_seedWaveEigen c₁ c₂ c₃ k₁
      · exact contDiff_seedWaveEigen p₁ p₂ p₃ k₂
  rw [partialX_logField (differentiableAt_sliceX hW_cd.contDiffAt) hW_ne,
    partialX_spatialWronskian_twoFoldSeed, spatialWronskian_twoFoldSeed,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Second logarithmic `x`-derivative of `W(ψ₁, ψ₂)`: `∂_x² log W = Θ₃ / Θ₄` when `Θ₆ ≠ 0`. -/
theorem partialX_two_logField_wronskian_twoFoldSeed {c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ}
    (hΘ₆ : twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0) :
    partialX (partialX (logField (spatialWronskian
        ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂]))) x y t =
      twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t /
        twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t := by
  have h6_cont : ContinuousAt (fun x' ↦ twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t) x :=
    (differentiableAt_sliceX
      (contDiff_twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).contDiffAt).continuousAt
  have hev : (fun x' ↦ partialX (logField (spatialWronskian
      ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂])) x' y t) =ᶠ[𝓝 x]
      fun x' ↦ twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t /
        twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t := by
    filter_upwards [h6_cont.tendsto.eventually_ne hΘ₆] with x' hx'
    exact partialX_logField_wronskian_twoFoldSeed hx'
  have hd5 : HasDerivAt (fun x' ↦ twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t)
      (partialX (twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t) x :=
    (differentiableAt_sliceX (contDiff_twoFoldTheta5 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).contDiffAt).hasDerivAt
  have hd6 : HasDerivAt (fun x' ↦ twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t)
      (partialX (twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t) x :=
    (differentiableAt_sliceX (contDiff_twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).contDiffAt).hasDerivAt
  rw [partialX_apply, hev.deriv_eq, (hd5.fun_div hd6 hΘ₆).deriv,
    partialX_twoFoldTheta5, partialX_twoFoldTheta6, twoFoldTheta3_apply, twoFoldTheta4_apply]
  congr 1; ring

/-- Third logarithmic `x`-derivative of `W(ψ₁, ψ₂)`:
`∂_x³ log W = (∂_x Θ₃ · Θ₄ - Θ₃ · ∂_x Θ₄) / Θ₄²` when `Θ₆ ≠ 0`. -/
theorem partialX_three_logField_wronskian_twoFoldSeed {c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ}
    (hΘ₆ : twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0) :
    partialX (partialX (partialX (logField (spatialWronskian
        ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂])))) x y t =
      (partialX (twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t *
          twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t -
        twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t *
          partialX (twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t) /
        (twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t) ^ 2 := by
  have h6_cont : ContinuousAt (fun x' ↦ twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t) x :=
    (differentiableAt_sliceX
      (contDiff_twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).contDiffAt).continuousAt
  have hev : (fun x' ↦ partialX (partialX (logField (spatialWronskian
      ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂]))) x' y t) =ᶠ[𝓝 x]
      fun x' ↦ twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t /
        twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t := by
    filter_upwards [h6_cont.tendsto.eventually_ne hΘ₆] with x' hx'
    exact partialX_two_logField_wronskian_twoFoldSeed hx'
  have hd3 : HasDerivAt (fun x' ↦ twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t)
      (partialX (twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t) x :=
    (differentiableAt_sliceX (contDiff_twoFoldTheta3 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).contDiffAt).hasDerivAt
  have hd4 : HasDerivAt (fun x' ↦ twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x' y t)
      (partialX (twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t) x :=
    (differentiableAt_sliceX (contDiff_twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).contDiffAt).hasDerivAt
  have h4_ne : twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0 := by
    rw [twoFoldTheta4_apply]; exact pow_ne_zero 2 hΘ₆
  rw [partialX_apply, hev.deriv_eq, (hd3.fun_div hd4 h4_ne).deriv]

end TwoFoldWaveCalculus

/-! ### Exact Agreement with Two-Fold Darboux Dressing and DFCB Solution Theorems -/

section TwoFoldWaveSolutions

/-- Exact agreement of `twoFoldWaveU` with the two-fold Wronskian Darboux transformation
`nFoldDarbouxU` over `u = H(t)` whenever `Θ₆ ≠ 0`. -/
theorem twoFoldWaveU_eq_nFoldDarbouxU {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ}
    (hΘ₆ : twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0) :
    twoFoldWaveU H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      nFoldDarbouxU Λ (fun _ _ t' ↦ H t')
        ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂] x y t := by
  rw [twoFoldWaveU_apply, nFoldDarbouxU_pair_eq,
    partialX_two_logField_wronskian_twoFoldSeed hΘ₆]
  ring

/-- Exact agreement of `twoFoldWaveV` with the two-fold Wronskian Darboux transformation
`nFoldDarbouxV` over `u = v = H(t)` whenever `Θ ≠ 0` and `Θ₆ ≠ 0`. -/
theorem twoFoldWaveV_eq_nFoldDarbouxV {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ}
    (hΘ : waveTheta c₁ c₂ c₃ k₁ x y t ≠ 0)
    (hΘ₆ : twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0) :
    twoFoldWaveV H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      nFoldDarbouxV Λ (fun _ _ t' ↦ H t') (fun _ _ t' ↦ H t')
        ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂] x y t := by
  let ψ₁ := seedWaveEigen c₁ c₂ c₃ k₁
  let ψ₂ := seedWaveEigen p₁ p₂ p₃ k₂
  let W := spatialWronskian ![ψ₁, ψ₂]
  have hW_cd : ContDiff ℝ ∞ (uncurry3 W) :=
    contDiff_spatialWronskian fun j ↦ by
      fin_cases j
      · exact contDiff_seedWaveEigen c₁ c₂ c₃ k₁
      · exact contDiff_seedWaveEigen p₁ p₂ p₃ k₂
  have hW_ne : W x y t ≠ 0 := spatialWronskian_twoFoldSeed_ne_zero_iff.mpr hΘ₆
  have hψ₁_ne : ψ₁ x y t ≠ 0 := seedWaveEigen_ne_zero_iff.mpr hΘ
  have hW_cont : ContinuousAt (fun x' ↦ W x' y t) x :=
    (differentiableAt_sliceX hW_cd.contDiffAt).continuousAt
  have hψ₁_cont : ContinuousAt (fun x' ↦ ψ₁ x' y t) x :=
    (differentiableAt_sliceX (contDiff_seedWaveEigen c₁ c₂ c₃ k₁).contDiffAt).continuousAt
  have hev_div := eventuallyEq_sliceX_logField_div hW_cont hψ₁_cont hW_ne hψ₁_ne
  have hq1 : partialX (logField fun x' y' t' ↦ W x' y' t' / ψ₁ x' y' t') x y t =
      partialX (logField W) x y t - partialX (logField ψ₁) x y t := by
    rw [partialX_apply, hev_div.deriv_eq,
      ((differentiableAt_sliceX (contDiffAt_logField hW_cd.contDiffAt hW_ne)).hasDerivAt.fun_sub
        (differentiableAt_sliceX
          (contDiffAt_logField (contDiff_seedWaveEigen c₁ c₂ c₃ k₁).contDiffAt
            hψ₁_ne)).hasDerivAt).deriv]
    rfl
  have hev_q1 :
      (fun x' ↦ partialX (logField fun x'' y' t' ↦ W x'' y' t' / ψ₁ x'' y' t') x' y t) =ᶠ[𝓝 x]
        fun x' ↦ partialX (logField W) x' y t - partialX (logField ψ₁) x' y t := by
    filter_upwards [hW_cont.tendsto.eventually_ne hW_ne,
      hψ₁_cont.tendsto.eventually_ne hψ₁_ne] with x' hWx hψx
    have hev' := eventuallyEq_sliceX_logField_div
      (differentiableAt_sliceX hW_cd.contDiffAt).continuousAt
      (differentiableAt_sliceX (contDiff_seedWaveEigen c₁ c₂ c₃ k₁).contDiffAt).continuousAt
      hWx hψx
    rw [partialX_apply, hev'.deriv_eq,
      ((differentiableAt_sliceX (contDiffAt_logField hW_cd.contDiffAt hWx)).hasDerivAt.fun_sub
        (differentiableAt_sliceX
          (contDiffAt_logField (contDiff_seedWaveEigen c₁ c₂ c₃ k₁).contDiffAt
            hψx)).hasDerivAt).deriv]
    rfl
  have hq2 : partialX (partialX (logField fun x' y' t' ↦ W x' y' t' / ψ₁ x' y' t')) x y t =
      partialX (partialX (logField W)) x y t - partialX (partialX (logField ψ₁)) x y t := by
    rw [partialX_apply, hev_q1.deriv_eq,
      ((differentiableAt_sliceX (contDiffAt_partialX
          (contDiffAt_logField hW_cd.contDiffAt hW_ne))).hasDerivAt.fun_sub
        (differentiableAt_sliceX (contDiffAt_partialX
          (contDiffAt_logField (contDiff_seedWaveEigen c₁ c₂ c₃ k₁).contDiffAt
            hψ₁_ne))).hasDerivAt).deriv]
    rfl
  rw [twoFoldWaveV_apply, nFoldDarbouxV_pair_eq]
  change _ = H t + 2 * partialX (fun _ _ t' ↦ H t') x y t +
    3 * Λ t * (partialX (logField ψ₁) x y t * partialX (partialX (logField ψ₁)) x y t +
      partialX (partialX (partialX (logField ψ₁))) x y t +
      partialX (logField fun x' y' t' ↦ W x' y' t' / ψ₁ x' y' t') x y t *
      partialX (partialX (logField fun x' y' t' ↦ W x' y' t' / ψ₁ x' y' t')) x y t +
      partialX (partialX (partialX (logField W))) x y t)
  rw [hq1, hq2, logField_seedWaveEigen_cubic_combo hΘ,
    partialX_logField_wronskian_twoFoldSeed hΘ₆, partialX_logField_seedWaveEigen hΘ,
    partialX_two_logField_wronskian_twoFoldSeed hΘ₆, partialX_two_logField_seedWaveEigen hΘ,
    partialX_three_logField_wronskian_twoFoldSeed hΘ₆]
  simp only [partialX_apply, deriv_const, mul_zero, add_zero]
  have h4_ne : twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0 := by
    rw [twoFoldTheta4_apply]; exact pow_ne_zero 2 hΘ₆
  rw [twoFoldGamma_apply]
  field_simp [hΘ, hΘ₆, h4_ne]
  have h4_def : twoFoldTheta4 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t =
      twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ^ 2 := rfl
  rw [h4_def, partialX_apply, partialX_apply]; ring

/-- **Pointwise DFCB solution theorem for the closed-form two-fold wave solution**: whenever
`Λ(t) ≠ 0`, `H` and `Λ` are differentiable at `t`, and both `Θ` and `Θ₆` are nonzero at `(x, y, t)`,
`(twoFoldWaveU, twoFoldWaveV)` satisfies `IsDfcbSolutionAt` at `(x, y, t)`. -/
theorem isDfcbSolutionAt_twoFoldWave {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t : ℝ}
    (hΛ0 : Λ t ≠ 0) (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t)
    (hΘ : waveTheta c₁ c₂ c₃ k₁ x y t ≠ 0)
    (hΘ₆ : twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0) :
    IsDfcbSolutionAt H Λ
      (twoFoldWaveU H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂)
      (twoFoldWaveV H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) x y t := by
  let ψs : Fin 2 → ℝ → ℝ → ℝ → ℝ := ![seedWaveEigen c₁ c₂ c₃ k₁, seedWaveEigen p₁ p₂ p₃ k₂]
  have hnorm0 : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ fun _ _ t' ↦ H t')) (x, y, t) := by
    have heq : uncurry3 (normPotential H Λ fun _ _ t' ↦ H t') = fun _ ↦ 0 := by
      ext p; exact normPotential_seed H Λ p.1 p.2.1 p.2.2
    rw [heq]; exact contDiffAt_const
  have hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t) := fun j ↦ by
    fin_cases j
    · exact (contDiff_seedWaveEigen c₁ c₂ c₃ k₁).contDiffAt
    · exact (contDiff_seedWaveEigen p₁ p₂ p₃ k₂).contDiffAt
  have hW : HasNonzeroPrefixWronskiansAt ψs x y t := fun r hr ↦ by
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [spatialWronskian_zero]; exact one_ne_zero
    · rw [spatialWronskian_one]
      exact seedWaveEigen_ne_zero_iff.mpr hΘ
    · have heq : prefixEigenTuple ψs hr = ψs := by ext i a b c; rfl
      rw [heq]; exact spatialWronskian_twoFoldSeed_ne_zero_iff.mpr hΘ₆
  have ht_ne : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (x, y, t), Λ p.2.2 ≠ 0 :=
    (continuousAt_snd.snd : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (x, y, t)).eventually
      (hΛ.continuousAt.tendsto.eventually_ne hΛ0)
  have hlax_s : ∀ j, ∀ᶠ p in 𝓝 (x, y, t),
      IsLaxPairSolutionAt H Λ (fun _ _ t' ↦ H t') (fun _ _ t' ↦ H t') (ψs j) p.1 p.2.1 p.2.2 :=
    fun j ↦ by
      fin_cases j
      · exact ht_ne.mono fun _ hp ↦ isLaxPairSolutionAt_seedWaveEigen hp
      · exact ht_ne.mono fun _ hp ↦ isLaxPairSolutionAt_seedWaveEigen hp
  have hdarb := isDfcbSolutionAt_nFoldDarboux hH hΛ hnorm0 hnorm0 hψs hW
    (Eventually.of_forall fun x' ↦ isDfcbSolutionAt_seed hΛ0 hH hΛ) hlax_s
  have hΘ_ev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (x, y, t),
      waveTheta c₁ c₂ c₃ k₁ p.1 p.2.1 p.2.2 ≠ 0 :=
    (contDiff_waveTheta c₁ c₂ c₃ k₁).continuous.continuousAt.tendsto.eventually_ne hΘ
  have hΘ₆_ev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (x, y, t),
      twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ p.1 p.2.1 p.2.2 ≠ 0 :=
    (contDiff_twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂).continuous.continuousAt.tendsto.eventually_ne
      hΘ₆
  exact hdarb.congr_nhds
    (hΘ₆_ev.mono fun _ hp ↦ (twoFoldWaveU_eq_nFoldDarbouxU hp).symm)
    ((hΘ_ev.and hΘ₆_ev).mono fun _ hp ↦ (twoFoldWaveV_eq_nFoldDarbouxV hp.1 hp.2).symm)

/-- **Global DFCB solution theorem for nowhere-singular two-fold wave envelopes**: when `Λ` is
nowhere zero, `H` and `Λ` are differentiable, and `Θ` and `Θ₆` vanish nowhere on `ℝ³`,
`(twoFoldWaveU, twoFoldWaveV)` is a global classical DFCB solution. -/
theorem isDfcbSolution_twoFoldWave {H Λ : ℝ → ℝ} {c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ : ℝ}
    (hΛ0 : ∀ t, Λ t ≠ 0) (hH : Differentiable ℝ H) (hΛ : Differentiable ℝ Λ)
    (hΘ : ∀ x y t, waveTheta c₁ c₂ c₃ k₁ x y t ≠ 0)
    (hΘ₆ : ∀ x y t, twoFoldTheta6 c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂ x y t ≠ 0) :
    IsDfcbSolution H Λ
      (twoFoldWaveU H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂)
      (twoFoldWaveV H Λ c₁ c₂ c₃ k₁ p₁ p₂ p₃ k₂) :=
  fun x y t ↦ isDfcbSolutionAt_twoFoldWave (hΛ0 t) (hH t) (hΛ t) (hΘ x y t) (hΘ₆ x y t)

/-- Non-degenerate two-fold wave witness with time-dependent forcing `H(t) = t` and damping
scaling `Λ(t) = e^t` at `(c₁, c₂, c₃, k₁) = (1, 0, 0, 1)`, `(p₁, p₂, p₃, k₂) = (2, 1, 0, 2)`,
and `(x, y, t) = (0, 0, 0)`. -/
theorem twoFoldWave_witness :
    waveTheta 1 0 0 1 0 0 0 = 1 ∧
      twoFoldTheta6 1 0 0 1 2 1 0 2 0 0 0 = 4 ∧
      IsDfcbSolutionAt (fun t ↦ t) Real.exp
        (twoFoldWaveU (fun t ↦ t) Real.exp 1 0 0 1 2 1 0 2)
        (twoFoldWaveV (fun t ↦ t) Real.exp 1 0 0 1 2 1 0 2) 0 0 0 ∧
      twoFoldWaveU (fun t ↦ t) Real.exp 1 0 0 1 2 1 0 2 0 0 0 = -27 / 4 := by
  have hΘ : waveTheta 1 0 0 1 0 0 0 = 1 := by
    simp only [waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have hΘ₆ : twoFoldTheta6 1 0 0 1 2 1 0 2 0 0 0 = 4 := by
    simp only [twoFoldTheta6_apply, waveTheta_apply, waveTheta7_apply, auxD1_apply, auxD2_apply,
      phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  refine ⟨hΘ, hΘ₆, isDfcbSolutionAt_twoFoldWave (Real.exp_ne_zero 0) differentiableAt_id
    Real.differentiableAt_exp (by rw [hΘ]; norm_num) (by rw [hΘ₆]; norm_num), ?_⟩
  rw [twoFoldWaveU_apply, twoFoldTheta3_apply, twoFoldTheta4_apply, hΘ₆, twoFoldTheta5_apply,
    twoFoldWxxEnv_apply]
  simp only [waveTheta_apply, waveTheta7_apply, waveAux2_apply, waveAux3_apply, auxD1_apply,
    auxD2_apply, phaseXi3_apply]
  norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]

end TwoFoldWaveSolutions

/-! ### Disproof Witnesses for the Verbatim Printed Section 4.2 Formulas -/

section PrintedTwoFoldCounterexamples

private lemma partialX_twoFoldTheta3_counterexample_origin :
    partialX (twoFoldTheta3 2 0 0 1 2 1 0 2) 0 0 0 = -64 := by
  have hθ1 (x' : ℝ) : waveTheta 2 0 0 1 x' 0 0 = 2 := by
    simp [waveTheta_apply, auxD1_apply, auxD2_apply]
  have hθ7_1 (x' : ℝ) : waveTheta7 2 0 0 1 x' 0 0 = 2 := by
    simp [waveTheta7_apply, auxD1_apply, auxD2_apply]
  have ha2_1 (x' : ℝ) : waveAux2 2 0 0 1 x' 0 0 = 2 := by
    simp [waveAux2_apply, auxD1_apply, auxD2_apply]
  have ha3_1 (x' : ℝ) : waveAux3 2 0 0 1 x' 0 0 = 2 := by
    simp [waveAux3_apply, auxD1_apply, auxD2_apply]
  have hθ2 (x' : ℝ) : waveTheta 2 1 0 2 x' 0 0 = 2 + Real.sin (2 * x') := by
    simp [waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
  have hθ7_2 (x' : ℝ) : waveTheta7 2 1 0 2 x' 0 0 = 2 + Real.cos (2 * x') + Real.sin (2 * x') := by
    simp [waveTheta7_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
  have ha2_2 (x' : ℝ) : waveAux2 2 1 0 2 x' 0 0 = 2 + 2 * Real.cos (2 * x') := by
    simp [waveAux2_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
  have ha3_2 (x' : ℝ) :
      waveAux3 2 1 0 2 x' 0 0 = 2 + 2 * Real.cos (2 * x') - 2 * Real.sin (2 * x') := by
    simp [waveAux3_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
  have heq : (fun x' ↦ twoFoldTheta3 2 0 0 1 2 1 0 2 x' 0 0) = fun x' ↦
      -(12 + 16 * Real.cos (2 * x') - 2 * Real.sin (2 * x')) ^ 2 +
        (4 + 4 * Real.cos (2 * x') + 2 * Real.sin (2 * x')) *
          (36 + 44 * Real.cos (2 * x') - 38 * Real.sin (2 * x')) := by
    ext x'
    simp only [twoFoldTheta3_apply, twoFoldTheta5_apply, twoFoldTheta6_apply, twoFoldWxxEnv_apply,
      hθ1, hθ7_1, ha2_1, ha3_1, hθ2, hθ7_2, ha2_2, ha3_2]
    ring
  have hd2x : HasDerivAt (fun x' : ℝ ↦ 2 * x') 2 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul 2
  have hA : HasDerivAt (fun x' ↦ 12 + 16 * Real.cos (2 * x') - 2 * Real.sin (2 * x')) (-4) 0 := by
    have hd := ((hasDerivAt_const (0 : ℝ) (12 : ℝ)).fun_add (hd2x.cos.const_mul 16)).fun_sub
      (hd2x.sin.const_mul 2)
    exact hd.congr_deriv (by norm_num [Real.sin_zero, Real.cos_zero])
  have hB : HasDerivAt (fun x' ↦ 4 + 4 * Real.cos (2 * x') + 2 * Real.sin (2 * x')) 4 0 := by
    have hd := ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_add (hd2x.cos.const_mul 4)).fun_add
      (hd2x.sin.const_mul 2)
    exact hd.congr_deriv (by norm_num [Real.sin_zero, Real.cos_zero])
  have hC : HasDerivAt (fun x' ↦ 36 + 44 * Real.cos (2 * x') - 38 * Real.sin (2 * x')) (-76) 0 := by
    have hd := ((hasDerivAt_const (0 : ℝ) (36 : ℝ)).fun_add (hd2x.cos.const_mul 44)).fun_sub
      (hd2x.sin.const_mul 38)
    exact hd.congr_deriv (by norm_num [Real.sin_zero, Real.cos_zero])
  rw [partialX_apply, heq, (((hA.fun_pow 2).fun_neg).fun_add (hB.fun_mul hC)).deriv]
  norm_num [Real.sin_zero, Real.cos_zero]

private lemma partialX_twoFoldTheta4_counterexample_origin :
    partialX (twoFoldTheta4 2 0 0 1 2 1 0 2) 0 0 0 = 64 := by
  have h6 : partialX (twoFoldTheta6 2 0 0 1 2 1 0 2) 0 0 0 = 4 := by
    rw [partialX_twoFoldTheta6, twoFoldTheta5_apply, twoFoldTheta6_apply]
    simp only [waveTheta_apply, waveTheta7_apply, waveAux2_apply, auxD1_apply, auxD2_apply,
      phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have hd6 : HasDerivAt (fun x' ↦ twoFoldTheta6 2 0 0 1 2 1 0 2 x' 0 0)
      (partialX (twoFoldTheta6 2 0 0 1 2 1 0 2) 0 0 0) 0 :=
    (differentiableAt_sliceX (contDiff_twoFoldTheta6 2 0 0 1 2 1 0 2).contDiffAt).hasDerivAt
  rw [partialX_apply, twoFoldTheta4_def, (hd6.fun_pow 2).deriv, h6, twoFoldTheta6_apply]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, waveTheta_apply, waveTheta7_apply,
    auxD1_apply, auxD2_apply, phaseXi3_apply]
  norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]

private lemma partialX_twoFoldTheta4Printed_counterexample_origin :
    partialX (twoFoldTheta4Printed 2 0 0 1 2 1 0 2) 0 0 0 = 64 := by
  have heq : twoFoldTheta4Printed 2 0 0 1 2 1 0 2 = twoFoldTheta4 2 0 0 1 2 1 0 2 := by
    ext x' y' t'
    simp only [twoFoldTheta4Printed_apply, twoFoldTheta4_apply, twoFoldTheta6_apply,
      waveTheta7_apply, mul_zero, zero_mul, add_zero]
    ring
  rw [heq, partialX_twoFoldTheta4_counterexample_origin]

/-- **Errata counterexamples for Section 4.2 (`Θ₄`, `Θ₆`, and `v[2]`/`Γ`)**:
1. With `H ≡ 0`, `Λ ≡ 1`, `(c₁, c₂, c₃, k₁) = (1, 0, 0, 1)`, `(p₁, p₂, p₃, k₂) = (0, 0, 1, 2)` at
   `(0, 0, 0)`, all standing nonvanishing hypotheses hold (`Θ = 1 ≠ 0`, `Θ₆ = 1 ≠ 0`, `Θ₄ = 1`),
   whereas the printed `Θ₄` evaluates to `9`, giving `twoFoldWaveUPrinted = -20/3 ≠ -60 =
   nFoldDarbouxU`.
2. With `(c₁, c₂, c₃, k₁) = (1, 0, 0, 1)`, `(p₁, p₂, p₃, k₂) = (0, 1, 0, 2)` at `(π/2, 0, 0)`,
   `Θ = 1 ≠ 0` and `Θ₆ = -2 ≠ 0`, whereas the printed `Θ₆` (with `\xi_3` instead of `\delta_3`)
   evaluates to `2` and violates `W(ψ₁, ψ₂) = e^{(k₁ + k₂) x} Θ₆`.
3. With `H ≡ 0`, `Λ ≡ 1`, `(c₁, c₂, c₃, k₁) = (2, 0, 0, 1)`, `(p₁, p₂, p₃, k₂) = (2, 1, 0, 2)` at
   `(0, 0, 0)`, all standing assumptions hold (`Θ = 2 ≠ 0`, `Θ₆ = 8 ≠ 0`) and all three earlier
   errata vanish (`Θ₁ = Θ₁^printed = 0`, `Θ₄^printed = Θ₄ = 64`, `Θ₆^printed = Θ₆ = 8`), yet
   `twoFoldWaveVPrinted` evaluates to `147/32` whereas `nFoldDarbouxV` evaluates to `-105/8`. -/
theorem twoFoldWave_printed_counterexamples :
    (waveTheta 1 0 0 1 0 0 0 = 1 ∧
      twoFoldTheta6 1 0 0 1 0 0 1 2 0 0 0 = 1 ∧
      twoFoldTheta4 1 0 0 1 0 0 1 2 0 0 0 = 1 ∧
      twoFoldTheta4Printed 1 0 0 1 0 0 1 2 0 0 0 = 9 ∧
      twoFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 0 0 1 0 0 1 2 0 0 0 = -20 / 3 ∧
      nFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0)
        ![seedWaveEigen 1 0 0 1, seedWaveEigen 0 0 1 2] 0 0 0 = -60 ∧
      twoFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 0 0 1 0 0 1 2 0 0 0 ≠
        nFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0)
          ![seedWaveEigen 1 0 0 1, seedWaveEigen 0 0 1 2] 0 0 0) ∧
    (waveTheta 1 0 0 1 (Real.pi / 2) 0 0 = 1 ∧
      twoFoldTheta6 1 0 0 1 0 1 0 2 (Real.pi / 2) 0 0 = -2 ∧
      twoFoldTheta6Printed 1 0 0 1 0 1 0 2 (Real.pi / 2) 0 0 = 2 ∧
      twoFoldTheta6Printed 1 0 0 1 0 1 0 2 (Real.pi / 2) 0 0 ≠
        twoFoldTheta6 1 0 0 1 0 1 0 2 (Real.pi / 2) 0 0 ∧
      spatialWronskian ![seedWaveEigen 1 0 0 1, seedWaveEigen 0 1 0 2] (Real.pi / 2) 0 0 ≠
        Real.exp ((1 + 2) * (Real.pi / 2)) *
          twoFoldTheta6Printed 1 0 0 1 0 1 0 2 (Real.pi / 2) 0 0) ∧
    (waveTheta 2 0 0 1 0 0 0 = 2 ∧
      waveTheta1 2 0 0 1 0 0 0 = 0 ∧
      waveTheta1Printed 2 0 0 1 0 0 0 = 0 ∧
      twoFoldTheta6 2 0 0 1 2 1 0 2 0 0 0 = 8 ∧
      twoFoldTheta6Printed 2 0 0 1 2 1 0 2 0 0 0 = 8 ∧
      twoFoldTheta4Printed 2 0 0 1 2 1 0 2 0 0 0 = 64 ∧
      twoFoldWaveVPrinted (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0 1 2 1 0 2 0 0 0 = 147 / 32 ∧
      nFoldDarbouxV (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        ![seedWaveEigen 2 0 0 1, seedWaveEigen 2 1 0 2] 0 0 0 = -105 / 8 ∧
      twoFoldWaveVPrinted (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0 1 2 1 0 2 0 0 0 ≠
        nFoldDarbouxV (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
          ![seedWaveEigen 2 0 0 1, seedWaveEigen 2 1 0 2] 0 0 0) := by
  have h1_th : waveTheta 1 0 0 1 0 0 0 = 1 := by
    simp only [waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero]
  have h1_6 : twoFoldTheta6 1 0 0 1 0 0 1 2 0 0 0 = 1 := by
    simp only [twoFoldTheta6_apply, waveTheta_apply, waveTheta7_apply, auxD1_apply, auxD2_apply,
      phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have h1_4 : twoFoldTheta4 1 0 0 1 0 0 1 2 0 0 0 = 1 := by
    rw [twoFoldTheta4_apply, h1_6]; norm_num
  have h1_4p : twoFoldTheta4Printed 1 0 0 1 0 0 1 2 0 0 0 = 9 := by
    simp only [twoFoldTheta4Printed_apply, waveTheta_apply, waveTheta7_apply, auxD1_apply,
      auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have h1_up : twoFoldWaveUPrinted (fun _ ↦ 0) (fun _ ↦ 1) 1 0 0 1 0 0 1 2 0 0 0 = -20 / 3 := by
    rw [twoFoldWaveUPrinted_apply, h1_4p, twoFoldTheta3_apply, twoFoldTheta5_apply,
      twoFoldWxxEnv_apply, h1_6]
    simp only [waveTheta_apply, waveTheta7_apply, waveAux2_apply, waveAux3_apply, auxD1_apply,
      auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have h1_ud : nFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0)
      ![seedWaveEigen 1 0 0 1, seedWaveEigen 0 0 1 2] 0 0 0 = -60 := by
    rw [← twoFoldWaveU_eq_nFoldDarbouxU (H := fun _ ↦ 0) (by rw [h1_6]; exact one_ne_zero),
      twoFoldWaveU_apply, h1_4, twoFoldTheta3_apply, twoFoldTheta5_apply,
      twoFoldWxxEnv_apply, h1_6]
    simp only [waveTheta_apply, waveTheta7_apply, waveAux2_apply, waveAux3_apply, auxD1_apply,
      auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have h2_th : waveTheta 1 0 0 1 (Real.pi / 2) 0 0 = 1 := by
    simp only [waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero]
  have h2_6 : twoFoldTheta6 1 0 0 1 0 1 0 2 (Real.pi / 2) 0 0 = -2 := by
    simp only [twoFoldTheta6_apply, waveTheta_apply, waveTheta7_apply, auxD1_apply, auxD2_apply,
      phaseXi3_apply]
    have ha : (2 : ℝ) * (Real.pi / 2) + 2 * 2 ^ 3 * 0 + (4 * 2 ^ 3 + 3 * 2 ^ 2) * 0 = Real.pi := by
      ring
    rw [ha]
    norm_num [Real.exp_zero, Real.sin_pi, Real.cos_pi]
  have h2_6p : twoFoldTheta6Printed 1 0 0 1 0 1 0 2 (Real.pi / 2) 0 0 = 2 := by
    simp only [twoFoldTheta6Printed_apply, waveTheta_apply, waveTheta7_apply, auxD1_apply,
      auxD2_apply, phaseXi3_apply]
    have ha : (1 : ℝ) * (Real.pi / 2) + 2 * 1 ^ 3 * 0 + (4 * 1 ^ 3 + 3 * 1 ^ 2) * 0 =
        Real.pi / 2 := by ring
    have hb : (2 : ℝ) * (Real.pi / 2) + 2 * 2 ^ 3 * 0 + (4 * 2 ^ 3 + 3 * 2 ^ 2) * 0 = Real.pi := by
      ring
    rw [ha, hb]
    norm_num [Real.exp_zero, Real.sin_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have h2_w : spatialWronskian ![seedWaveEigen 1 0 0 1, seedWaveEigen 0 1 0 2]
      (Real.pi / 2) 0 0 ≠
      Real.exp ((1 + 2) * (Real.pi / 2)) *
        twoFoldTheta6Printed 1 0 0 1 0 1 0 2 (Real.pi / 2) 0 0 := by
    rw [spatialWronskian_twoFoldSeed, h2_6, h2_6p]
    intro heq
    have hmul := mul_left_cancel₀ (Real.exp_ne_zero ((1 + 2) * (Real.pi / 2))) heq
    norm_num at hmul
  have h3_th : waveTheta 2 0 0 1 0 0 0 = 2 := by
    simp only [waveTheta_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero]
  have h3_th1 : waveTheta1 2 0 0 1 0 0 0 = 0 := by
    simp only [waveTheta1_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero]
  have h3_th1p : waveTheta1Printed 2 0 0 1 0 0 0 = 0 := by
    simp only [waveTheta1Printed_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero]
  have h3_6 : twoFoldTheta6 2 0 0 1 2 1 0 2 0 0 0 = 8 := by
    simp only [twoFoldTheta6_apply, waveTheta_apply, waveTheta7_apply, auxD1_apply, auxD2_apply,
      phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have h3_6p : twoFoldTheta6Printed 2 0 0 1 2 1 0 2 0 0 0 = 8 := by
    simp only [twoFoldTheta6Printed_apply, waveTheta_apply, waveTheta7_apply, auxD1_apply,
      auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have h3_4p : twoFoldTheta4Printed 2 0 0 1 2 1 0 2 0 0 0 = 64 := by
    simp only [twoFoldTheta4Printed_apply, waveTheta_apply, waveTheta7_apply, auxD1_apply,
      auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have h3_vp : twoFoldWaveVPrinted (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0 1 2 1 0 2 0 0 0 = 147 / 32 := by
    rw [twoFoldWaveVPrinted_apply, twoFoldGammaPrinted_apply, h3_th, h3_6p, h3_4p,
      partialX_twoFoldTheta3_counterexample_origin,
      partialX_twoFoldTheta4Printed_counterexample_origin, twoFoldTheta3_apply,
      twoFoldTheta5_apply, twoFoldWxxEnv_apply, h3_6]
    simp only [waveTheta_apply, waveTheta1_apply, waveTheta2_apply, waveTheta7_apply,
      waveAux2_apply, waveAux3_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  have h3_vd : nFoldDarbouxV (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      ![seedWaveEigen 2 0 0 1, seedWaveEigen 2 1 0 2] 0 0 0 = -105 / 8 := by
    rw [← twoFoldWaveV_eq_nFoldDarbouxV (H := fun _ ↦ 0) (by rw [h3_th]; norm_num)
        (by rw [h3_6]; norm_num),
      twoFoldWaveV_apply, twoFoldGamma_apply, h3_th, twoFoldTheta4_apply, h3_6,
      partialX_twoFoldTheta3_counterexample_origin, partialX_twoFoldTheta4_counterexample_origin,
      twoFoldTheta3_apply, twoFoldTheta5_apply, twoFoldWxxEnv_apply, h3_6]
    simp only [waveTheta_apply, waveTheta1_apply, waveTheta2_apply, waveTheta7_apply,
      waveAux2_apply, waveAux3_apply, auxD1_apply, auxD2_apply, phaseXi3_apply]
    norm_num [Real.exp_zero, Real.sin_zero, Real.cos_zero]
  refine ⟨⟨h1_th, h1_6, h1_4, h1_4p, h1_up, h1_ud, by rw [h1_up, h1_ud]; norm_num⟩,
    ⟨h2_th, h2_6, h2_6p, by rw [h2_6p, h2_6]; norm_num, h2_w⟩,
    ⟨h3_th, h3_th1, h3_th1p, h3_6, h3_6p, h3_4p, h3_vp, h3_vd, by rw [h3_vp, h3_vd]; norm_num⟩⟩

end PrintedTwoFoldCounterexamples

end Papers.arxiv_2601_13634
