module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2601_07403.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Linearization Around a Generic State (`arXiv:2601.07403`, Appendix 1)

This module formalizes the $14 \times 14$ Jacobian matrix of the two-strain dengue ODE system
around an arbitrary state $E = (S^{**}, I_1^{**}, \dots, V_{12}^{**})$ with non-zero human and
vector populations (`humanPop x ≠ 0`, `vectorPop x ≠ 0`), proves that its continuous linear map
equals the exact Fréchet derivative `fderiv ℝ (vectorField p) x`, and records the exact
entry-by-entry comparison with the block matrices $\mathcal{M}$ and $\mathcal{N}$ printed in
Appendix 1.

## Main declarations

- `Papers.arxiv_2601_07403.jacAV`..`Papers.arxiv_2601_07403.jacAVV`: the 14 auxiliary rational
  expressions $A_V, A_1, A_2, A_U, A_{UV}, A_{U1}, A_{U2}, A_I, A_N, A_{I1}, A_{I2}, A_{UV_1},
  A_{UV_2}, A_{VV}$ from Appendix 1 (lines 968–978).
- `Papers.arxiv_2601_07403.genericJacobian`: the exact $14 \times 14$ Jacobian matrix
  $\mathcal{J}(p, x)$ of `vectorField p` at `x`.
- `Papers.arxiv_2601_07403.genericJacobianCLM`: continuous linear map on `DengueState` induced
  by `genericJacobian p x`.
- `Papers.arxiv_2601_07403.hasFDerivAt_vectorField_eq_genericJacobian`,
  `Papers.arxiv_2601_07403.fderiv_vectorField_eq_genericJacobian`: proof that
  `genericJacobian p x` is the exact Fréchet derivative of `vectorField p` whenever
  `humanPop x ≠ 0` and `vectorPop x ≠ 0`.
- `Papers.arxiv_2601_07403.printedAppendixJacobian`: literal transcription of the printed
  $14 \times 14$ matrix $[\mathcal{M}\ \mathcal{N}]$ in `twostrainbg.tex` (lines 896–961),
  together with `genericJacobian_eq_printedAppendixJacobian_off_five` showing agreement on all 191
  other entries.

## Source correspondence

Corresponds to `twostrainbg.tex`, Section `\label{Sec:Appendix1}`
(lines 882–978).

## Formalization Notes

In `arXiv:2601.07403` (2026-01-12), five entries in the last two rows of the printed $14 \times 14$
Jacobian $[\mathcal{M}\ \mathcal{N}]$ (`twostrainbg.tex`, lines 921, 958, 960) differ from the
partial derivatives of `\eqref{Eq:V2}`–`\eqref{Eq:V12}` (1-indexed `(row, col)`):
1. `(13, 2)` (`\mathcal{M}_{13,2}`, line 921): printed $-\beta V_1^{**}/N^{**} + A_{UV_2}$;
   exact derivative $-\beta V_2^{**}/N^{**} + A_{UV_2}$.
2. `(13, 10)` (`\mathcal{N}_{13,3}`, line 958): printed $0$; exact derivative $A_{UV_2}$.
3. `(14, 8)` (`\mathcal{N}_{14,1}`, line 960): printed $\beta V_1^{**}/N^{**} + A_{UV_2}$;
   exact derivative $\beta V_1^{**}/N^{**} + A_{VV}$.
4. `(14, 9)` (`\mathcal{N}_{14,2}`, line 960): printed $\beta V_2^{**}/N^{**} + A_{UV_2}$;
   exact derivative $\beta V_2^{**}/N^{**} + A_{VV}$.
5. `(14, 10)` (`\mathcal{N}_{14,3}`, line 960): printed $A_{UV_2}$; exact derivative $A_{VV}$.
(Additionally, line 972 omits the superscript `**` on $U$ in $A_{UV}$.)
Concrete counterexamples at an explicit positive one-strain equilibrium $E_2$ where all five
entries simultaneously disagree with the true Fréchet derivative are proved in
`OneStrainEquilibria.lean` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_07403

/-- Auxiliary coefficient $A_V = \frac{V_1 + V_2 + 2 V_{12}}{M^2}$ from Appendix 1. -/
noncomputable def jacAV (x : DengueState) : ℝ :=
  (x 11 + x 12 + 2 * x 13) / vectorPop x ^ 2

/-- Auxiliary coefficient $A_1 = \frac{V_1 + V_{12}}{M^2}$ from Appendix 1. -/
noncomputable def jacA1 (x : DengueState) : ℝ :=
  (x 11 + x 13) / vectorPop x ^ 2

/-- Auxiliary coefficient $A_2 = \frac{V_2 + V_{12}}{M^2}$ from Appendix 1. -/
noncomputable def jacA2 (x : DengueState) : ℝ :=
  (x 12 + x 13) / vectorPop x ^ 2

/-- Auxiliary coefficient $A_U = \frac{U - V_{12}}{M^2}$ from Appendix 1. -/
noncomputable def jacAU (x : DengueState) : ℝ :=
  (x 10 - x 13) / vectorPop x ^ 2

/-- Auxiliary coefficient $A_{UV} = \frac{V_1 + V_2 + 2 U}{M^2}$ from Appendix 1. -/
noncomputable def jacAUV (x : DengueState) : ℝ :=
  (x 11 + x 12 + 2 * x 10) / vectorPop x ^ 2

/-- Auxiliary coefficient $A_{U1} = \frac{V_1 + U}{M^2}$ from Appendix 1. -/
noncomputable def jacAU1 (x : DengueState) : ℝ :=
  (x 11 + x 10) / vectorPop x ^ 2

/-- Auxiliary coefficient $A_{U2} = \frac{V_2 + U}{M^2}$ from Appendix 1. -/
noncomputable def jacAU2 (x : DengueState) : ℝ :=
  (x 12 + x 10) / vectorPop x ^ 2

/-- Auxiliary coefficient $A_I = \frac{I_1 + I_2 + I_{12} + I_{21}}{N^2}$ from Appendix 1. -/
noncomputable def jacAI (x : DengueState) : ℝ :=
  (x 1 + x 2 + x 7 + x 8) / humanPop x ^ 2

/-- Auxiliary coefficient $A_N = \frac{S + R_1 + R_2 + S_1 + S_2 + R}{N^2}$ from Appendix 1. -/
noncomputable def jacAN (x : DengueState) : ℝ :=
  (x 0 + x 3 + x 4 + x 5 + x 6 + x 9) / humanPop x ^ 2

/-- Auxiliary coefficient $A_{I1} = \beta \frac{I_1 + I_{21}}{N^2}$ from Appendix 1. -/
noncomputable def jacAI1 (p : ModelParams) (x : DengueState) : ℝ :=
  p.β * ((x 1 + x 8) / humanPop x ^ 2)

/-- Auxiliary coefficient $A_{I2} = \beta \frac{I_2 + I_{12}}{N^2}$ from Appendix 1. -/
noncomputable def jacAI2 (p : ModelParams) (x : DengueState) : ℝ :=
  p.β * ((x 2 + x 7) / humanPop x ^ 2)

/-- Auxiliary coefficient $A_{UV_1} = -U A_{I1} + V_1 A_{I2}$ from Appendix 1. -/
noncomputable def jacAUV1 (p : ModelParams) (x : DengueState) : ℝ :=
  -x 10 * jacAI1 p x + x 11 * jacAI2 p x

/-- Auxiliary coefficient $A_{UV_2} = -U A_{I2} + V_2 A_{I1}$ from Appendix 1. -/
noncomputable def jacAUV2 (p : ModelParams) (x : DengueState) : ℝ :=
  -x 10 * jacAI2 p x + x 12 * jacAI1 p x

/-- Auxiliary coefficient $A_{VV} = -V_1 A_{I2} - V_2 A_{I1}$ from Appendix 1. -/
noncomputable def jacAVV (p : ModelParams) (x : DengueState) : ℝ :=
  -x 11 * jacAI2 p x - x 12 * jacAI1 p x

/-- Row constructor for the exact $14 \times 14$ Jacobian matrix $\mathcal{J}(p, x)$. -/
noncomputable def genericJacobianRow (p : ModelParams) (x : DengueState) :
    Fin 14 → Fin 14 → ℝ
  | 0 => ![-p.α * vectorPop x * jacAV x - p.μ, 0, 0, 0, 0, 0, 0,
      0, 0, 0, p.α * x 0 * jacAV x, -p.α * x 0 * jacAU x,
      -p.α * x 0 * jacAU x, -p.α * x 0 * jacAUV x]
  | 1 => ![p.α * vectorPop x * jacA1 x, -p.γbar, 0, 0, 0, 0, 0,
      0, 0, 0, -p.α * x 0 * jacA1 x, p.α * x 0 * jacAU2 x,
      -p.α * x 0 * jacA1 x, p.α * x 0 * jacAU2 x]
  | 2 => ![p.α * vectorPop x * jacA2 x, 0, -p.γbar, 0, 0, 0, 0,
      0, 0, 0, -p.α * x 0 * jacA2 x, -p.α * x 0 * jacA2 x,
      p.α * x 0 * jacAU1 x, p.α * x 0 * jacAU1 x]
  | 3 => ![0, p.γ, 0, -p.νbar, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, p.γ, 0, -p.νbar, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, p.ν, 0, -p.σ * vectorPop x * jacA2 x - p.μ, 0,
      0, 0, 0, p.σ * x 5 * jacA2 x, p.σ * x 5 * jacA2 x,
      -p.σ * x 5 * jacAU1 x, -p.σ * x 5 * jacAU1 x]
  | 6 => ![0, 0, 0, 0, p.ν, 0, -p.σ * vectorPop x * jacA1 x - p.μ,
      0, 0, 0, p.σ * x 6 * jacA1 x, -p.σ * x 6 * jacAU2 x,
      p.σ * x 6 * jacA1 x, -p.σ * x 6 * jacAU2 x]
  | 7 => ![0, 0, 0, 0, 0, p.σ * vectorPop x * jacA2 x, 0,
      -p.δbar, 0, 0, -p.σ * x 5 * jacA2 x, -p.σ * x 5 * jacA2 x,
      p.σ * x 5 * jacAU1 x, p.σ * x 5 * jacAU1 x]
  | 8 => ![0, 0, 0, 0, 0, 0, p.σ * vectorPop x * jacA1 x,
      0, -p.δbar, 0, -p.σ * x 6 * jacA1 x, p.σ * x 6 * jacAU2 x,
      -p.σ * x 6 * jacA1 x, p.σ * x 6 * jacAU2 x]
  | 9 => ![0, 0, 0, 0, 0, 0, 0, p.γ, p.γ, -p.μ, 0, 0, 0, 0]
  | 10 => ![p.β * x 10 * jacAI x, -p.β * x 10 * jacAN x, -p.β * x 10 * jacAN x,
      p.β * x 10 * jacAI x, p.β * x 10 * jacAI x, p.β * x 10 * jacAI x,
      p.β * x 10 * jacAI x, -p.β * x 10 * jacAN x, -p.β * x 10 * jacAN x,
      p.β * x 10 * jacAI x, -p.β * humanPop x * jacAI x - p.κ, 0, 0, 0]
  | 11 => ![jacAUV1 p x, p.β * x 10 / humanPop x + jacAUV1 p x,
      -p.β * x 11 / humanPop x + jacAUV1 p x, jacAUV1 p x, jacAUV1 p x,
      jacAUV1 p x, jacAUV1 p x, -p.β * x 11 / humanPop x + jacAUV1 p x,
      p.β * x 10 / humanPop x + jacAUV1 p x, jacAUV1 p x,
      humanPop x * jacAI1 p x, -humanPop x * jacAI2 p x - p.κ, 0, 0]
  | 12 => ![jacAUV2 p x, -p.β * x 12 / humanPop x + jacAUV2 p x,
      p.β * x 10 / humanPop x + jacAUV2 p x, jacAUV2 p x, jacAUV2 p x,
      jacAUV2 p x, jacAUV2 p x, p.β * x 10 / humanPop x + jacAUV2 p x,
      -p.β * x 12 / humanPop x + jacAUV2 p x, jacAUV2 p x,
      humanPop x * jacAI2 p x, 0, -humanPop x * jacAI1 p x - p.κ, 0]
  | 13 => ![jacAVV p x, p.β * x 12 / humanPop x + jacAVV p x,
      p.β * x 11 / humanPop x + jacAVV p x, jacAVV p x, jacAVV p x,
      jacAVV p x, jacAVV p x, p.β * x 11 / humanPop x + jacAVV p x,
      p.β * x 12 / humanPop x + jacAVV p x, jacAVV p x,
      0, humanPop x * jacAI2 p x, humanPop x * jacAI1 p x, -p.κ]

/-- Exact $14 \times 14$ Jacobian matrix $\mathcal{J}(p, x)$ of `vectorField p` at `x`
(repaired version of Appendix 1 `[\mathcal{M}\ \mathcal{N}]`). -/
noncomputable def genericJacobian (p : ModelParams) (x : DengueState) :
    Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.of (genericJacobianRow p x)

/-- Row constructor for the literal Appendix 1 matrix $[\mathcal{M}\ \mathcal{N}]$. -/
noncomputable def printedAppendixJacobianRow (p : ModelParams) (x : DengueState) :
    Fin 14 → Fin 14 → ℝ
  | 12 => ![jacAUV2 p x, -p.β * x 11 / humanPop x + jacAUV2 p x,
      p.β * x 10 / humanPop x + jacAUV2 p x, jacAUV2 p x, jacAUV2 p x,
      jacAUV2 p x, jacAUV2 p x, p.β * x 10 / humanPop x + jacAUV2 p x,
      -p.β * x 12 / humanPop x + jacAUV2 p x, 0,
      humanPop x * jacAI2 p x, 0, -humanPop x * jacAI1 p x - p.κ, 0]
  | 13 => ![jacAVV p x, p.β * x 12 / humanPop x + jacAVV p x,
      p.β * x 11 / humanPop x + jacAVV p x, jacAVV p x, jacAVV p x,
      jacAVV p x, jacAVV p x, p.β * x 11 / humanPop x + jacAUV2 p x,
      p.β * x 12 / humanPop x + jacAUV2 p x, jacAUV2 p x,
      0, humanPop x * jacAI2 p x, humanPop x * jacAI1 p x, -p.κ]
  | i => genericJacobianRow p x i

/-- Literal $14 \times 14$ matrix $[\mathcal{M}\ \mathcal{N}]$ printed in Appendix 1 of
`twostrainbg.tex` (lines 896–961, with $U^{**}$ in $A_{UV}$). -/
noncomputable def printedAppendixJacobian (p : ModelParams) (x : DengueState) :
    Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.of (printedAppendixJacobianRow p x)

/-- Outside the five 0-indexed positions `(12, 1)`, `(12, 9)`, `(13, 7)`, `(13, 8)`, `(13, 9)`
(1-indexed `(13, 2)`, `(13, 10)`, `(14, 8)`, `(14, 9)`, `(14, 10)`), the exact Jacobian
`genericJacobian` and the printed Appendix 1 matrix `printedAppendixJacobian` agree identically. -/
theorem genericJacobian_eq_printedAppendixJacobian_off_five (p : ModelParams) (x : DengueState)
    (i j : Fin 14)
    (h : (i, j) ≠ (12, 1) ∧ (i, j) ≠ (12, 9) ∧ (i, j) ≠ (13, 7) ∧
      (i, j) ≠ (13, 8) ∧ (i, j) ≠ (13, 9)) :
    genericJacobian p x i j = printedAppendixJacobian p x i j := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · fin_cases j <;> simp_all [genericJacobian, printedAppendixJacobian,
      genericJacobianRow, printedAppendixJacobianRow]
  · fin_cases j <;> simp_all [genericJacobian, printedAppendixJacobian,
      genericJacobianRow, printedAppendixJacobianRow]

/-- Continuous linear map on `DengueState` associated with an arbitrary $14 \times 14$ real
matrix via the standard Euclidean coordinates. -/
noncomputable def matrixToCLM (M : Matrix (Fin 14) (Fin 14) ℝ) :
    DengueState →L[ℝ] DengueState :=
  (EuclideanSpace.equiv (Fin 14) ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' M).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin 14) ℝ).toContinuousLinearMap)

@[simp]
lemma matrixToCLM_apply_coord (M : Matrix (Fin 14) (Fin 14) ℝ) (v : DengueState) (i : Fin 14) :
    matrixToCLM M v i = ∑ j : Fin 14, M i j * v j := by
  simp [matrixToCLM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma jacAV_def (x : DengueState) : jacAV x = (x 11 + x 12 + 2 * x 13) / vectorPop x ^ 2 := rfl
lemma jacA1_def (x : DengueState) : jacA1 x = (x 11 + x 13) / vectorPop x ^ 2 := rfl
lemma jacA2_def (x : DengueState) : jacA2 x = (x 12 + x 13) / vectorPop x ^ 2 := rfl
lemma jacAU_def (x : DengueState) : jacAU x = (x 10 - x 13) / vectorPop x ^ 2 := rfl
lemma jacAUV_def (x : DengueState) : jacAUV x = (x 11 + x 12 + 2 * x 10) / vectorPop x ^ 2 := rfl
lemma jacAU1_def (x : DengueState) : jacAU1 x = (x 11 + x 10) / vectorPop x ^ 2 := rfl
lemma jacAU2_def (x : DengueState) : jacAU2 x = (x 12 + x 10) / vectorPop x ^ 2 := rfl
lemma jacAI_def (x : DengueState) : jacAI x = (x 1 + x 2 + x 7 + x 8) / humanPop x ^ 2 := rfl
lemma jacAN_def (x : DengueState) :
    jacAN x = (x 0 + x 3 + x 4 + x 5 + x 6 + x 9) / humanPop x ^ 2 := rfl
lemma jacAI1_def (p : ModelParams) (x : DengueState) :
    jacAI1 p x = p.β * ((x 1 + x 8) / humanPop x ^ 2) := rfl
lemma jacAI2_def (p : ModelParams) (x : DengueState) :
    jacAI2 p x = p.β * ((x 2 + x 7) / humanPop x ^ 2) := rfl
lemma jacAUV1_def (p : ModelParams) (x : DengueState) :
    jacAUV1 p x = -x 10 * jacAI1 p x + x 11 * jacAI2 p x := rfl
lemma jacAUV2_def (p : ModelParams) (x : DengueState) :
    jacAUV2 p x = -x 10 * jacAI2 p x + x 12 * jacAI1 p x := rfl
lemma jacAVV_def (p : ModelParams) (x : DengueState) :
    jacAVV p x = -x 11 * jacAI2 p x - x 12 * jacAI1 p x := rfl

@[simp]
lemma genericJacobian_apply (p : ModelParams) (x : DengueState) (i j : Fin 14) :
    genericJacobian p x i j = genericJacobianRow p x i j := rfl

@[simp]
lemma printedAppendixJacobian_apply (p : ModelParams) (x : DengueState) (i j : Fin 14) :
    printedAppendixJacobian p x i j = printedAppendixJacobianRow p x i j := rfl

@[simp] lemma genericJacobianRow_0 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 0 = ![-p.α * vectorPop x * jacAV x - p.μ, 0, 0, 0, 0, 0, 0,
      0, 0, 0, p.α * x 0 * jacAV x, -p.α * x 0 * jacAU x,
      -p.α * x 0 * jacAU x, -p.α * x 0 * jacAUV x] := rfl
@[simp] lemma genericJacobianRow_1 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 1 = ![p.α * vectorPop x * jacA1 x, -p.γbar, 0, 0, 0, 0, 0,
      0, 0, 0, -p.α * x 0 * jacA1 x, p.α * x 0 * jacAU2 x,
      -p.α * x 0 * jacA1 x, p.α * x 0 * jacAU2 x] := rfl
@[simp] lemma genericJacobianRow_2 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 2 = ![p.α * vectorPop x * jacA2 x, 0, -p.γbar, 0, 0, 0, 0,
      0, 0, 0, -p.α * x 0 * jacA2 x, -p.α * x 0 * jacA2 x,
      p.α * x 0 * jacAU1 x, p.α * x 0 * jacAU1 x] := rfl
@[simp] lemma genericJacobianRow_3 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 3 = ![0, p.γ, 0, -p.νbar, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
@[simp] lemma genericJacobianRow_4 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 4 = ![0, 0, p.γ, 0, -p.νbar, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
@[simp] lemma genericJacobianRow_5 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 5 = ![0, 0, 0, p.ν, 0, -p.σ * vectorPop x * jacA2 x - p.μ, 0,
      0, 0, 0, p.σ * x 5 * jacA2 x, p.σ * x 5 * jacA2 x,
      -p.σ * x 5 * jacAU1 x, -p.σ * x 5 * jacAU1 x] := rfl
@[simp] lemma genericJacobianRow_6 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 6 = ![0, 0, 0, 0, p.ν, 0, -p.σ * vectorPop x * jacA1 x - p.μ,
      0, 0, 0, p.σ * x 6 * jacA1 x, -p.σ * x 6 * jacAU2 x,
      p.σ * x 6 * jacA1 x, -p.σ * x 6 * jacAU2 x] := rfl
@[simp] lemma genericJacobianRow_7 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 7 = ![0, 0, 0, 0, 0, p.σ * vectorPop x * jacA2 x, 0,
      -p.δbar, 0, 0, -p.σ * x 5 * jacA2 x, -p.σ * x 5 * jacA2 x,
      p.σ * x 5 * jacAU1 x, p.σ * x 5 * jacAU1 x] := rfl
@[simp] lemma genericJacobianRow_8 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 8 = ![0, 0, 0, 0, 0, 0, p.σ * vectorPop x * jacA1 x,
      0, -p.δbar, 0, -p.σ * x 6 * jacA1 x, p.σ * x 6 * jacAU2 x,
      -p.σ * x 6 * jacA1 x, p.σ * x 6 * jacAU2 x] := rfl
@[simp] lemma genericJacobianRow_9 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 9 = ![0, 0, 0, 0, 0, 0, 0, p.γ, p.γ, -p.μ, 0, 0, 0, 0] := rfl
@[simp] lemma genericJacobianRow_10 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 10 = ![p.β * x 10 * jacAI x, -p.β * x 10 * jacAN x,
      -p.β * x 10 * jacAN x, p.β * x 10 * jacAI x, p.β * x 10 * jacAI x,
      p.β * x 10 * jacAI x, p.β * x 10 * jacAI x, -p.β * x 10 * jacAN x,
      -p.β * x 10 * jacAN x, p.β * x 10 * jacAI x,
      -p.β * humanPop x * jacAI x - p.κ, 0, 0, 0] := rfl
@[simp] lemma genericJacobianRow_11 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 11 = ![jacAUV1 p x, p.β * x 10 / humanPop x + jacAUV1 p x,
      -p.β * x 11 / humanPop x + jacAUV1 p x, jacAUV1 p x, jacAUV1 p x,
      jacAUV1 p x, jacAUV1 p x, -p.β * x 11 / humanPop x + jacAUV1 p x,
      p.β * x 10 / humanPop x + jacAUV1 p x, jacAUV1 p x,
      humanPop x * jacAI1 p x, -humanPop x * jacAI2 p x - p.κ, 0, 0] := rfl
@[simp] lemma genericJacobianRow_12 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 12 = ![jacAUV2 p x, -p.β * x 12 / humanPop x + jacAUV2 p x,
      p.β * x 10 / humanPop x + jacAUV2 p x, jacAUV2 p x, jacAUV2 p x,
      jacAUV2 p x, jacAUV2 p x, p.β * x 10 / humanPop x + jacAUV2 p x,
      -p.β * x 12 / humanPop x + jacAUV2 p x, jacAUV2 p x,
      humanPop x * jacAI2 p x, 0, -humanPop x * jacAI1 p x - p.κ, 0] := rfl
@[simp] lemma genericJacobianRow_13 (p : ModelParams) (x : DengueState) :
    genericJacobianRow p x 13 = ![jacAVV p x, p.β * x 12 / humanPop x + jacAVV p x,
      p.β * x 11 / humanPop x + jacAVV p x, jacAVV p x, jacAVV p x,
      jacAVV p x, jacAVV p x, p.β * x 11 / humanPop x + jacAVV p x,
      p.β * x 12 / humanPop x + jacAVV p x, jacAVV p x,
      0, humanPop x * jacAI2 p x, humanPop x * jacAI1 p x, -p.κ] := rfl

@[simp] lemma printedAppendixJacobianRow_12 (p : ModelParams) (x : DengueState) :
    printedAppendixJacobianRow p x 12 = ![jacAUV2 p x, -p.β * x 11 / humanPop x + jacAUV2 p x,
      p.β * x 10 / humanPop x + jacAUV2 p x, jacAUV2 p x, jacAUV2 p x,
      jacAUV2 p x, jacAUV2 p x, p.β * x 10 / humanPop x + jacAUV2 p x,
      -p.β * x 12 / humanPop x + jacAUV2 p x, 0,
      humanPop x * jacAI2 p x, 0, -humanPop x * jacAI1 p x - p.κ, 0] := rfl
@[simp] lemma printedAppendixJacobianRow_13 (p : ModelParams) (x : DengueState) :
    printedAppendixJacobianRow p x 13 = ![jacAVV p x, p.β * x 12 / humanPop x + jacAVV p x,
      p.β * x 11 / humanPop x + jacAVV p x, jacAVV p x, jacAVV p x,
      jacAVV p x, jacAVV p x, p.β * x 11 / humanPop x + jacAUV2 p x,
      p.β * x 12 / humanPop x + jacAUV2 p x, jacAUV2 p x,
      0, humanPop x * jacAI2 p x, humanPop x * jacAI1 p x, -p.κ] := rfl

/-- Continuous linear map on `DengueState` induced by `genericJacobian p x`. -/
noncomputable def genericJacobianCLM (p : ModelParams) (x : DengueState) :
    DengueState →L[ℝ] DengueState :=
  matrixToCLM (genericJacobian p x)

lemma genericJacobianCLM_def (p : ModelParams) (x : DengueState) :
    genericJacobianCLM p x = matrixToCLM (genericJacobian p x) := rfl

private lemma sum_fin_fourteen (f : Fin 14 → ℝ) :
    (∑ j : Fin 14, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [Finset.sum_eq_multiset_sum]
  have hu : (Finset.univ : Finset (Fin 14)).val =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := rfl
  rw [hu]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

private lemma genericJacobianCLM_coord (p : ModelParams) (x v : DengueState) (i : Fin 14) :
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (genericJacobianCLM p x)) v =
      genericJacobian p x i 0 * v 0 + genericJacobian p x i 1 * v 1 +
      genericJacobian p x i 2 * v 2 + genericJacobian p x i 3 * v 3 +
      genericJacobian p x i 4 * v 4 + genericJacobian p x i 5 * v 5 +
      genericJacobian p x i 6 * v 6 + genericJacobian p x i 7 * v 7 +
      genericJacobian p x i 8 * v 8 + genericJacobian p x i 9 * v 9 +
      genericJacobian p x i 10 * v 10 + genericJacobian p x i 11 * v 11 +
      genericJacobian p x i 12 * v 12 + genericJacobian p x i 13 * v 13 := by
  change genericJacobianCLM p x v i = _
  rw [genericJacobianCLM, matrixToCLM_apply_coord, sum_fin_fourteen]

private lemma hasFDerivAt_coord (i : Fin 14) (x : DengueState) :
    HasFDerivAt (fun y : DengueState ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_inv_comp {f : DengueState → ℝ} {f' : DengueState →L[ℝ] ℝ}
    {x : DengueState} (hf : HasFDerivAt f f' x) (hne : f x ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹) ((-(f x ^ 2)⁻¹) • f') x := by
  have h1 := (hasFDerivAt_inv hne).comp x hf
  refine h1.congr_fderiv ?_
  ext v
  simp [mul_comm]

private lemma hasFDerivAt_quot {g h : DengueState → ℝ} {g' h' : DengueState →L[ℝ] ℝ}
    {x : DengueState} (hg : HasFDerivAt g g' x) (hh : HasFDerivAt h h' x) (hne : h x ≠ 0) :
    HasFDerivAt (fun y ↦ g y / h y)
      ((h x)⁻¹ • g' + (-g x / h x ^ 2) • h') x := by
  have hdiv : (fun y ↦ g y / h y) = fun y ↦ g y * (h y)⁻¹ := by
    ext y; exact div_eq_mul_inv _ _
  rw [hdiv]
  have hinv := hasFDerivAt_inv_comp hh hne
  refine (hg.mul hinv).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_humanPop_at (x : DengueState) :
    HasFDerivAt humanPop
      (EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1 +
        EuclideanSpace.proj (𝕜 := ℝ) 2 + EuclideanSpace.proj (𝕜 := ℝ) 3 +
        EuclideanSpace.proj (𝕜 := ℝ) 4 + EuclideanSpace.proj (𝕜 := ℝ) 5 +
        EuclideanSpace.proj (𝕜 := ℝ) 6 + EuclideanSpace.proj (𝕜 := ℝ) 7 +
        EuclideanSpace.proj (𝕜 := ℝ) 8 + EuclideanSpace.proj (𝕜 := ℝ) 9) x := by
  have hfn : humanPop = fun y : DengueState ↦
      y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9 := by
    ext y; exact humanPop_def y
  rw [hfn]
  exact (((((((((hasFDerivAt_coord 0 x).add (hasFDerivAt_coord 1 x)).add
    (hasFDerivAt_coord 2 x)).add (hasFDerivAt_coord 3 x)).add (hasFDerivAt_coord 4 x)).add
    (hasFDerivAt_coord 5 x)).add (hasFDerivAt_coord 6 x)).add (hasFDerivAt_coord 7 x)).add
    (hasFDerivAt_coord 8 x)).add (hasFDerivAt_coord 9 x)

private lemma hasFDerivAt_vectorPop_at (x : DengueState) :
    HasFDerivAt vectorPop
      (EuclideanSpace.proj (𝕜 := ℝ) 10 + EuclideanSpace.proj (𝕜 := ℝ) 11 +
        EuclideanSpace.proj (𝕜 := ℝ) 12 + EuclideanSpace.proj (𝕜 := ℝ) 13) x := by
  have hfn : vectorPop = fun y : DengueState ↦ y 10 + y 11 + y 12 + y 13 := by
    ext y; exact vectorPop_def y
  rw [hfn]
  exact (((hasFDerivAt_coord 10 x).add (hasFDerivAt_coord 11 x)).add
    (hasFDerivAt_coord 12 x)).add (hasFDerivAt_coord 13 x)

private lemma eq_comp_genericJacobianCLM_of_forall (p : ModelParams) (x : DengueState)
    (i : Fin 14) {L : DengueState →L[ℝ] ℝ}
    (hL : ∀ v : DengueState, L v =
      genericJacobian p x i 0 * v 0 + genericJacobian p x i 1 * v 1 +
      genericJacobian p x i 2 * v 2 + genericJacobian p x i 3 * v 3 +
      genericJacobian p x i 4 * v 4 + genericJacobian p x i 5 * v 5 +
      genericJacobian p x i 6 * v 6 + genericJacobian p x i 7 * v 7 +
      genericJacobian p x i 8 * v 8 + genericJacobian p x i 9 * v 9 +
      genericJacobian p x i 10 * v 10 + genericJacobian p x i 11 * v 11 +
      genericJacobian p x i 12 * v 12 + genericJacobian p x i 13 * v 13) :
    L = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (genericJacobianCLM p x) := by
  ext v
  rw [hL v, ← genericJacobianCLM_coord]

private lemma hasFDerivAt_vecQuot (c : ℝ) (j k₁ k₂ : Fin 14) {x : DengueState}
    (hM : vectorPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ (c * (y j * (y k₁ + y k₂))) / vectorPop y)
      ((vectorPop x)⁻¹ •
        (c • (x j • (EuclideanSpace.proj (𝕜 := ℝ) k₁ + EuclideanSpace.proj (𝕜 := ℝ) k₂) +
          (x k₁ + x k₂) • EuclideanSpace.proj (𝕜 := ℝ) j)) +
        (-(c * (x j * (x k₁ + x k₂))) / vectorPop x ^ 2) •
          (EuclideanSpace.proj (𝕜 := ℝ) 10 + EuclideanSpace.proj (𝕜 := ℝ) 11 +
            EuclideanSpace.proj (𝕜 := ℝ) 12 + EuclideanSpace.proj (𝕜 := ℝ) 13)) x := by
  have hP : ∀ idx, HasFDerivAt (fun y : DengueState ↦ y idx) (EuclideanSpace.proj (𝕜 := ℝ) idx) x :=
    fun idx ↦ hasFDerivAt_coord idx x
  have hnum := (hasFDerivAt_const c x).mul ((hP j).mul ((hP k₁).add (hP k₂)))
  refine (hasFDerivAt_quot hnum (hasFDerivAt_vectorPop_at x) hM).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  ring

private lemma hasFDerivAt_row0 (p : ModelParams) {x : DengueState} (hM : vectorPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (genericJacobianCLM p x)) x := by
  have hP : ∀ j, HasFDerivAt (fun y : DengueState ↦ y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j ↦ hasFDerivAt_coord j x
  have hnum := (hasFDerivAt_const p.α x).mul
    ((hP 0).mul (((hP 11).add (hP 12)).add ((hasFDerivAt_const (2 : ℝ) x).mul (hP 13))))
  have hq := hasFDerivAt_quot hnum (hasFDerivAt_vectorPop_at x) hM
  have htot := ((hasFDerivAt_const p.ΛN x).sub hq).sub ((hasFDerivAt_const p.μ x).mul (hP 0))
  have hfn : (fun y : DengueState ↦ vectorField p y 0) =
      fun y ↦ p.ΛN - (p.α * (y 0 * (y 11 + y 12 + 2 * y 13))) / vectorPop y - p.μ * y 0 := by
    ext y; simp only [vectorField_0]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 0 fun v ↦ ?_)
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply,
    jacAV, jacAU, jacAUV, vectorPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  have hM' : x 10 + x 11 + x 12 + x 13 ≠ 0 := by rwa [vectorPop_def] at hM
  field_simp [hM']
  ring

private lemma hasFDerivAt_row1 (p : ModelParams) {x : DengueState} (hM : vectorPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (genericJacobianCLM p x)) x := by
  have htot := (hasFDerivAt_vecQuot p.α 0 11 13 hM).sub
    ((hasFDerivAt_const p.γbar x).mul (hasFDerivAt_coord 1 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 1) =
      fun y ↦ (p.α * (y 0 * (y 11 + y 13))) / vectorPop y - p.γbar * y 1 := by
    ext y; simp only [vectorField_1]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 1 fun v ↦ ?_)
  have hM' : x 10 + x 11 + x 12 + x 13 ≠ 0 := by rwa [vectorPop_def] at hM
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply, jacA1, jacAU2, vectorPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp; field_simp [hM']; ring

private lemma hasFDerivAt_row2 (p : ModelParams) {x : DengueState} (hM : vectorPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 2)
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).comp (genericJacobianCLM p x)) x := by
  have htot := (hasFDerivAt_vecQuot p.α 0 12 13 hM).sub
    ((hasFDerivAt_const p.γbar x).mul (hasFDerivAt_coord 2 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 2) =
      fun y ↦ (p.α * (y 0 * (y 12 + y 13))) / vectorPop y - p.γbar * y 2 := by
    ext y; simp only [vectorField_2]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 2 fun v ↦ ?_)
  have hM' : x 10 + x 11 + x 12 + x 13 ≠ 0 := by rwa [vectorPop_def] at hM
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply, jacA2, jacAU1, vectorPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp; field_simp [hM']; ring

private lemma hasFDerivAt_row3 (p : ModelParams) (x : DengueState) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 3)
      ((EuclideanSpace.proj (𝕜 := ℝ) 3).comp (genericJacobianCLM p x)) x := by
  have htot := ((hasFDerivAt_const p.γ x).mul (hasFDerivAt_coord 1 x)).sub
    ((hasFDerivAt_const p.νbar x).mul (hasFDerivAt_coord 3 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 3) = fun y ↦ p.γ * y 1 - p.νbar * y 3 := by
    ext y; exact vectorField_3 p y
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 3 fun v ↦ ?_)
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  ring

private lemma hasFDerivAt_row4 (p : ModelParams) (x : DengueState) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 4)
      ((EuclideanSpace.proj (𝕜 := ℝ) 4).comp (genericJacobianCLM p x)) x := by
  have htot := ((hasFDerivAt_const p.γ x).mul (hasFDerivAt_coord 2 x)).sub
    ((hasFDerivAt_const p.νbar x).mul (hasFDerivAt_coord 4 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 4) = fun y ↦ p.γ * y 2 - p.νbar * y 4 := by
    ext y; exact vectorField_4 p y
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 4 fun v ↦ ?_)
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  ring

private lemma hasFDerivAt_row5 (p : ModelParams) {x : DengueState} (hM : vectorPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 5)
      ((EuclideanSpace.proj (𝕜 := ℝ) 5).comp (genericJacobianCLM p x)) x := by
  have htot := (((hasFDerivAt_const p.ν x).mul (hasFDerivAt_coord 3 x)).sub
    (hasFDerivAt_vecQuot p.σ 5 12 13 hM)).sub
    ((hasFDerivAt_const p.μ x).mul (hasFDerivAt_coord 5 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 5) =
      fun y ↦ p.ν * y 3 - (p.σ * (y 5 * (y 12 + y 13))) / vectorPop y - p.μ * y 5 := by
    ext y; simp only [vectorField_5]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 5 fun v ↦ ?_)
  have hM' : x 10 + x 11 + x 12 + x 13 ≠ 0 := by rwa [vectorPop_def] at hM
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply, jacA2, jacAU1, vectorPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp; field_simp [hM']; ring

private lemma hasFDerivAt_row6 (p : ModelParams) {x : DengueState} (hM : vectorPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 6)
      ((EuclideanSpace.proj (𝕜 := ℝ) 6).comp (genericJacobianCLM p x)) x := by
  have htot := (((hasFDerivAt_const p.ν x).mul (hasFDerivAt_coord 4 x)).sub
    (hasFDerivAt_vecQuot p.σ 6 11 13 hM)).sub
    ((hasFDerivAt_const p.μ x).mul (hasFDerivAt_coord 6 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 6) =
      fun y ↦ p.ν * y 4 - (p.σ * (y 6 * (y 11 + y 13))) / vectorPop y - p.μ * y 6 := by
    ext y; simp only [vectorField_6]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 6 fun v ↦ ?_)
  have hM' : x 10 + x 11 + x 12 + x 13 ≠ 0 := by rwa [vectorPop_def] at hM
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply, jacA1, jacAU2, vectorPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp; field_simp [hM']; ring

private lemma hasFDerivAt_row7 (p : ModelParams) {x : DengueState} (hM : vectorPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 7)
      ((EuclideanSpace.proj (𝕜 := ℝ) 7).comp (genericJacobianCLM p x)) x := by
  have htot := (hasFDerivAt_vecQuot p.σ 5 12 13 hM).sub
    ((hasFDerivAt_const p.δbar x).mul (hasFDerivAt_coord 7 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 7) =
      fun y ↦ (p.σ * (y 5 * (y 12 + y 13))) / vectorPop y - p.δbar * y 7 := by
    ext y; simp only [vectorField_7]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 7 fun v ↦ ?_)
  have hM' : x 10 + x 11 + x 12 + x 13 ≠ 0 := by rwa [vectorPop_def] at hM
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply, jacA2, jacAU1, vectorPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp; field_simp [hM']; ring

private lemma hasFDerivAt_row8 (p : ModelParams) {x : DengueState} (hM : vectorPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 8)
      ((EuclideanSpace.proj (𝕜 := ℝ) 8).comp (genericJacobianCLM p x)) x := by
  have htot := (hasFDerivAt_vecQuot p.σ 6 11 13 hM).sub
    ((hasFDerivAt_const p.δbar x).mul (hasFDerivAt_coord 8 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 8) =
      fun y ↦ (p.σ * (y 6 * (y 11 + y 13))) / vectorPop y - p.δbar * y 8 := by
    ext y; simp only [vectorField_8]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 8 fun v ↦ ?_)
  have hM' : x 10 + x 11 + x 12 + x 13 ≠ 0 := by rwa [vectorPop_def] at hM
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply, jacA1, jacAU2, vectorPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp; field_simp [hM']; ring

private lemma hasFDerivAt_row9 (p : ModelParams) (x : DengueState) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 9)
      ((EuclideanSpace.proj (𝕜 := ℝ) 9).comp (genericJacobianCLM p x)) x := by
  have htot := ((hasFDerivAt_const p.γ x).mul
    ((hasFDerivAt_coord 7 x).add (hasFDerivAt_coord 8 x))).sub
    ((hasFDerivAt_const p.μ x).mul (hasFDerivAt_coord 9 x))
  have hfn : (fun y : DengueState ↦ vectorField p y 9) =
      fun y ↦ p.γ * (y 7 + y 8) - p.μ * y 9 := by
    ext y; exact vectorField_9 p y
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 9 fun v ↦ ?_)
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  ring

private lemma hasFDerivAt_row10 (p : ModelParams) {x : DengueState} (hN : humanPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 10)
      ((EuclideanSpace.proj (𝕜 := ℝ) 10).comp (genericJacobianCLM p x)) x := by
  have hP : ∀ j, HasFDerivAt (fun y : DengueState ↦ y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j ↦ hasFDerivAt_coord j x
  have hnum := (hasFDerivAt_const p.β x).mul
    ((hP 10).mul ((((hP 1).add (hP 2)).add (hP 7)).add (hP 8)))
  have hq := hasFDerivAt_quot hnum (hasFDerivAt_humanPop_at x) hN
  have htot := ((hasFDerivAt_const p.ΛM x).sub hq).sub ((hasFDerivAt_const p.κ x).mul (hP 10))
  have hfn : (fun y : DengueState ↦ vectorField p y 10) =
      fun y ↦ p.ΛM - (p.β * (y 10 * (y 1 + y 2 + y 7 + y 8))) / humanPop y - p.κ * y 10 := by
    ext y; simp only [vectorField_10]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 10 fun v ↦ ?_)
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply,
    jacAI, jacAN, humanPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  have hN' : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 ≠ 0 := by
    rwa [humanPop_def] at hN
  field_simp [hN']
  ring

private lemma hasFDerivAt_row11 (p : ModelParams) {x : DengueState} (hN : humanPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 11)
      ((EuclideanSpace.proj (𝕜 := ℝ) 11).comp (genericJacobianCLM p x)) x := by
  have hP : ∀ j, HasFDerivAt (fun y : DengueState ↦ y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j ↦ hasFDerivAt_coord j x
  have hnum := (hasFDerivAt_const p.β x).mul
    (((hP 10).mul ((hP 1).add (hP 8))).sub ((hP 11).mul ((hP 2).add (hP 7))))
  have hq := hasFDerivAt_quot hnum (hasFDerivAt_humanPop_at x) hN
  have htot := hq.sub ((hasFDerivAt_const p.κ x).mul (hP 11))
  have hfn : (fun y : DengueState ↦ vectorField p y 11) =
      fun y ↦ (p.β * (y 10 * (y 1 + y 8) - y 11 * (y 2 + y 7))) / humanPop y - p.κ * y 11 := by
    ext y; simp only [vectorField_11]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 11 fun v ↦ ?_)
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply,
    jacAUV1, jacAI1, jacAI2, humanPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  have hN' : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 ≠ 0 := by
    rwa [humanPop_def] at hN
  field_simp [hN']
  ring

private lemma hasFDerivAt_row12 (p : ModelParams) {x : DengueState} (hN : humanPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 12)
      ((EuclideanSpace.proj (𝕜 := ℝ) 12).comp (genericJacobianCLM p x)) x := by
  have hP : ∀ j, HasFDerivAt (fun y : DengueState ↦ y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j ↦ hasFDerivAt_coord j x
  have hnum := (hasFDerivAt_const p.β x).mul
    (((hP 10).mul ((hP 2).add (hP 7))).sub ((hP 12).mul ((hP 1).add (hP 8))))
  have hq := hasFDerivAt_quot hnum (hasFDerivAt_humanPop_at x) hN
  have htot := hq.sub ((hasFDerivAt_const p.κ x).mul (hP 12))
  have hfn : (fun y : DengueState ↦ vectorField p y 12) =
      fun y ↦ (p.β * (y 10 * (y 2 + y 7) - y 12 * (y 1 + y 8))) / humanPop y - p.κ * y 12 := by
    ext y; simp only [vectorField_12]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 12 fun v ↦ ?_)
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply,
    jacAUV2, jacAI1, jacAI2, humanPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  have hN' : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 ≠ 0 := by
    rwa [humanPop_def] at hN
  field_simp [hN']
  ring

private lemma hasFDerivAt_row13 (p : ModelParams) {x : DengueState} (hN : humanPop x ≠ 0) :
    HasFDerivAt (fun y : DengueState ↦ vectorField p y 13)
      ((EuclideanSpace.proj (𝕜 := ℝ) 13).comp (genericJacobianCLM p x)) x := by
  have hP : ∀ j, HasFDerivAt (fun y : DengueState ↦ y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j ↦ hasFDerivAt_coord j x
  have hnum := (hasFDerivAt_const p.β x).mul
    (((hP 11).mul ((hP 2).add (hP 7))).add ((hP 12).mul ((hP 1).add (hP 8))))
  have hq := hasFDerivAt_quot hnum (hasFDerivAt_humanPop_at x) hN
  have htot := hq.sub ((hasFDerivAt_const p.κ x).mul (hP 13))
  have hfn : (fun y : DengueState ↦ vectorField p y 13) =
      fun y ↦ (p.β * (y 11 * (y 2 + y 7) + y 12 * (y 1 + y 8))) / humanPop y - p.κ * y 13 := by
    ext y; simp only [vectorField_13]; ring
  rw [hfn]
  refine htot.congr_fderiv (eq_comp_genericJacobianCLM_of_forall p x 13 fun v ↦ ?_)
  simp only [genericJacobian, genericJacobianRow, Matrix.of_apply,
    jacAVV, jacAI1, jacAI2, humanPop_def,
    sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  dsimp
  have hN' : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 ≠ 0 := by
    rwa [humanPop_def] at hN
  field_simp [hN']
  ring

/-- **Exact Fréchet derivative of `vectorField` (`Sec:Appendix1`)**:
At every state `x` with `humanPop x ≠ 0` and `vectorPop x ≠ 0`, `vectorField p` is Fréchet
differentiable with derivative `genericJacobianCLM p x`. -/
theorem hasFDerivAt_vectorField_eq_genericJacobian (p : ModelParams) {x : DengueState}
    (hN : humanPop x ≠ 0) (hM : vectorPop x ≠ 0) :
    HasFDerivAt (vectorField p) (genericJacobianCLM p x) x := by
  have hrow : ∀ i : Fin 14,
      HasFDerivAt (fun y : DengueState ↦ vectorField p y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (genericJacobianCLM p x)) x := by
    intro i
    fin_cases i
    · exact hasFDerivAt_row0 p hM
    · exact hasFDerivAt_row1 p hM
    · exact hasFDerivAt_row2 p hM
    · exact hasFDerivAt_row3 p x
    · exact hasFDerivAt_row4 p x
    · exact hasFDerivAt_row5 p hM
    · exact hasFDerivAt_row6 p hM
    · exact hasFDerivAt_row7 p hM
    · exact hasFDerivAt_row8 p hM
    · exact hasFDerivAt_row9 p x
    · exact hasFDerivAt_row10 p hN
    · exact hasFDerivAt_row11 p hN
    · exact hasFDerivAt_row12 p hN
    · exact hasFDerivAt_row13 p hN
  have hpi : HasFDerivAt (fun y : DengueState ↦ fun i : Fin 14 ↦ vectorField p y i)
      ((EuclideanSpace.equiv (Fin 14) ℝ).toContinuousLinearMap.comp (genericJacobianCLM p x)) x :=
    hasFDerivAt_pi.2 hrow
  have hcomp := (EuclideanSpace.equiv (Fin 14) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  rfl

/-- Exact Fréchet derivative `fderiv` of `vectorField p` at any state `x` with
`humanPop x ≠ 0` and `vectorPop x ≠ 0`. -/
theorem fderiv_vectorField_eq_genericJacobian (p : ModelParams) {x : DengueState}
    (hN : humanPop x ≠ 0) (hM : vectorPop x ≠ 0) :
    fderiv ℝ (vectorField p) x = genericJacobianCLM p x :=
  (hasFDerivAt_vectorField_eq_genericJacobian p hN hM).fderiv

end Papers.arxiv_2601_07403
