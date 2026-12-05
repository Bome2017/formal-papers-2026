module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Liu and Jianliang Qian, "High-order
   WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations",
   arXiv:2608.01304 (v1), https://arxiv.org/abs/2608.01304. Dedicated to the public domain
   (2026) under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2608_01304.GeneralizedEikonal

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Line-Wise Newton Iteration, Tridiagonal Jacobians, and Boundary Extrapolation

Formalization of Section 3.1 (`\label{h9}` through `\label{h16}`) of Yuan Liu and Jianliang Qian,
*High-order WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi
equations* (`arXiv:2608.01304v1`): first-order differences, column/row residuals, tridiagonal
Newton Jacobians and Fréchet derivatives, strict row diagonal dominance, Thomas pivot positivity,
Varah $\ell_\infty$ bounds, $O(M)/O(N)$ flop counts, Eikonal specializations, and boundary
extrapolation.

## Main declarations

* `Papers.arxiv_2608_01304.firstOrderDiffXMinus`,
  `Papers.arxiv_2608_01304.firstOrderDiffXPlus`,
  `Papers.arxiv_2608_01304.firstOrderDiffYMinus`,
  `Papers.arxiv_2608_01304.firstOrderDiffYPlus`,
  `Papers.arxiv_2608_01304.gridDiffXMinus`, `Papers.arxiv_2608_01304.gridDiffXPlus`,
  `Papers.arxiv_2608_01304.gridDiffYMinus`, `Papers.arxiv_2608_01304.gridDiffYPlus`,
  `Papers.arxiv_2608_01304.lfResidual2D_eq_firstOrder_lfNumHam`.
* `Papers.arxiv_2608_01304.transposeGrid`,
  `Papers.arxiv_2608_01304.lfResidual2D_transposeGrid`,
  `Papers.arxiv_2608_01304.extractColumn`, `Papers.arxiv_2608_01304.replaceColumn`,
  `Papers.arxiv_2608_01304.extractRow`, `Papers.arxiv_2608_01304.replaceRow`,
  `Papers.arxiv_2608_01304.colNeighborLeft`, `Papers.arxiv_2608_01304.colNeighborRight`.
* `Papers.arxiv_2608_01304.colResidualComponent`, `Papers.arxiv_2608_01304.colResidualVec`,
  `Papers.arxiv_2608_01304.colResidualVec_apply_eq_lfCellStencilResidual`,
  `Papers.arxiv_2608_01304.colResidualVec_apply_eq_lfResidual2D`,
  `Papers.arxiv_2608_01304.literalColResidualComponent`,
  `Papers.arxiv_2608_01304.literalColResidualVec`,
  `Papers.arxiv_2608_01304.literalColResidual_ne_lfResidual2D`.
* `Papers.arxiv_2608_01304.colJacobianDiag`, `Papers.arxiv_2608_01304.colJacobianSubdiag`,
  `Papers.arxiv_2608_01304.colJacobianSuperdiag`, `Papers.arxiv_2608_01304.colNewtonJacobian`,
  `Papers.arxiv_2608_01304.hasFDerivAt_colResidualVec`,
  `Papers.arxiv_2608_01304.hasDerivAt_colResidualVec_update`,
  `Papers.arxiv_2608_01304.alphaY_div_le_rowDomMargin_colNewtonJacobian`,
  `Papers.arxiv_2608_01304.isStrictlyRowDiagDominant_colNewtonJacobian`,
  `Papers.arxiv_2608_01304.thomasPivots_pos_colNewtonJacobian`,
  `Papers.arxiv_2608_01304.det_pos_colNewtonJacobian`,
  `Papers.arxiv_2608_01304.isUnit_colNewtonJacobian`, `Papers.arxiv_2608_01304.colNewtonStep`,
  `Papers.arxiv_2608_01304.colNewtonStep_eq_sub_inv_mulVec`,
  `Papers.arxiv_2608_01304.colNewtonJacobian_mulVec_sub_colNewtonStep`,
  `Papers.arxiv_2608_01304.norm_colNewtonStep_sub_le`,
  `Papers.arxiv_2608_01304.colNewton_thomasFlopCount_le`,
  `Papers.arxiv_2608_01304.hasFDerivAt_colResidualVec_generalizedEikonal2D`,
  `Papers.arxiv_2608_01304.colNewton_stability_generalizedEikonal2D`,
  `Papers.arxiv_2608_01304.colNewton_stability_regEikonal2D`.
* `Papers.arxiv_2608_01304.rowResidualVec`,
  `Papers.arxiv_2608_01304.rowResidualVec_apply_eq_lfResidual2D`,
  `Papers.arxiv_2608_01304.rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.hasFDerivAt_rowResidualVec`,
  `Papers.arxiv_2608_01304.hasDerivAt_rowResidualVec_update`,
  `Papers.arxiv_2608_01304.alphaX_div_le_rowDomMargin_rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.isStrictlyRowDiagDominant_rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.thomasPivots_pos_rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.det_pos_rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.isUnit_rowNewtonJacobian`, `Papers.arxiv_2608_01304.rowNewtonStep`,
  `Papers.arxiv_2608_01304.rowNewtonStep_eq_sub_inv_mulVec`,
  `Papers.arxiv_2608_01304.rowNewtonJacobian_mulVec_sub_rowNewtonStep`,
  `Papers.arxiv_2608_01304.norm_rowNewtonStep_sub_le`,
  `Papers.arxiv_2608_01304.rowNewton_thomasFlopCount_le`,
  `Papers.arxiv_2608_01304.hasFDerivAt_rowResidualVec_generalizedEikonal2D`,
  `Papers.arxiv_2608_01304.literalRowJacobian`,
  `Papers.arxiv_2608_01304.exists_singular_literal_h15_jacobian`.
* `Papers.arxiv_2608_01304.boundaryExtrap`, `Papers.arxiv_2608_01304.boundaryExtrap_eq_add_abs`,
  `Papers.arxiv_2608_01304.boundaryExtrap_linear_of_le`,
  `Papers.arxiv_2608_01304.le_boundaryExtrap_right`,
  `Papers.arxiv_2608_01304.le_boundaryExtrap_extrap`,
  `Papers.arxiv_2608_01304.boundaryExtrap_const`,
  `Papers.arxiv_2608_01304.applyColEndsExtrap`,
  `Papers.arxiv_2608_01304.applyAllColBoundaryExtrap`,
  `Papers.arxiv_2608_01304.applyRowEndsExtrap`,
  `Papers.arxiv_2608_01304.applyAllRowBoundaryExtrap`,
  `Papers.arxiv_2608_01304.lineNewtonJacobian_fin4_witness`.

## Source correspondence

`report_staticHJ_arxiv.tex` (Section 3.1, lines 228–323):
`\label{h9}` (`firstOrderDiff*`, `gridDiff*`, `lfResidual2D_eq_firstOrder_lfNumHam`),
`\label{h10_0}`–`\label{h11}` (`colResidualComponent`, `colResidualVec`),
`\label{h12}`–`\label{h13}` (`colNewtonJacobian`, `colNewtonStep`, `hasFDerivAt_colResidualVec`),
`\label{h14}`–`\label{h15}` (`rowNewtonJacobian`, `rowNewtonStep`, `hasFDerivAt_rowResidualVec`),
`\label{h16}` (`boundaryExtrap`, `apply*Extrap`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_01304

/-! ### 1. First-Order Finite Differences (`\label{h9}`) -/

section FirstOrderDifferences

variable (Δx Δy tC tW tE tS tN : ℝ)

/-- First-order backward $x$-difference $(T_x)^- = (T_C - T_W) / \Delta x$. -/
noncomputable def firstOrderDiffXMinus (Δx tC tW : ℝ) : ℝ := (tC - tW) / Δx
lemma firstOrderDiffXMinus_def : firstOrderDiffXMinus Δx tC tW = (tC - tW) / Δx := rfl
@[simp, grind =] lemma firstOrderDiffXMinus_apply :
    firstOrderDiffXMinus Δx tC tW = (tC - tW) / Δx := rfl
/-- First-order forward $x$-difference $(T_x)^+ = (T_E - T_C) / \Delta x$. -/
noncomputable def firstOrderDiffXPlus (Δx tC tE : ℝ) : ℝ := (tE - tC) / Δx
lemma firstOrderDiffXPlus_def : firstOrderDiffXPlus Δx tC tE = (tE - tC) / Δx := rfl
@[simp, grind =] lemma firstOrderDiffXPlus_apply :
    firstOrderDiffXPlus Δx tC tE = (tE - tC) / Δx := rfl
/-- First-order backward $y$-difference $(T_y)^- = (T_C - T_S) / \Delta y$. -/
noncomputable def firstOrderDiffYMinus (Δy tC tS : ℝ) : ℝ := (tC - tS) / Δy
lemma firstOrderDiffYMinus_def : firstOrderDiffYMinus Δy tC tS = (tC - tS) / Δy := rfl
@[simp, grind =] lemma firstOrderDiffYMinus_apply :
    firstOrderDiffYMinus Δy tC tS = (tC - tS) / Δy := rfl
/-- First-order forward $y$-difference $(T_y)^+ = (T_N - T_C) / \Delta y$. -/
noncomputable def firstOrderDiffYPlus (Δy tC tN : ℝ) : ℝ := (tN - tC) / Δy
lemma firstOrderDiffYPlus_def : firstOrderDiffYPlus Δy tC tN = (tN - tC) / Δy := rfl
@[simp, grind =] lemma firstOrderDiffYPlus_apply :
    firstOrderDiffYPlus Δy tC tN = (tN - tC) / Δy := rfl

section GridDiffs
variable {M N : ℕ} (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N)
/-- Grid backward $x$-difference $(T_x)^-_{i,j}$. -/
noncomputable def gridDiffXMinus (hi₀ : 0 < i.1) : ℝ :=
  firstOrderDiffXMinus Δx (T i j) (T ⟨i.1 - 1, by omega⟩ j)
lemma gridDiffXMinus_def (hi₀ : 0 < i.1) :
    gridDiffXMinus Δx T i j hi₀ = firstOrderDiffXMinus Δx (T i j) (T ⟨i.1 - 1, by omega⟩ j) := rfl
@[simp, grind =] lemma gridDiffXMinus_apply (hi₀ : 0 < i.1) :
    gridDiffXMinus Δx T i j hi₀ = (T i j - T ⟨i.1 - 1, by omega⟩ j) / Δx := rfl
/-- Grid forward $x$-difference $(T_x)^+_{i,j}$. -/
noncomputable def gridDiffXPlus (hi₁ : i.1 + 1 < M) : ℝ :=
  firstOrderDiffXPlus Δx (T i j) (T ⟨i.1 + 1, hi₁⟩ j)
lemma gridDiffXPlus_def (hi₁ : i.1 + 1 < M) :
    gridDiffXPlus Δx T i j hi₁ = firstOrderDiffXPlus Δx (T i j) (T ⟨i.1 + 1, hi₁⟩ j) := rfl
@[simp, grind =] lemma gridDiffXPlus_apply (hi₁ : i.1 + 1 < M) :
    gridDiffXPlus Δx T i j hi₁ = (T ⟨i.1 + 1, hi₁⟩ j - T i j) / Δx := rfl
/-- Grid backward $y$-difference $(T_y)^-_{i,j}$. -/
noncomputable def gridDiffYMinus (hj₀ : 0 < j.1) : ℝ :=
  firstOrderDiffYMinus Δy (T i j) (T i ⟨j.1 - 1, by omega⟩)
lemma gridDiffYMinus_def (hj₀ : 0 < j.1) :
    gridDiffYMinus Δy T i j hj₀ = firstOrderDiffYMinus Δy (T i j) (T i ⟨j.1 - 1, by omega⟩) := rfl
@[simp, grind =] lemma gridDiffYMinus_apply (hj₀ : 0 < j.1) :
    gridDiffYMinus Δy T i j hj₀ = (T i j - T i ⟨j.1 - 1, by omega⟩) / Δy := rfl
/-- Grid forward $y$-difference $(T_y)^+_{i,j}$. -/
noncomputable def gridDiffYPlus (hj₁ : j.1 + 1 < N) : ℝ :=
  firstOrderDiffYPlus Δy (T i j) (T i ⟨j.1 + 1, hj₁⟩)
lemma gridDiffYPlus_def (hj₁ : j.1 + 1 < N) :
    gridDiffYPlus Δy T i j hj₁ = firstOrderDiffYPlus Δy (T i j) (T i ⟨j.1 + 1, hj₁⟩) := rfl
@[simp, grind =] lemma gridDiffYPlus_apply (hj₁ : j.1 + 1 < N) :
    gridDiffYPlus Δy T i j hj₁ = (T i ⟨j.1 + 1, hj₁⟩ - T i j) / Δy := rfl
end GridDiffs

/-- Bridge between `lfResidual2D` and `lfNumHam` at first-order differences. -/
theorem lfResidual2D_eq_firstOrder_lfNumHam {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ)
    {αx αy Δx Δy : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (T f : Fin M → Fin N → ℝ)
    (i : Fin M) (j : Fin N) (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M)
    (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N) :
    lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ =
      lfNumHam (H i j) αx αy (gridDiffXPlus Δx T i j hi₁) (gridDiffXMinus Δx T i j hi₀)
        (gridDiffYPlus Δy T i j hj₁) (gridDiffYMinus Δy T i j hj₀) - f i j := by
  rw [lfResidual2D_apply, lfCellStencilResidual_eq_lfNumHam_firstOrder (H i j) hΔx hΔy]; rfl

end FirstOrderDifferences

/-! ### 2. Grid Transpose, Column/Row Extraction, and Stencil Neighbors -/

section GridSlices
variable {M N : ℕ}

/-- Coordinate transpose of a 2D grid `T : Fin M → Fin N → ℝ`. -/
def transposeGrid (T : Fin M → Fin N → ℝ) : Fin N → Fin M → ℝ := fun j i ↦ T i j
lemma transposeGrid_def (T : Fin M → Fin N → ℝ) : transposeGrid T = fun j i ↦ T i j := rfl
@[simp, grind =] lemma transposeGrid_apply (T : Fin M → Fin N → ℝ) (j : Fin N) (i : Fin M) :
    transposeGrid T j i = T i j := rfl
@[simp] lemma transposeGrid_transposeGrid (T : Fin M → Fin N → ℝ) :
    transposeGrid (transposeGrid T) = T := rfl
/-- Coordinate swap identity for `lfCellStencilResidual`. -/
theorem lfCellStencilResidual_swap (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tC tW tE tS tN : ℝ) :
    lfCellStencilResidual H αx αy Δx Δy fVal tC tW tE tS tN =
      lfCellStencilResidual (fun v u ↦ H u v) αy αx Δy Δx fVal tC tS tN tW tE := by
  simp only [lfCellStencilResidual_apply]; ring
/-- Transpose duality for `lfResidual2D`. -/
theorem lfResidual2D_transposeGrid (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (T f : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N)
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N) :
    lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ =
      lfResidual2D (fun c r v u ↦ H r c u v) αy αx Δy Δx
        (transposeGrid T) (transposeGrid f) j i hj₀ hj₁ hi₀ hi₁ := by
  simp only [lfResidual2D_apply, transposeGrid_apply]
  exact lfCellStencilResidual_swap (H i j) αx αy Δx Δy (f i j) (T i j)
    (T ⟨i.1 - 1, by omega⟩ j) (T ⟨i.1 + 1, hi₁⟩ j)
    (T i ⟨j.1 - 1, by omega⟩) (T i ⟨j.1 + 1, hj₁⟩)
/-- Interior vector $(T_{2,j}, \dots, T_{M-1,j})$ extracted from column `j`. -/
def extractColumn (T : Fin M → Fin N → ℝ) (j : Fin N) : Fin (M - 2) → ℝ :=
  fun k ↦ T ⟨k.1 + 1, by omega⟩ j
lemma extractColumn_def (T : Fin M → Fin N → ℝ) (j : Fin N) :
    extractColumn T j = fun k ↦ T ⟨k.1 + 1, by omega⟩ j := rfl
@[simp, grind =] lemma extractColumn_apply (T : Fin M → Fin N → ℝ) (j : Fin N)
    (k : Fin (M - 2)) : extractColumn T j k = T ⟨k.1 + 1, by omega⟩ j := rfl
/-- Replace the interior entries of column `j` in `T` by `Tcol : Fin (M - 2) → ℝ`. -/
def replaceColumn (T : Fin M → Fin N → ℝ) (j : Fin N) (Tcol : Fin (M - 2) → ℝ) :
    Fin M → Fin N → ℝ := fun i col ↦ if col = j then
  if h : 0 < i.1 ∧ i.1 + 1 < M then Tcol ⟨i.1 - 1, by omega⟩ else T i col else T i col
lemma replaceColumn_def (T : Fin M → Fin N → ℝ) (j : Fin N) (Tcol : Fin (M - 2) → ℝ) :
    replaceColumn T j Tcol = fun i col ↦ if col = j then
      if h : 0 < i.1 ∧ i.1 + 1 < M then Tcol ⟨i.1 - 1, by omega⟩ else T i col else T i col := rfl
@[simp, grind =] lemma replaceColumn_apply_interior (T : Fin M → Fin N → ℝ) (j : Fin N)
    (Tcol : Fin (M - 2) → ℝ) (k : Fin (M - 2)) :
    replaceColumn T j Tcol ⟨k.1 + 1, by omega⟩ j = Tcol k := by
  have hk : 0 < k.1 + 1 ∧ k.1 + 1 + 1 < M := ⟨Nat.succ_pos _, by have := k.isLt; omega⟩
  simp [replaceColumn_def, hk]
@[simp] lemma extractColumn_replaceColumn (T : Fin M → Fin N → ℝ) (j : Fin N)
    (Tcol : Fin (M - 2) → ℝ) : extractColumn (replaceColumn T j Tcol) j = Tcol := by
  ext k; simp [extractColumn_apply]
@[simp] lemma replaceColumn_extractColumn (T : Fin M → Fin N → ℝ) (j : Fin N) :
    replaceColumn T j (extractColumn T j) = T := by
  ext i col; rw [replaceColumn_def]; dsimp only; split_ifs with h0 h1
  · subst h0; simp [extractColumn_apply, show (⟨i.1 - 1 + 1, by omega⟩ : Fin M) = i from
      Fin.ext (by dsimp; omega)]
  · rfl
  · rfl
/-- Interior vector $(T_{i,2}, \dots, T_{i,N-1})$ extracted from row `i`. -/
def extractRow (T : Fin M → Fin N → ℝ) (i : Fin M) : Fin (N - 2) → ℝ :=
  extractColumn (transposeGrid T) i
lemma extractRow_def (T : Fin M → Fin N → ℝ) (i : Fin M) :
    extractRow T i = extractColumn (transposeGrid T) i := rfl
@[simp, grind =] lemma extractRow_apply (T : Fin M → Fin N → ℝ) (i : Fin M) (k : Fin (N - 2)) :
    extractRow T i k = T i ⟨k.1 + 1, by omega⟩ := rfl
/-- Replace the interior entries of row `i` in `T` by `Trow : Fin (N - 2) → ℝ`. -/
def replaceRow (T : Fin M → Fin N → ℝ) (i : Fin M) (Trow : Fin (N - 2) → ℝ) : Fin M → Fin N → ℝ :=
  transposeGrid (replaceColumn (transposeGrid T) i Trow)
lemma replaceRow_def (T : Fin M → Fin N → ℝ) (i : Fin M) (Trow : Fin (N - 2) → ℝ) :
    replaceRow T i Trow = transposeGrid (replaceColumn (transposeGrid T) i Trow) := rfl
@[simp, grind =] lemma replaceRow_apply_interior (T : Fin M → Fin N → ℝ) (i : Fin M)
    (Trow : Fin (N - 2) → ℝ) (k : Fin (N - 2)) :
    replaceRow T i Trow i ⟨k.1 + 1, by omega⟩ = Trow k := by
  rw [replaceRow_def, transposeGrid_apply, replaceColumn_apply_interior]
@[simp] lemma extractRow_replaceRow (T : Fin M → Fin N → ℝ) (i : Fin M) (Trow : Fin (N - 2) → ℝ) :
    extractRow (replaceRow T i Trow) i = Trow := by
  rw [extractRow_def, replaceRow_def, transposeGrid_transposeGrid, extractColumn_replaceColumn]
@[simp] lemma replaceRow_extractRow (T : Fin M → Fin N → ℝ) (i : Fin M) :
    replaceRow T i (extractRow T i) = T := by
  rw [replaceRow_def, extractRow_def, replaceColumn_extractColumn, transposeGrid_transposeGrid]
/-- Previous neighbor along an interior line (`tTop` at index `0`, else `Tcol (k - 1)`). -/
def colNeighborLeft (tTop : ℝ) (Tcol : Fin (M - 2) → ℝ) (k : Fin (M - 2)) : ℝ :=
  if h : 0 < k.1 then Tcol ⟨k.1 - 1, by omega⟩ else tTop
lemma colNeighborLeft_def (tTop : ℝ) (Tcol : Fin (M - 2) → ℝ) (k : Fin (M - 2)) :
    colNeighborLeft tTop Tcol k = if h : 0 < k.1 then Tcol ⟨k.1 - 1, by omega⟩ else tTop := rfl
@[simp] lemma colNeighborLeft_zero (tTop : ℝ) (Tcol : Fin (M - 2) → ℝ) (h : 0 < M - 2) :
    colNeighborLeft tTop Tcol ⟨0, h⟩ = tTop := by simp [colNeighborLeft_def]
/-- Left neighbor at a positive interior index `k` returns `Tcol ⟨k.1 - 1, _⟩`. -/
lemma colNeighborLeft_of_pos (tTop : ℝ) (Tcol : Fin (M - 2) → ℝ) {k : Fin (M - 2)}
    (hk : 0 < k.1) : colNeighborLeft tTop Tcol k = Tcol ⟨k.1 - 1, by omega⟩ := by
  simp [colNeighborLeft_def, hk]

/-- Left neighbor on `extractColumn T j` with top boundary `T 0 j` equals `T k j`. -/
lemma colNeighborLeft_extractColumn (T : Fin M → Fin N → ℝ) (j : Fin N) (k : Fin (M - 2)) :
    colNeighborLeft (T ⟨0, by have := k.isLt; omega⟩ j) (extractColumn T j) k =
      T ⟨k.1, by have := k.isLt; omega⟩ j := by
  rw [colNeighborLeft_def]; split_ifs with hk
  · simp [extractColumn_apply, show (⟨k.1 - 1 + 1, by have := k.isLt; omega⟩ : Fin M) =
      ⟨k.1, by have := k.isLt; omega⟩ from Fin.ext (by dsimp; omega)]
  · congr 1; exact Fin.ext (by dsimp; omega)
/-- Next neighbor along an interior line (`Tcol (k + 1)` when `k + 1 < M - 2`, else `tBot`). -/
def colNeighborRight (tBot : ℝ) (Tcol : Fin (M - 2) → ℝ) (k : Fin (M - 2)) : ℝ :=
  if h : k.1 + 1 < M - 2 then Tcol ⟨k.1 + 1, h⟩ else tBot
lemma colNeighborRight_def (tBot : ℝ) (Tcol : Fin (M - 2) → ℝ) (k : Fin (M - 2)) :
    colNeighborRight tBot Tcol k = if h : k.1 + 1 < M - 2 then Tcol ⟨k.1 + 1, h⟩ else tBot := rfl

/-- Right neighbor when `k.1 + 1 < M - 2` returns `Tcol ⟨k.1 + 1, hk⟩`. -/
lemma colNeighborRight_of_lt (tBot : ℝ) (Tcol : Fin (M - 2) → ℝ) {k : Fin (M - 2)}
    (hk : k.1 + 1 < M - 2) : colNeighborRight tBot Tcol k = Tcol ⟨k.1 + 1, hk⟩ := by
  simp [colNeighborRight_def, hk]

/-- Right neighbor at the last interior index returns `tBot`. -/
lemma colNeighborRight_last (tBot : ℝ) (Tcol : Fin (M - 2) → ℝ) {k : Fin (M - 2)}
    (hk : ¬ k.1 + 1 < M - 2) : colNeighborRight tBot Tcol k = tBot := by
  simp [colNeighborRight_def, hk]

/-- Right neighbor on `extractColumn T j` with bottom boundary `T (M - 1) j` equals `T (k + 2) j`.
-/
lemma colNeighborRight_extractColumn (T : Fin M → Fin N → ℝ) (j : Fin N) (k : Fin (M - 2)) :
    colNeighborRight (T ⟨M - 1, by have := k.isLt; omega⟩ j) (extractColumn T j) k =
      T ⟨k.1 + 2, by have := k.isLt; omega⟩ j := by
  rw [colNeighborRight_def]; split_ifs with hk
  · simp [extractColumn_apply]
  · congr 1; exact Fin.ext (by dsimp; have := k.isLt; omega)

end GridSlices

/-! ### 3. Column-Wise Nonlinear Residual (`\label{h10}`, `\label{h11}`) and Erratum -/

section ColumnResidual

section ColResDefs
variable (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tC tW tE tS tN : ℝ)

/-- Component residual $F_{i,j}(T^*_{i-1,j}, T^*_{i,j}, T^*_{i+1,j})$ using the
repaired $+(\alpha^x / \Delta x + \alpha^y / \Delta y) T^*_{i,j}$ sign. -/
noncomputable def colResidualComponent : ℝ :=
  H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) - αx * ((tE + tW) / (2 * Δx)) -
    αy * ((tN + tS) / (2 * Δy)) + (αx / Δx + αy / Δy) * tC - fVal
lemma colResidualComponent_def :
    colResidualComponent H αx αy Δx Δy fVal tC tW tE tS tN =
      H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) - αx * ((tE + tW) / (2 * Δx)) -
        αy * ((tN + tS) / (2 * Δy)) + (αx / Δx + αy / Δy) * tC - fVal := rfl
@[simp, grind =] lemma colResidualComponent_apply :
    colResidualComponent H αx αy Δx Δy fVal tC tW tE tS tN =
      H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) - αx * ((tE + tW) / (2 * Δx)) -
        αy * ((tN + tS) / (2 * Δy)) + (αx / Δx + αy / Δy) * tC - fVal := rfl
/-- Uncorrected column-residual component with negated diagonal term $-(\alpha^x / \Delta x +
\alpha^y / \Delta y) T^*_{i,j}$. -/
noncomputable def literalColResidualComponent : ℝ :=
  H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) - αx * ((tE + tW) / (2 * Δx)) -
    αy * ((tN + tS) / (2 * Δy)) - (αx / Δx + αy / Δy) * tC - fVal
lemma literalColResidualComponent_def :
    literalColResidualComponent H αx αy Δx Δy fVal tC tW tE tS tN =
      H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) - αx * ((tE + tW) / (2 * Δx)) -
        αy * ((tN + tS) / (2 * Δy)) - (αx / Δx + αy / Δy) * tC - fVal := rfl
@[simp, grind =] lemma literalColResidualComponent_apply :
    literalColResidualComponent H αx αy Δx Δy fVal tC tW tE tS tN =
      H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) - αx * ((tE + tW) / (2 * Δx)) -
        αy * ((tN + tS) / (2 * Δy)) - (αx / Δx + αy / Δy) * tC - fVal := rfl
end ColResDefs

/-- Exact equivalence between `colResidualComponent` and `lfCellStencilResidual`. -/
theorem colResidualComponent_eq_lfCellStencilResidual (H : ℝ → ℝ → ℝ)
    {αx αy Δx Δy : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (fVal tC tW tE tS tN : ℝ) :
    colResidualComponent H αx αy Δx Δy fVal tC tW tE tS tN =
      lfCellStencilResidual H αx αy Δx Δy fVal tC tW tE tS tN := by
  simp only [colResidualComponent_apply, lfCellStencilResidual_apply]; field_simp [hΔx, hΔy]; ring

section ColVecDefs
variable {M : ℕ} (Hcol : Fin (M - 2) → ℝ → ℝ → ℝ)
  (αx αy Δx Δy tTop tBot : ℝ) (tS tN fCol Tcol : Fin (M - 2) → ℝ)
/-- Column-wise interior residual vector $\mathbf{F}_j(\mathbf{T}_j)$. -/
noncomputable def colResidualVec : Fin (M - 2) → ℝ :=
  fun k ↦ colResidualComponent (Hcol k) αx αy Δx Δy (fCol k) (Tcol k)
    (colNeighborLeft tTop Tcol k) (colNeighborRight tBot Tcol k) (tS k) (tN k)
lemma colResidualVec_def : colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol = fun k ↦
    colResidualComponent (Hcol k) αx αy Δx Δy (fCol k) (Tcol k)
      (colNeighborLeft tTop Tcol k) (colNeighborRight tBot Tcol k) (tS k) (tN k) := rfl
@[simp, grind =] lemma colResidualVec_apply (k : Fin (M - 2)) :
    colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol k =
      colResidualComponent (Hcol k) αx αy Δx Δy (fCol k) (Tcol k)
        (colNeighborLeft tTop Tcol k) (colNeighborRight tBot Tcol k) (tS k) (tN k) := rfl
/-- Uncorrected column residual vector using `literalColResidualComponent`. -/
noncomputable def literalColResidualVec : Fin (M - 2) → ℝ :=
  fun k ↦ literalColResidualComponent (Hcol k) αx αy Δx Δy (fCol k) (Tcol k)
    (colNeighborLeft tTop Tcol k) (colNeighborRight tBot Tcol k) (tS k) (tN k)
lemma literalColResidualVec_def :
    literalColResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol = fun k ↦
      literalColResidualComponent (Hcol k) αx αy Δx Δy (fCol k) (Tcol k)
        (colNeighborLeft tTop Tcol k) (colNeighborRight tBot Tcol k) (tS k) (tN k) := rfl
@[simp, grind =] lemma literalColResidualVec_apply (k : Fin (M - 2)) :
    literalColResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol k =
      literalColResidualComponent (Hcol k) αx αy Δx Δy (fCol k) (Tcol k)
        (colNeighborLeft tTop Tcol k) (colNeighborRight tBot Tcol k) (tS k) (tN k) := rfl
end ColVecDefs

/-- Componentwise equivalence between `colResidualVec` and `lfCellStencilResidual`. -/
theorem colResidualVec_apply_eq_lfCellStencilResidual {M : ℕ}
    (Hcol : Fin (M - 2) → ℝ → ℝ → ℝ) (αx αy : ℝ) {Δx Δy : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (tTop tBot : ℝ) (tS tN fCol Tcol : Fin (M - 2) → ℝ) (k : Fin (M - 2)) :
    colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol k =
      lfCellStencilResidual (Hcol k) αx αy Δx Δy (fCol k) (Tcol k)
        (colNeighborLeft tTop Tcol k) (colNeighborRight tBot Tcol k) (tS k) (tN k) :=
  colResidualComponent_eq_lfCellStencilResidual (Hcol k) hΔx hΔy _ _ _ _ _ _
/-- Exact equivalence between `colResidualVec` on `extractColumn T j` and `lfResidual2D`. -/
theorem colResidualVec_apply_eq_lfResidual2D {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ)
    (αx αy : ℝ) {Δx Δy : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (T f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (j : Fin N) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N)
    (k : Fin (M - 2)) :
    colResidualVec (fun r ↦ H ⟨r.1 + 1, by omega⟩ j) αx αy Δx Δy
        (T ⟨0, by omega⟩ j) (T ⟨M - 1, by omega⟩ j)
        (fun r ↦ T ⟨r.1 + 1, by omega⟩ ⟨j.1 - 1, by omega⟩)
        (fun r ↦ T ⟨r.1 + 1, by omega⟩ ⟨j.1 + 1, hj₁⟩)
        (fun r ↦ f ⟨r.1 + 1, by omega⟩ j) (extractColumn T j) k =
      lfResidual2D H αx αy Δx Δy T f ⟨k.1 + 1, by omega⟩ j
        (Nat.succ_pos _) (by have := k.isLt; dsimp; omega) hj₀ hj₁ := by
  rw [colResidualVec_apply_eq_lfCellStencilResidual _ αx αy hΔx hΔy,
    colNeighborLeft_extractColumn, colNeighborRight_extractColumn, extractColumn_apply,
    lfResidual2D_apply]
  simp only [show (⟨(⟨k.1 + 1, by omega⟩ : Fin M).1 - 1, by omega⟩ : Fin M) =
      ⟨k.1, by have := k.isLt; omega⟩ from Fin.ext rfl,
    show (⟨(⟨k.1 + 1, by omega⟩ : Fin M).1 + 1, by have := k.isLt; dsimp; omega⟩ : Fin M) =
      ⟨k.1 + 2, by have := k.isLt; omega⟩ from Fin.ext rfl]
/-- Counterexample witnessing the diagonal sign discrepancy of `literalColResidualVec` on a
generalized Eikonal grid. -/
theorem literalColResidual_ne_lfResidual2D :
    let H : Fin 3 → Fin 3 → ℝ → ℝ → ℝ := fun _ _ ↦ generalizedEikonal2D (1 / 2) (1 / 4) 2
    let αx : ℝ := lfViscosityParam 2 (1 / 4); let αy : ℝ := lfViscosityParam 2 (1 / 8)
    let T : Fin 3 → Fin 3 → ℝ := fun i j ↦ (3 / 5 : ℝ) * (i : ℝ) + (4 / 5 : ℝ) * (j : ℝ)
    let f : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 3 / 4
    let rRep := colResidualVec (fun r ↦ H ⟨r.1 + 1, by omega⟩ 1) αx αy 1 1 (T 0 1) (T 2 1)
      (fun r ↦ T ⟨r.1 + 1, by omega⟩ 0) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 2)
      (fun r ↦ f ⟨r.1 + 1, by omega⟩ 1) (extractColumn T 1) 0
    let rLit := literalColResidualVec (fun r ↦ H ⟨r.1 + 1, by omega⟩ 1) αx αy 1 1 (T 0 1) (T 2 1)
      (fun r ↦ T ⟨r.1 + 1, by omega⟩ 0) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 2)
      (fun r ↦ f ⟨r.1 + 1, by omega⟩ 1) (extractColumn T 1) 0
    lfResidual2D H αx αy 1 1 T f 1 1 (by omega) (by omega) (by omega) (by omega) = 0 ∧
      rRep = 0 ∧
      rLit ≠ lfResidual2D H αx αy 1 1 T f 1 1 (by omega) (by omega) (by omega) (by omega) := by
  intro H αx αy T f rRep rLit
  have hres : lfResidual2D H αx αy 1 1 T f 1 1 (by omega) (by omega) (by omega) (by omega) = 0 := by
    simp only [lfResidual2D_apply, lfCellStencilResidual_apply, H, generalizedEikonal2D_apply, T, f]
    norm_num
  refine ⟨hres, by simpa [rRep] using (colResidualVec_apply_eq_lfResidual2D H αx αy one_ne_zero
    one_ne_zero T f (by omega) 1 (by omega) (by omega) 0).trans hres, ?_⟩
  rw [hres]
  have hL : colNeighborLeft (T 0 1) (extractColumn T 1) 0 = T 0 1 := by
    simpa using colNeighborLeft_extractColumn T 1 0
  have hR : colNeighborRight (T 2 1) (extractColumn T 1) 0 = T 2 1 := by
    simpa using colNeighborRight_extractColumn T 1 0
  simp only [rLit, literalColResidualVec_apply, literalColResidualComponent_apply, hL, hR,
    extractColumn_apply, H, generalizedEikonal2D_apply, αx, αy, lfViscosityParam_apply, T, f]
  norm_num

end ColumnResidual

/-! ### 4. Column-Wise Newton Jacobian (`\label{h13}`), Fréchet Derivative, and Thomas Solve -/

section ColumnJacobian

section ColJacDefs
variable (M : ℕ) (αx αy Δx Δy : ℝ) (Hu : Fin (M - 2) → ℝ)
/-- Diagonal vector $a_i = \alpha^x / \Delta x + \alpha^y / \Delta y$ of the column-wise Newton
Jacobian. -/
noncomputable def colJacobianDiag : Fin (M - 2) → ℝ := fun _ ↦ αx / Δx + αy / Δy
lemma colJacobianDiag_def : colJacobianDiag M αx αy Δx Δy = fun _ ↦ αx / Δx + αy / Δy := rfl
@[simp, grind =] lemma colJacobianDiag_apply (k : Fin (M - 2)) :
    colJacobianDiag M αx αy Δx Δy k = αx / Δx + αy / Δy := rfl
/-- Subdiagonal vector of the column-wise Jacobian, evaluating row `k + 1`. -/
noncomputable def colJacobianSubdiag (M : ℕ) (Δx αx : ℝ) (Hu : Fin (M - 2) → ℝ) :
    Fin ((M - 2) - 1) → ℝ := fun k ↦ -Hu ⟨k.1 + 1, by omega⟩ / (2 * Δx) - αx / (2 * Δx)
lemma colJacobianSubdiag_def : colJacobianSubdiag M Δx αx Hu =
    fun k ↦ -Hu ⟨k.1 + 1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := rfl
@[simp, grind =] lemma colJacobianSubdiag_apply (k : Fin ((M - 2) - 1)) :
    colJacobianSubdiag M Δx αx Hu k = -Hu ⟨k.1 + 1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := rfl
/-- Superdiagonal vector of the column-wise Jacobian, evaluating row `k`. -/
noncomputable def colJacobianSuperdiag (M : ℕ) (Δx αx : ℝ) (Hu : Fin (M - 2) → ℝ) :
    Fin ((M - 2) - 1) → ℝ := fun k ↦ Hu ⟨k.1, by omega⟩ / (2 * Δx) - αx / (2 * Δx)
lemma colJacobianSuperdiag_def : colJacobianSuperdiag M Δx αx Hu =
    fun k ↦ Hu ⟨k.1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := rfl
@[simp, grind =] lemma colJacobianSuperdiag_apply (k : Fin ((M - 2) - 1)) :
    colJacobianSuperdiag M Δx αx Hu k = Hu ⟨k.1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := rfl
/-- Tridiagonal column-wise Newton Jacobian $\nabla \mathbf{F}_j$. -/
noncomputable def colNewtonJacobian : Matrix (Fin (M - 2)) (Fin (M - 2)) ℝ :=
  Matrix.tridiag (M - 2) (colJacobianDiag M αx αy Δx Δy)
    (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu)
lemma colNewtonJacobian_def : colNewtonJacobian M αx αy Δx Δy Hu =
    Matrix.tridiag (M - 2) (colJacobianDiag M αx αy Δx Δy)
      (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu) := rfl
@[simp, grind =] lemma colNewtonJacobian_apply_self (k : Fin (M - 2)) :
    colNewtonJacobian M αx αy Δx Δy Hu k k = αx / Δx + αy / Δy := by
  rw [colNewtonJacobian_def, Matrix.tridiag_apply_self, colJacobianDiag_apply]
@[simp, grind =] lemma colNewtonJacobian_subdiag (k : Fin ((M - 2) - 1)) :
    colNewtonJacobian M αx αy Δx Δy Hu ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
      -Hu ⟨k.1 + 1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := by
  rw [colNewtonJacobian_def, Matrix.tridiag_subdiag, colJacobianSubdiag_apply]
@[simp, grind =] lemma colNewtonJacobian_superdiag (k : Fin ((M - 2) - 1)) :
    colNewtonJacobian M αx αy Δx Δy Hu ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      Hu ⟨k.1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := by
  rw [colNewtonJacobian_def, Matrix.tridiag_superdiag, colJacobianSuperdiag_apply]
/-- Column-wise Newton update $\mathbf{T}^{\mathrm{new}}_j = \mathbf{T}^{\mathrm{old}}_j -
(\nabla \mathbf{F}_j)^{-1} \mathbf{F}_j$ via `Matrix.thomasSolve`. -/
noncomputable def colNewtonStep (Tcol Fvec : Fin (M - 2) → ℝ) : Fin (M - 2) → ℝ :=
  Tcol - Matrix.thomasSolve (colJacobianDiag M αx αy Δx Δy)
    (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu) Fvec
lemma colNewtonStep_def (Tcol Fvec : Fin (M - 2) → ℝ) :
    colNewtonStep M αx αy Δx Δy Hu Tcol Fvec =
      Tcol - Matrix.thomasSolve (colJacobianDiag M αx αy Δx Δy)
        (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu) Fvec := rfl
@[simp, grind =] lemma colNewtonStep_apply (Tcol Fvec : Fin (M - 2) → ℝ) (k : Fin (M - 2)) :
    colNewtonStep M αx αy Δx Δy Hu Tcol Fvec k =
      Tcol k - Matrix.thomasSolve (colJacobianDiag M αx αy Δx Δy)
        (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu) Fvec k := rfl
end ColJacDefs

private noncomputable def projFin (M : ℕ) (k : Fin (M - 2)) : (Fin (M - 2) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M - 2) ↦ ℝ) k

private lemma hasFDerivAt_colResidualVec_row {M : ℕ} (Hcol : Fin (M - 2) → ℝ → ℝ → ℝ)
    (αx αy Δx Δy tTop tBot : ℝ) (tS tN fCol Tcol Hu : Fin (M - 2) → ℝ) (r : Fin (M - 2))
    (hH : HasDerivAt (fun u ↦ Hcol r u ((tN r - tS r) / (2 * Δy))) (Hu r)
      ((colNeighborRight tBot Tcol r - colNeighborLeft tTop Tcol r) / (2 * Δx))) :
    HasFDerivAt (fun x ↦ colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol x r)
      ((projFin M r).comp (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (colNewtonJacobian M αx αy Δx Δy Hu)))) Tcol := by
  let leftL := if h : 0 < r.1 then projFin M ⟨r.1 - 1, by omega⟩ else 0
  let rightL := if h : r.1 + 1 < M - 2 then projFin M ⟨r.1 + 1, h⟩ else 0
  have hL : HasFDerivAt (fun x ↦ colNeighborLeft tTop x r) leftL Tcol := by
    by_cases hr : 0 < r.1
    · simp only [leftL, hr, ↓reduceDIte]
      rw [show (fun x ↦ colNeighborLeft tTop x r) = projFin M ⟨r.1 - 1, by omega⟩ from
        funext fun x ↦ colNeighborLeft_of_pos tTop x hr]; exact (projFin M _).hasFDerivAt
    · simp only [leftL, hr, ↓reduceDIte]
      rw [show (fun x ↦ colNeighborLeft tTop x r) = fun _ ↦ tTop from
        funext fun x ↦ by simp [colNeighborLeft_def, hr]]; exact hasFDerivAt_const tTop Tcol
  have hR : HasFDerivAt (fun x ↦ colNeighborRight tBot x r) rightL Tcol := by
    by_cases hr : r.1 + 1 < M - 2
    · simp only [rightL, hr, ↓reduceDIte]
      rw [show (fun x ↦ colNeighborRight tBot x r) = projFin M ⟨r.1 + 1, hr⟩ from
        funext fun x ↦ colNeighborRight_of_lt tBot x hr]; exact (projFin M _).hasFDerivAt
    · simp only [rightL, hr, ↓reduceDIte]
      rw [show (fun x ↦ colNeighborRight tBot x r) = fun _ ↦ tBot from
        funext fun x ↦ colNeighborRight_last tBot x hr]; exact hasFDerivAt_const tBot Tcol
  have huSlope : HasFDerivAt
      (fun x ↦ (colNeighborRight tBot x r - colNeighborLeft tTop x r) / (2 * Δx))
      ((2 * Δx)⁻¹ • (rightL - leftL)) Tcol := by
    rw [show (fun x ↦ (colNeighborRight tBot x r - colNeighborLeft tTop x r) / (2 * Δx)) =
        (2 * Δx)⁻¹ • fun x ↦ colNeighborRight tBot x r - colNeighborLeft tTop x r from
      funext fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring]
    exact (hR.sub hL).const_smul (2 * Δx)⁻¹
  have hDiffX : HasFDerivAt
      (fun x ↦ αx * ((colNeighborRight tBot x r + colNeighborLeft tTop x r) / (2 * Δx)))
      ((αx * (2 * Δx)⁻¹) • (rightL + leftL)) Tcol := by
    rw [show (fun x ↦ αx * ((colNeighborRight tBot x r + colNeighborLeft tTop x r) / (2 * Δx))) =
        (αx * (2 * Δx)⁻¹) • fun x ↦ colNeighborRight tBot x r + colNeighborLeft tTop x r from
      funext fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring]
    exact (hR.add hL).const_smul (αx * (2 * Δx)⁻¹)
  have hCenter : HasFDerivAt (fun x : Fin (M - 2) → ℝ ↦ (αx / Δx + αy / Δy) * x r)
      ((αx / Δx + αy / Δy) • projFin M r) Tcol := by
    rw [show (fun x : Fin (M - 2) → ℝ ↦ (αx / Δx + αy / Δy) * x r) =
        (αx / Δx + αy / Δy) • projFin M r from
      funext fun x ↦ by simp only [Pi.smul_apply, projFin, ContinuousLinearMap.proj_apply,
        smul_eq_mul]]
    exact (projFin M r).hasFDerivAt.const_smul (αx / Δx + αy / Δy)
  have hTotal := ((((HasDerivAt.comp_hasFDerivAt Tcol hH huSlope).sub hDiffX).sub
      (hasFDerivAt_const (αy * ((tN r + tS r) / (2 * Δy))) Tcol)).add hCenter).sub
    (hasFDerivAt_const (fCol r) Tcol)
  rw [show (fun x ↦ colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol x r) =
      ((fun x ↦ Hcol r ((colNeighborRight tBot x r - colNeighborLeft tTop x r) / (2 * Δx))
          ((tN r - tS r) / (2 * Δy))) -
        (fun x ↦ αx * ((colNeighborRight tBot x r + colNeighborLeft tTop x r) / (2 * Δx))) -
        (fun _ ↦ αy * ((tN r + tS r) / (2 * Δy))) +
        (fun x ↦ (αx / Δx + αy / Δy) * x r) - fun _ ↦ fCol r) from
    funext fun x ↦ by simp only [colResidualVec_apply, colResidualComponent_apply,
      Pi.sub_apply, Pi.add_apply]]
  refine hTotal.congr_fderiv ?_; ext x
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, projFin, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, smul_eq_mul, colNewtonJacobian_def,
    Matrix.mulVec_tridiag_apply, colJacobianDiag_apply, colJacobianSubdiag_apply,
    colJacobianSuperdiag_apply, sub_zero]
  rw [show leftL x = if h : 0 < r.1 then x ⟨r.1 - 1, by omega⟩ else 0 from by
      by_cases hr : 0 < r.1 <;> simp [leftL, projFin, hr],
    show rightL x = if h : r.1 + 1 < M - 2 then x ⟨r.1 + 1, h⟩ else 0 from by
      by_cases hr : r.1 + 1 < M - 2 <;> simp [rightL, projFin, hr]]
  by_cases hr0 : 0 < r.1 <;> by_cases hr1 : r.1 + 1 < M - 2
  · have hsub : (⟨r.1 - 1 + 1, by omega⟩ : Fin (M - 2)) = r := Fin.ext (by dsimp; omega)
    simp only [hr0, hr1, ↓reduceDIte, hsub]; ring
  · have hsub : (⟨r.1 - 1 + 1, by omega⟩ : Fin (M - 2)) = r := Fin.ext (by dsimp; omega)
    simp only [hr0, hr1, ↓reduceDIte, hsub]; ring
  · simp only [hr0, hr1, ↓reduceDIte]; ring
  · simp only [hr0, hr1, ↓reduceDIte]; ring

/-- Exact Fréchet derivative of `colResidualVec` given by `colNewtonJacobian`. -/
theorem hasFDerivAt_colResidualVec {M : ℕ} (Hcol : Fin (M - 2) → ℝ → ℝ → ℝ)
    (αx αy Δx Δy tTop tBot : ℝ) (tS tN fCol Tcol Hu : Fin (M - 2) → ℝ)
    (hH : ∀ r : Fin (M - 2),
      HasDerivAt (fun u ↦ Hcol r u ((tN r - tS r) / (2 * Δy))) (Hu r)
        ((colNeighborRight tBot Tcol r - colNeighborLeft tTop Tcol r) / (2 * Δx))) :
    HasFDerivAt (colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (colNewtonJacobian M αx αy Δx Δy Hu)))
      Tcol :=
  hasFDerivAt_pi'' fun r ↦
    hasFDerivAt_colResidualVec_row Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol Hu r (hH r)
/-- Entrywise partial derivative of `colResidualVec` along `Function.update Tcol c`. -/
theorem hasDerivAt_colResidualVec_update {M : ℕ} (Hcol : Fin (M - 2) → ℝ → ℝ → ℝ)
    (αx αy Δx Δy tTop tBot : ℝ) (tS tN fCol Tcol Hu : Fin (M - 2) → ℝ) (r c : Fin (M - 2))
    (hH : HasDerivAt (fun u ↦ Hcol r u ((tN r - tS r) / (2 * Δy))) (Hu r)
      ((colNeighborRight tBot Tcol r - colNeighborLeft tTop Tcol r) / (2 * Δx))) :
    HasDerivAt
      (fun t ↦ colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol (Function.update Tcol c t) r)
      (colNewtonJacobian M αx αy Δx Δy Hu r c) (Tcol c) := by
  have hRow := hasFDerivAt_colResidualVec_row Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol Hu r hH
  rw [← Function.update_eq_self c Tcol] at hRow
  have hUpd : HasDerivAt (Function.update Tcol c) (Pi.single c (1 : ℝ)) (Tcol c) := by
    refine ((hasFDerivAt_update Tcol (i := c) (Tcol c)).hasDerivAt).congr_deriv ?_
    ext j; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]; split_ifs <;> simp
  refine (hRow.comp_hasDerivAt (Tcol c) hUpd).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, projFin, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  simp [Pi.single_apply]

section ColStability
variable {M : ℕ} {αx αy Δx Δy : ℝ} {Hu : Fin (M - 2) → ℝ}
variable (hM : 3 ≤ M) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαy : 0 < αy) (hHu : ∀ k, |Hu k| ≤ αx)
include hM hΔx hΔy hαy hHu

/-- Row diagonal-dominance margin $\alpha^y / \Delta y \le \mathrm{rowDomMargin}(\nabla
\mathbf{F}_j, k)$. -/
theorem alphaY_div_le_rowDomMargin_colNewtonJacobian (k : Fin (M - 2)) :
    αy / Δy ≤ (colNewtonJacobian M αx αy Δx Δy Hu).rowDomMargin k := by
  have hαx : 0 ≤ αx := (abs_nonneg (Hu ⟨0, by omega⟩)).trans (hHu ⟨0, by omega⟩)
  have hdiag_pos : 0 < αx / Δx + αy / Δy :=
    add_pos_of_nonneg_of_pos (div_nonneg hαx hΔx.le) (div_pos hαy hΔy)
  have h2dx : 0 < 2 * Δx := mul_pos two_pos hΔx; have hk_bd := abs_le.mp (hHu k)
  have hsub_nn : 0 ≤ (αx + Hu k) / (2 * Δx) := div_nonneg (by linarith) h2dx.le
  have hsup_nn : 0 ≤ (αx - Hu k) / (2 * Δx) := div_nonneg (by linarith) h2dx.le
  rw [colNewtonJacobian_def, Matrix.rowDomMargin_tridiag, colJacobianDiag_apply, Real.norm_eq_abs,
    abs_of_pos hdiag_pos]
  have h1 : (if h : 0 < k.1 then ‖colJacobianSubdiag M Δx αx Hu ⟨k.1 - 1, by omega⟩‖ else 0) ≤
      (αx + Hu k) / (2 * Δx) := by
    split_ifs with hk0
    · have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin (M - 2)) = k := Fin.ext (by dsimp; omega)
      rw [colJacobianSubdiag_apply, hidx, Real.norm_eq_abs,
        show -Hu k / (2 * Δx) - αx / (2 * Δx) = -((αx + Hu k) / (2 * Δx)) by ring,
        abs_neg, abs_of_nonneg hsub_nn]
    · exact hsub_nn
  have h2 : (if h : k.1 + 1 < M - 2 then ‖colJacobianSuperdiag M Δx αx Hu ⟨k.1, by omega⟩‖
      else 0) ≤ (αx - Hu k) / (2 * Δx) := by
    split_ifs with hk1
    · rw [colJacobianSuperdiag_apply, Real.norm_eq_abs,
        show Hu k / (2 * Δx) - αx / (2 * Δx) = -((αx - Hu k) / (2 * Δx)) by ring,
        abs_neg, abs_of_nonneg hsup_nn]
    · exact hsup_nn
  have hsum : (αx + Hu k) / (2 * Δx) + (αx - Hu k) / (2 * Δx) = αx / Δx := by
    field_simp [hΔx.ne']; ring
  linarith
/-- Strict row diagonal dominance of `colNewtonJacobian`. -/
theorem isStrictlyRowDiagDominant_colNewtonJacobian :
    (colNewtonJacobian M αx αy Δx Δy Hu).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (div_pos hαy hΔy)
    (alphaY_div_le_rowDomMargin_colNewtonJacobian hM hΔx hΔy hαy hHu)
/-- Strict positivity of all modified Thomas pivots of `colNewtonJacobian`. -/
theorem thomasPivots_pos_colNewtonJacobian (k : Fin (M - 2)) :
    0 < Matrix.thomasPivots (colJacobianDiag M αx αy Δx Δy)
      (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu) k := by
  have hdom := isStrictlyRowDiagDominant_colNewtonJacobian hM hΔx hΔy hαy hHu
  rw [colNewtonJacobian_def] at hdom
  have hαx : 0 ≤ αx := (abs_nonneg (Hu ⟨0, by omega⟩)).trans (hHu ⟨0, by omega⟩)
  exact Matrix.thomasPivots_pos_of_isStrictlyRowDiagDominant hdom (fun _ ↦ by
    rw [colJacobianDiag_apply]
    exact add_pos_of_nonneg_of_pos (div_nonneg hαx hΔx.le) (div_pos hαy hΔy)) k
/-- Strict positivity of `(colNewtonJacobian ...).det`. -/
theorem det_pos_colNewtonJacobian : 0 < (colNewtonJacobian M αx αy Δx Δy Hu).det := by
  have hdom := isStrictlyRowDiagDominant_colNewtonJacobian hM hΔx hΔy hαy hHu
  rw [colNewtonJacobian_def] at hdom ⊢
  have hαx : 0 ≤ αx := (abs_nonneg (Hu ⟨0, by omega⟩)).trans (hHu ⟨0, by omega⟩)
  exact Matrix.det_tridiag_pos_of_isStrictlyRowDiagDominant hdom fun _ ↦
    add_pos_of_nonneg_of_pos (div_nonneg hαx hΔx.le) (div_pos hαy hΔy)
/-- Nonsingularity (`IsUnit`) of `colNewtonJacobian`. -/
theorem isUnit_colNewtonJacobian : IsUnit (colNewtonJacobian M αx αy Δx Δy Hu) :=
  (isStrictlyRowDiagDominant_colNewtonJacobian hM hΔx hΔy hαy hHu).isUnit
/-- Equivalence between `colNewtonStep` and `Tcol - (colNewtonJacobian ...)⁻¹ *ᵥ Fvec`. -/
theorem colNewtonStep_eq_sub_inv_mulVec (Tcol Fvec : Fin (M - 2) → ℝ) :
    colNewtonStep M αx αy Δx Δy Hu Tcol Fvec =
      Tcol - (colNewtonJacobian M αx αy Δx Δy Hu)⁻¹ *ᵥ Fvec := by
  have hdom := isStrictlyRowDiagDominant_colNewtonJacobian hM hΔx hΔy hαy hHu
  rw [colNewtonStep_def, colNewtonJacobian_def] at *
  rw [Matrix.thomasSolve_eq_inv_mulVec_of_isStrictlyRowDiagDominant hdom Fvec]
/-- Linear system exactness: `colNewtonJacobian *ᵥ (Tcol - colNewtonStep ...) = Fvec`. -/
theorem colNewtonJacobian_mulVec_sub_colNewtonStep (Tcol Fvec : Fin (M - 2) → ℝ) :
    colNewtonJacobian M αx αy Δx Δy Hu *ᵥ (Tcol - colNewtonStep M αx αy Δx Δy Hu Tcol Fvec) =
      Fvec := by
  have hdom := isStrictlyRowDiagDominant_colNewtonJacobian hM hΔx hΔy hαy hHu
  rw [colNewtonStep_def, sub_sub_cancel, colNewtonJacobian_def] at *
  exact Matrix.tridiag_mulVec_thomasSolve_of_isStrictlyRowDiagDominant hdom Fvec
/-- Varah $\ell_\infty$ bound `‖colNewtonStep ... - Tcol‖ ≤ (Δy / αy) * ‖Fvec‖`. -/
theorem norm_colNewtonStep_sub_le (Tcol Fvec : Fin (M - 2) → ℝ) :
    ‖colNewtonStep M αx αy Δx Δy Hu Tcol Fvec - Tcol‖ ≤ (Δy / αy) * ‖Fvec‖ := by
  have hmargin := alphaY_div_le_rowDomMargin_colNewtonJacobian hM hΔx hΔy hαy hHu
  simp_rw [colNewtonJacobian_def] at hmargin
  rw [colNewtonStep_def, sub_sub_cancel_left, norm_neg, show Δy / αy = (αy / Δy)⁻¹ by
    field_simp [hΔy.ne', hαy.ne']]
  exact Matrix.norm_thomasSolve_le_of_pos_le_rowDomMargin (div_pos hαy hΔy) hmargin Fvec
end ColStability

/-- Linear $O(M)$ scalar operation count for one column-wise Thomas Newton solve. -/
theorem colNewton_thomasFlopCount_le (M : ℕ) : Matrix.thomasFlopCount (M - 2) ≤ 8 * M :=
  (Matrix.thomasFlopCount_le (M - 2)).trans (by omega)

end ColumnJacobian

/-! ### 5. Generalized Eikonal Specializations for Column-Wise Newton Solves -/

section ColumnGeneralizedEikonal

/-- Smooth-locus Fréchet differentiability of `colResidualVec` for `generalizedEikonal2D`. -/
theorem hasFDerivAt_colResidualVec_generalizedEikonal2D {M : ℕ}
    (v1 v2 Fval : Fin (M - 2) → ℝ) (αx αy Δx Δy tTop tBot : ℝ)
    (tS tN fCol Tcol : Fin (M - 2) → ℝ)
    (huv : ∀ r : Fin (M - 2),
      0 < ((colNeighborRight tBot Tcol r - colNeighborLeft tTop Tcol r) / (2 * Δx)) ^ 2 +
        ((tN r - tS r) / (2 * Δy)) ^ 2)
    (hlin : ∀ r : Fin (M - 2),
      1 - v1 r * ((colNeighborRight tBot Tcol r - colNeighborLeft tTop Tcol r) / (2 * Δx)) -
        v2 r * ((tN r - tS r) / (2 * Δy)) ≠ 0)
    (hF : ∀ r : Fin (M - 2), Fval r ≠ 0) :
    let Hu : Fin (M - 2) → ℝ := fun r ↦ generalizedEikonalDerivU (v1 r) (v2 r) (Fval r)
      ((colNeighborRight tBot Tcol r - colNeighborLeft tTop Tcol r) / (2 * Δx))
      ((tN r - tS r) / (2 * Δy))
    HasFDerivAt (colResidualVec (fun r ↦ generalizedEikonal2D (v1 r) (v2 r) (Fval r))
        αx αy Δx Δy tTop tBot tS tN fCol)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (colNewtonJacobian M αx αy Δx Δy Hu)))
      Tcol :=
  hasFDerivAt_colResidualVec _ αx αy Δx Δy tTop tBot tS tN fCol Tcol _ fun r ↦
    hasDerivAt_generalizedEikonal2D_u (huv r) (hlin r) (hF r)
/-- Stability of `colNewtonJacobian` / `colNewtonStep` for `generalizedEikonalDerivU` (`1 < α`). -/
theorem colNewton_stability_generalizedEikonal2D {M : ℕ}
    {v1 v2 Fval u v : Fin (M - 2) → ℝ} {α boundX αy Δx Δy : ℝ}
    (hM : 3 ≤ M) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαy : 0 < αy) (hα : 1 < α)
    (hb0 : 0 ≤ boundX) (hbound : ∀ k, |v1 k / Fval k| ≤ boundX) (hF : ∀ k, 0 < Fval k)
    (Tcol Fvec : Fin (M - 2) → ℝ) :
    let αx := lfViscosityParam α boundX
    let Hu : Fin (M - 2) → ℝ := fun k ↦ generalizedEikonalDerivU (v1 k) (v2 k) (Fval k) (u k) (v k)
    (colNewtonJacobian M αx αy Δx Δy Hu).IsStrictlyRowDiagDominant ∧
      (∀ k, 0 < Matrix.thomasPivots (colJacobianDiag M αx αy Δx Δy)
        (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu) k) ∧
      0 < (colNewtonJacobian M αx αy Δx Δy Hu).det ∧ IsUnit (colNewtonJacobian M αx αy Δx Δy Hu) ∧
      colNewtonStep M αx αy Δx Δy Hu Tcol Fvec =
        Tcol - (colNewtonJacobian M αx αy Δx Δy Hu)⁻¹ *ᵥ Fvec ∧
      ‖colNewtonStep M αx αy Δx Δy Hu Tcol Fvec - Tcol‖ ≤ (Δy / αy) * ‖Fvec‖ := by
  have hHu : ∀ k, |generalizedEikonalDerivU (v1 k) (v2 k) (Fval k) (u k) (v k)| ≤
      lfViscosityParam α boundX := fun k ↦
    (abs_generalizedEikonalDerivU_lt_lfViscosityParam hα hb0 (hbound k) (hF k)).le
  exact ⟨isStrictlyRowDiagDominant_colNewtonJacobian hM hΔx hΔy hαy hHu,
    thomasPivots_pos_colNewtonJacobian hM hΔx hΔy hαy hHu,
    det_pos_colNewtonJacobian hM hΔx hΔy hαy hHu, isUnit_colNewtonJacobian hM hΔx hΔy hαy hHu,
    colNewtonStep_eq_sub_inv_mulVec hM hΔx hΔy hαy hHu Tcol Fvec,
    norm_colNewtonStep_sub_le hM hΔx hΔy hαy hHu Tcol Fvec⟩
/-- Unconditional stability of `colNewtonJacobian` / `colNewtonStep` using `regEikonalDerivU δ`. -/
theorem colNewton_stability_regEikonal2D {M : ℕ}
    {v1 v2 Fval u v : Fin (M - 2) → ℝ} {δ α boundX αy Δx Δy : ℝ}
    (hM : 3 ≤ M) (hδ : 0 < δ) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαy : 0 < αy) (hα : 1 < α)
    (hb0 : 0 ≤ boundX) (hbound : ∀ k, |v1 k / Fval k| ≤ boundX) (hF : ∀ k, 0 < Fval k)
    (Tcol Fvec : Fin (M - 2) → ℝ) :
    let αx := lfViscosityParam α boundX
    let Hu : Fin (M - 2) → ℝ := fun k ↦ regEikonalDerivU δ (v1 k) (v2 k) (Fval k) (u k) (v k)
    (colNewtonJacobian M αx αy Δx Δy Hu).IsStrictlyRowDiagDominant ∧
      (∀ k, 0 < Matrix.thomasPivots (colJacobianDiag M αx αy Δx Δy)
        (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu) k) ∧
      0 < (colNewtonJacobian M αx αy Δx Δy Hu).det ∧ IsUnit (colNewtonJacobian M αx αy Δx Δy Hu) ∧
      ‖colNewtonStep M αx αy Δx Δy Hu Tcol Fvec - Tcol‖ ≤ (Δy / αy) * ‖Fvec‖ := by
  have hHu : ∀ k, |regEikonalDerivU δ (v1 k) (v2 k) (Fval k) (u k) (v k)| ≤
      lfViscosityParam α boundX := fun k ↦
    (abs_regEikonalDerivU_lt_lfViscosityParam hδ hα hb0 (hbound k) (hF k)).le
  exact ⟨isStrictlyRowDiagDominant_colNewtonJacobian hM hΔx hΔy hαy hHu,
    thomasPivots_pos_colNewtonJacobian hM hΔx hΔy hαy hHu,
    det_pos_colNewtonJacobian hM hΔx hΔy hαy hHu, isUnit_colNewtonJacobian hM hΔx hΔy hαy hHu,
    norm_colNewtonStep_sub_le hM hΔx hΔy hαy hHu Tcol Fvec⟩

end ColumnGeneralizedEikonal

/-! ### 6. Row-Wise Residual, Jacobian (`\label{h15}`), Step (`\label{h14}`), and Erratum -/

section RowNewton

section RowDefs
variable {N : ℕ} (Hrow : Fin (N - 2) → ℝ → ℝ → ℝ)
  (αx αy Δx Δy tLeft tRight : ℝ) (tW tE fRow Trow : Fin (N - 2) → ℝ)
/-- Row-wise interior residual vector $\mathbf{F}_i(\mathbf{T}_i)$ via transpose duality. -/
noncomputable def rowResidualVec : Fin (N - 2) → ℝ :=
  colResidualVec (fun k v u ↦ Hrow k u v) αy αx Δy Δx tLeft tRight tW tE fRow Trow
lemma rowResidualVec_def : rowResidualVec Hrow αx αy Δx Δy tLeft tRight tW tE fRow Trow =
    colResidualVec (fun k v u ↦ Hrow k u v) αy αx Δy Δx tLeft tRight tW tE fRow Trow := rfl
@[simp, grind =] lemma rowResidualVec_apply (k : Fin (N - 2)) :
    rowResidualVec Hrow αx αy Δx Δy tLeft tRight tW tE fRow Trow k =
      colResidualComponent (Hrow k) αx αy Δx Δy (fRow k) (Trow k) (tW k) (tE k)
        (colNeighborLeft tLeft Trow k) (colNeighborRight tRight Trow k) := by
  rw [rowResidualVec_def, colResidualVec_apply]; simp only [colResidualComponent_apply]; ring
end RowDefs

/-- Componentwise equivalence between `rowResidualVec` on `extractRow T i` and `lfResidual2D`. -/
theorem rowResidualVec_apply_eq_lfResidual2D {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ)
    (αx αy : ℝ) {Δx Δy : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (T f : Fin M → Fin N → ℝ) (hN : 3 ≤ N) (i : Fin M) (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M)
    (k : Fin (N - 2)) :
    rowResidualVec (fun c ↦ H i ⟨c.1 + 1, by omega⟩) αx αy Δx Δy
        (T i ⟨0, by omega⟩) (T i ⟨N - 1, by omega⟩)
        (fun c ↦ T ⟨i.1 - 1, by omega⟩ ⟨c.1 + 1, by omega⟩)
        (fun c ↦ T ⟨i.1 + 1, hi₁⟩ ⟨c.1 + 1, by omega⟩)
        (fun c ↦ f i ⟨c.1 + 1, by omega⟩) (extractRow T i) k =
      lfResidual2D H αx αy Δx Δy T f i ⟨k.1 + 1, by omega⟩
        hi₀ hi₁ (Nat.succ_pos _) (by have := k.isLt; dsimp; omega) := by
  rw [rowResidualVec_def, extractRow_def,
    lfResidual2D_transposeGrid H αx αy Δx Δy T f i ⟨k.1 + 1, by omega⟩
      hi₀ hi₁ (Nat.succ_pos _) (by have := k.isLt; dsimp; omega)]
  exact colResidualVec_apply_eq_lfResidual2D (fun c r v u ↦ H r c u v) αy αx hΔy hΔx
    (transposeGrid T) (transposeGrid f) hN i hi₀ hi₁ k

section RowJacDefs
variable (N : ℕ) (αx αy Δx Δy : ℝ) (Hv : Fin (N - 2) → ℝ)
/-- Repaired row-wise tridiagonal Newton Jacobian $\nabla \mathbf{F}_i$ with off-diagonal
diffusion $\alpha^y / (2\Delta y)$. -/
noncomputable def rowNewtonJacobian : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ :=
  colNewtonJacobian N αy αx Δy Δx Hv
lemma rowNewtonJacobian_def : rowNewtonJacobian N αx αy Δx Δy Hv =
    colNewtonJacobian N αy αx Δy Δx Hv := rfl
@[simp, grind =] lemma rowNewtonJacobian_apply_self (k : Fin (N - 2)) :
    rowNewtonJacobian N αx αy Δx Δy Hv k k = αx / Δx + αy / Δy := by
  rw [rowNewtonJacobian_def, colNewtonJacobian_apply_self, add_comm]
@[simp, grind =] lemma rowNewtonJacobian_subdiag (k : Fin ((N - 2) - 1)) :
    rowNewtonJacobian N αx αy Δx Δy Hv ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
      -Hv ⟨k.1 + 1, by omega⟩ / (2 * Δy) - αy / (2 * Δy) := by
  rw [rowNewtonJacobian_def, colNewtonJacobian_subdiag]
@[simp, grind =] lemma rowNewtonJacobian_superdiag (k : Fin ((N - 2) - 1)) :
    rowNewtonJacobian N αx αy Δx Δy Hv ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      Hv ⟨k.1, by omega⟩ / (2 * Δy) - αy / (2 * Δy) := by
  rw [rowNewtonJacobian_def, colNewtonJacobian_superdiag]
/-- Row-wise Newton update $\mathbf{T}^{\mathrm{new}}_i = \mathbf{T}^{\mathrm{old}}_i -
(\nabla \mathbf{F}_i)^{-1} \mathbf{F}_i$ via `Matrix.thomasSolve`. -/
noncomputable def rowNewtonStep (Trow Fvec : Fin (N - 2) → ℝ) : Fin (N - 2) → ℝ :=
  Trow - Matrix.thomasSolve (colJacobianDiag N αy αx Δy Δx)
    (colJacobianSubdiag N Δy αy Hv) (colJacobianSuperdiag N Δy αy Hv) Fvec
lemma rowNewtonStep_def (Trow Fvec : Fin (N - 2) → ℝ) :
    rowNewtonStep N αx αy Δx Δy Hv Trow Fvec =
      Trow - Matrix.thomasSolve (colJacobianDiag N αy αx Δy Δx)
        (colJacobianSubdiag N Δy αy Hv) (colJacobianSuperdiag N Δy αy Hv) Fvec := rfl
@[simp, grind =] lemma rowNewtonStep_apply (Trow Fvec : Fin (N - 2) → ℝ) (k : Fin (N - 2)) :
    rowNewtonStep N αx αy Δx Δy Hv Trow Fvec k =
      Trow k - Matrix.thomasSolve (colJacobianDiag N αy αx Δy Δx)
        (colJacobianSubdiag N Δy αy Hv) (colJacobianSuperdiag N Δy αy Hv) Fvec k := rfl
end RowJacDefs

/-- Exact Fréchet derivative of `rowResidualVec` given by `rowNewtonJacobian`. -/
theorem hasFDerivAt_rowResidualVec {N : ℕ} (Hrow : Fin (N - 2) → ℝ → ℝ → ℝ)
    (αx αy Δx Δy tLeft tRight : ℝ) (tW tE fRow Trow Hv : Fin (N - 2) → ℝ)
    (hH : ∀ r : Fin (N - 2),
      HasDerivAt (fun v ↦ Hrow r ((tE r - tW r) / (2 * Δx)) v) (Hv r)
        ((colNeighborRight tRight Trow r - colNeighborLeft tLeft Trow r) / (2 * Δy))) :
    HasFDerivAt (rowResidualVec Hrow αx αy Δx Δy tLeft tRight tW tE fRow)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (rowNewtonJacobian N αx αy Δx Δy Hv)))
      Trow :=
  hasFDerivAt_colResidualVec (fun k v u ↦ Hrow k u v) αy αx Δy Δx tLeft tRight tW tE fRow Trow Hv hH
/-- Entrywise partial derivative of `rowResidualVec` along `Function.update Trow c`. -/
theorem hasDerivAt_rowResidualVec_update {N : ℕ} (Hrow : Fin (N - 2) → ℝ → ℝ → ℝ)
    (αx αy Δx Δy tLeft tRight : ℝ) (tW tE fRow Trow Hv : Fin (N - 2) → ℝ) (r c : Fin (N - 2))
    (hH : HasDerivAt (fun v ↦ Hrow r ((tE r - tW r) / (2 * Δx)) v) (Hv r)
      ((colNeighborRight tRight Trow r - colNeighborLeft tLeft Trow r) / (2 * Δy))) :
    HasDerivAt
      (fun t ↦ rowResidualVec Hrow αx αy Δx Δy tLeft tRight tW tE fRow (Function.update Trow c t) r)
      (rowNewtonJacobian N αx αy Δx Δy Hv r c) (Trow c) :=
  hasDerivAt_colResidualVec_update (fun k v u ↦ Hrow k u v) αy αx Δy Δx tLeft tRight tW tE fRow
    Trow Hv r c hH

section RowStability
variable {N : ℕ} {αx αy Δx Δy : ℝ} {Hv : Fin (N - 2) → ℝ}
variable (hN : 3 ≤ N) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαx : 0 < αx) (hHv : ∀ k, |Hv k| ≤ αy)
include hN hΔx hΔy hαx hHv
/-- Row diagonal-dominance margin $\alpha^x / \Delta x \le \mathrm{rowDomMargin}(\nabla
\mathbf{F}_i, k)$. -/
theorem alphaX_div_le_rowDomMargin_rowNewtonJacobian (k : Fin (N - 2)) :
    αx / Δx ≤ (rowNewtonJacobian N αx αy Δx Δy Hv).rowDomMargin k :=
  alphaY_div_le_rowDomMargin_colNewtonJacobian hN hΔy hΔx hαx hHv k
/-- Strict row diagonal dominance of `rowNewtonJacobian`. -/
theorem isStrictlyRowDiagDominant_rowNewtonJacobian :
    (rowNewtonJacobian N αx αy Δx Δy Hv).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_colNewtonJacobian hN hΔy hΔx hαx hHv
/-- Strict positivity of all modified Thomas pivots of `rowNewtonJacobian`. -/
theorem thomasPivots_pos_rowNewtonJacobian (k : Fin (N - 2)) :
    0 < Matrix.thomasPivots (colJacobianDiag N αy αx Δy Δx)
      (colJacobianSubdiag N Δy αy Hv) (colJacobianSuperdiag N Δy αy Hv) k :=
  thomasPivots_pos_colNewtonJacobian hN hΔy hΔx hαx hHv k
/-- Strict positivity of `(rowNewtonJacobian ...).det`. -/
theorem det_pos_rowNewtonJacobian : 0 < (rowNewtonJacobian N αx αy Δx Δy Hv).det :=
  det_pos_colNewtonJacobian hN hΔy hΔx hαx hHv
/-- Nonsingularity (`IsUnit`) of `rowNewtonJacobian`. -/
theorem isUnit_rowNewtonJacobian : IsUnit (rowNewtonJacobian N αx αy Δx Δy Hv) :=
  isUnit_colNewtonJacobian hN hΔy hΔx hαx hHv
/-- Equivalence between `rowNewtonStep` and `Trow - (rowNewtonJacobian ...)⁻¹ *ᵥ Fvec`. -/
theorem rowNewtonStep_eq_sub_inv_mulVec (Trow Fvec : Fin (N - 2) → ℝ) :
    rowNewtonStep N αx αy Δx Δy Hv Trow Fvec =
      Trow - (rowNewtonJacobian N αx αy Δx Δy Hv)⁻¹ *ᵥ Fvec :=
  colNewtonStep_eq_sub_inv_mulVec hN hΔy hΔx hαx hHv Trow Fvec
/-- Linear system exactness: `rowNewtonJacobian *ᵥ (Trow - rowNewtonStep ...) = Fvec`. -/
theorem rowNewtonJacobian_mulVec_sub_rowNewtonStep (Trow Fvec : Fin (N - 2) → ℝ) :
    rowNewtonJacobian N αx αy Δx Δy Hv *ᵥ (Trow - rowNewtonStep N αx αy Δx Δy Hv Trow Fvec) =
      Fvec :=
  colNewtonJacobian_mulVec_sub_colNewtonStep hN hΔy hΔx hαx hHv Trow Fvec
/-- Varah $\ell_\infty$ bound `‖rowNewtonStep ... - Trow‖ ≤ (Δx / αx) * ‖Fvec‖`. -/
theorem norm_rowNewtonStep_sub_le (Trow Fvec : Fin (N - 2) → ℝ) :
    ‖rowNewtonStep N αx αy Δx Δy Hv Trow Fvec - Trow‖ ≤ (Δx / αx) * ‖Fvec‖ :=
  norm_colNewtonStep_sub_le hN hΔy hΔx hαx hHv Trow Fvec
end RowStability

/-- Linear $O(N)$ scalar operation count for one row-wise Thomas Newton solve. -/
theorem rowNewton_thomasFlopCount_le (N : ℕ) : Matrix.thomasFlopCount (N - 2) ≤ 8 * N :=
  colNewton_thomasFlopCount_le N
/-- Smooth-locus Fréchet differentiability of `rowResidualVec` for `generalizedEikonal2D`. -/
theorem hasFDerivAt_rowResidualVec_generalizedEikonal2D {N : ℕ}
    (v1 v2 Fval : Fin (N - 2) → ℝ) (αx αy Δx Δy tLeft tRight : ℝ)
    (tW tE fRow Trow : Fin (N - 2) → ℝ)
    (huv : ∀ r : Fin (N - 2),
      0 < ((tE r - tW r) / (2 * Δx)) ^ 2 +
        ((colNeighborRight tRight Trow r - colNeighborLeft tLeft Trow r) / (2 * Δy)) ^ 2)
    (hlin : ∀ r : Fin (N - 2),
      1 - v1 r * ((tE r - tW r) / (2 * Δx)) -
        v2 r * ((colNeighborRight tRight Trow r - colNeighborLeft tLeft Trow r) / (2 * Δy)) ≠ 0)
    (hF : ∀ r : Fin (N - 2), Fval r ≠ 0) :
    let Hv : Fin (N - 2) → ℝ := fun r ↦ generalizedEikonalDerivV (v1 r) (v2 r) (Fval r)
      ((tE r - tW r) / (2 * Δx))
      ((colNeighborRight tRight Trow r - colNeighborLeft tLeft Trow r) / (2 * Δy))
    HasFDerivAt (rowResidualVec (fun r ↦ generalizedEikonal2D (v1 r) (v2 r) (Fval r))
        αx αy Δx Δy tLeft tRight tW tE fRow)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (rowNewtonJacobian N αx αy Δx Δy Hv)))
      Trow :=
  hasFDerivAt_rowResidualVec _ αx αy Δx Δy tLeft tRight tW tE fRow Trow _ fun r ↦
    hasDerivAt_generalizedEikonal2D_v (huv r) (hlin r) (hF r)
/-- Uncorrected row-wise Jacobian with off-diagonal diffusion `αx / (2 * Δy)`. -/
noncomputable def literalRowJacobian (N : ℕ) (αx αy Δx Δy : ℝ) (Hv : Fin (N - 2) → ℝ) :
    Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ :=
  Matrix.tridiag (N - 2) (colJacobianDiag N αx αy Δx Δy)
    (colJacobianSubdiag N Δy αx Hv) (colJacobianSuperdiag N Δy αx Hv)
lemma literalRowJacobian_def (N : ℕ) (αx αy Δx Δy : ℝ) (Hv : Fin (N - 2) → ℝ) :
    literalRowJacobian N αx αy Δx Δy Hv =
      Matrix.tridiag (N - 2) (colJacobianDiag N αx αy Δx Δy)
        (colJacobianSubdiag N Δy αx Hv) (colJacobianSuperdiag N Δy αx Hv) := rfl
/-- Singular `2 × 2` counterexample witnessing `literalRowJacobian` degeneracy on
`generalizedEikonal2D` (`N = 4`,
`v = 0`, `F = 1`, `Δx = 4`, `Δy = 1`, `αx = 8 > 1`, `αy = 2 > 1`). -/
theorem exists_singular_literal_h15_jacobian :
    let αx : ℝ := lfViscosityParam 8 0; let αy : ℝ := lfViscosityParam 2 0
    let Hv : Fin 2 → ℝ := fun _ ↦ generalizedEikonalDerivV 0 0 1 1 0
    let Jlit := literalRowJacobian 4 αx αy 4 1 Hv
    let Jrep := rowNewtonJacobian 4 αx αy 4 1 Hv
    (1 + |(0 : ℝ) / 1| < αx) ∧ (1 + |(0 : ℝ) / 1| < αy) ∧
      HasDerivAt (fun t ↦ generalizedEikonal2D 0 0 1 1 t) (Hv 0) 0 ∧
      ¬ Jlit.IsStrictlyRowDiagDominant ∧ Jlit.det = 0 ∧
      Jrep.IsStrictlyRowDiagDominant ∧ 0 < Jrep.det := by
  intro αx αy Hv Jlit Jrep
  have hHv0 : Hv = fun _ ↦ (0 : ℝ) := by ext k; simp [Hv, generalizedEikonalDerivV_apply]
  have hHv_bd : ∀ k, |Hv k| ≤ αy := fun k ↦ by simp [hHv0, αy, lfViscosityParam_apply]
  refine ⟨one_add_abs_lt_lfViscosityParam (by norm_num) le_rfl (by norm_num),
    one_add_abs_lt_lfViscosityParam (by norm_num) le_rfl (by norm_num),
    hasDerivAt_generalizedEikonal2D_v (by norm_num) (by norm_num) one_ne_zero, fun hdom ↦ ?_, ?_,
    isStrictlyRowDiagDominant_rowNewtonJacobian (by omega) (by norm_num) one_pos
      (by norm_num [αx, lfViscosityParam_apply]) hHv_bd,
    det_pos_rowNewtonJacobian (by omega) (by norm_num) one_pos
      (by norm_num [αx, lfViscosityParam_apply]) hHv_bd⟩
  · have h0 := (Matrix.isStrictlyRowDiagDominant_tridiag_iff _ _ _).mp hdom 0
    simp only [colJacobianDiag_apply, colJacobianSuperdiag_apply, hHv0, αx, αy,
      lfViscosityParam_apply, Real.norm_eq_abs] at h0; norm_num at h0
  · rw [Matrix.det_fin_two,
      show Jlit 0 0 = colJacobianDiag 4 αx αy 4 1 0 from Matrix.tridiag_apply_self _ _ _ 0,
      show Jlit 1 1 = colJacobianDiag 4 αx αy 4 1 1 from Matrix.tridiag_apply_self _ _ _ 1,
      show Jlit 0 1 = colJacobianSuperdiag 4 1 αx Hv 0 from Matrix.tridiag_superdiag _ _ _ 0,
      show Jlit 1 0 = colJacobianSubdiag 4 1 αx Hv 0 from Matrix.tridiag_subdiag _ _ _ 0]
    simp only [colJacobianDiag_apply, colJacobianSuperdiag_apply, colJacobianSubdiag_apply, hHv0,
      αx, αy, lfViscosityParam_apply]; norm_num

end RowNewton

/-! ### 7. Boundary Linear Extrapolation (`\label{h16}`) -/

section BoundaryExtrapolation

/-- Outflow linear boundary extrapolation $\max(2 t_{\mathrm{near}} - t_{\mathrm{far}},
t_{\mathrm{far}})$. -/
def boundaryExtrap (tNear tFar : ℝ) : ℝ := max (2 * tNear - tFar) tFar
lemma boundaryExtrap_def (tNear tFar : ℝ) :
    boundaryExtrap tNear tFar = max (2 * tNear - tFar) tFar := rfl
@[simp, grind =] lemma boundaryExtrap_apply (tNear tFar : ℝ) :
    boundaryExtrap tNear tFar = max (2 * tNear - tFar) tFar := rfl
/-- Equivalent absolute-value form `boundaryExtrap tNear tFar = tNear + |tNear - tFar|`. -/
theorem boundaryExtrap_eq_add_abs (tNear tFar : ℝ) :
    boundaryExtrap tNear tFar = tNear + |tNear - tFar| := by
  rw [boundaryExtrap_apply]; rcases le_total tFar tNear with h | h
  · rw [max_eq_left (by linarith), abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (by linarith), abs_of_nonpos (sub_nonpos.mpr h)]; ring
/-- When `tFar ≤ tNear`, `boundaryExtrap` reduces to `2 * tNear - tFar`. -/
theorem boundaryExtrap_linear_of_le {tNear tFar : ℝ} (h : tFar ≤ tNear) :
    boundaryExtrap tNear tFar = 2 * tNear - tFar := by
  rw [boundaryExtrap_apply, max_eq_left (by linarith)]
/-- Lower bound `tFar ≤ boundaryExtrap tNear tFar`. -/
theorem le_boundaryExtrap_right (tNear tFar : ℝ) : tFar ≤ boundaryExtrap tNear tFar :=
  le_max_right _ _
/-- Lower bound `2 * tNear - tFar ≤ boundaryExtrap tNear tFar`. -/
theorem le_boundaryExtrap_extrap (tNear tFar : ℝ) : 2 * tNear - tFar ≤ boundaryExtrap tNear tFar :=
  le_max_left _ _
/-- Idempotence of `boundaryExtrap` on constant data. -/
theorem boundaryExtrap_const (t : ℝ) : boundaryExtrap t t = t := by
  rw [boundaryExtrap_eq_add_abs, sub_self, abs_zero, add_zero]

section GridBoundary
variable {M N : ℕ} (T : Fin M → Fin N → ℝ)
/-- Apply outflow boundary extrapolation at `i = 0` and `i = M - 1` of column `j`. -/
def applyColEndsExtrap (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) (j : Fin N) : Fin M → Fin N → ℝ :=
  fun i col ↦ if col = j then
    if i.1 = 0 then boundaryExtrap (T ⟨1, by omega⟩ j) (T ⟨2, by omega⟩ j)
    else if i.1 = M - 1 then boundaryExtrap (T ⟨M - 2, by omega⟩ j) (T ⟨M - 3, by omega⟩ j)
    else T i col else T i col
lemma applyColEndsExtrap_def (hM : 3 ≤ M) (j : Fin N) :
    applyColEndsExtrap hM T j = fun i col ↦ if col = j then
      if i.1 = 0 then boundaryExtrap (T ⟨1, by omega⟩ j) (T ⟨2, by omega⟩ j)
      else if i.1 = M - 1 then boundaryExtrap (T ⟨M - 2, by omega⟩ j) (T ⟨M - 3, by omega⟩ j)
      else T i col else T i col := rfl
@[simp] lemma applyColEndsExtrap_top (hM : 3 ≤ M) (j : Fin N) :
    applyColEndsExtrap hM T j ⟨0, by omega⟩ j =
      boundaryExtrap (T ⟨1, by omega⟩ j) (T ⟨2, by omega⟩ j) := by simp [applyColEndsExtrap_def]
@[simp] lemma applyColEndsExtrap_bot (hM : 3 ≤ M) (j : Fin N) :
    applyColEndsExtrap hM T j ⟨M - 1, by omega⟩ j =
      boundaryExtrap (T ⟨M - 2, by omega⟩ j) (T ⟨M - 3, by omega⟩ j) := by
  simp [applyColEndsExtrap_def, show M - 1 ≠ 0 by omega]
@[simp] lemma extractColumn_applyColEndsExtrap (hM : 3 ≤ M) (j col : Fin N) :
    extractColumn (applyColEndsExtrap hM T j) col = extractColumn T col := by
  ext k; have hne : k.1 + 1 ≠ M - 1 := by have := k.isLt; omega
  simp [extractColumn_apply, applyColEndsExtrap_def, hne]
/-- Apply outflow boundary extrapolation at `i = 0` and `i = M - 1` across all columns. -/
def applyAllColBoundaryExtrap (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) : Fin M → Fin N → ℝ :=
  fun i col ↦
    if i.1 = 0 then boundaryExtrap (T ⟨1, by omega⟩ col) (T ⟨2, by omega⟩ col)
    else if i.1 = M - 1 then boundaryExtrap (T ⟨M - 2, by omega⟩ col) (T ⟨M - 3, by omega⟩ col)
    else T i col
lemma applyAllColBoundaryExtrap_def (hM : 3 ≤ M) :
    applyAllColBoundaryExtrap hM T = fun i col ↦
      if i.1 = 0 then boundaryExtrap (T ⟨1, by omega⟩ col) (T ⟨2, by omega⟩ col)
      else if i.1 = M - 1 then boundaryExtrap (T ⟨M - 2, by omega⟩ col) (T ⟨M - 3, by omega⟩ col)
      else T i col := rfl
@[simp] lemma applyAllColBoundaryExtrap_top (hM : 3 ≤ M) (col : Fin N) :
    applyAllColBoundaryExtrap hM T ⟨0, by omega⟩ col =
      boundaryExtrap (T ⟨1, by omega⟩ col) (T ⟨2, by omega⟩ col) := by
  simp [applyAllColBoundaryExtrap_def]
@[simp] lemma applyAllColBoundaryExtrap_bot (hM : 3 ≤ M) (col : Fin N) :
    applyAllColBoundaryExtrap hM T ⟨M - 1, by omega⟩ col =
      boundaryExtrap (T ⟨M - 2, by omega⟩ col) (T ⟨M - 3, by omega⟩ col) := by
  simp [applyAllColBoundaryExtrap_def, show M - 1 ≠ 0 by omega]
@[simp] lemma extractColumn_applyAllColBoundaryExtrap (hM : 3 ≤ M) (col : Fin N) :
    extractColumn (applyAllColBoundaryExtrap hM T) col = extractColumn T col := by
  ext k; have hne : k.1 + 1 ≠ M - 1 := by have := k.isLt; omega
  simp [extractColumn_apply, applyAllColBoundaryExtrap_def, hne]
/-- Apply outflow boundary extrapolation at `j = 0` and `j = N - 1` of row `i`. -/
def applyRowEndsExtrap (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (i : Fin M) : Fin M → Fin N → ℝ :=
  transposeGrid (applyColEndsExtrap hN (transposeGrid T) i)
lemma applyRowEndsExtrap_def (hN : 3 ≤ N) (i : Fin M) :
    applyRowEndsExtrap hN T i = transposeGrid (applyColEndsExtrap hN (transposeGrid T) i) := rfl
@[simp] lemma applyRowEndsExtrap_left (hN : 3 ≤ N) (i : Fin M) :
    applyRowEndsExtrap hN T i i ⟨0, by omega⟩ =
      boundaryExtrap (T i ⟨1, by omega⟩) (T i ⟨2, by omega⟩) := by
  rw [applyRowEndsExtrap_def, transposeGrid_apply, applyColEndsExtrap_top]; rfl
@[simp] lemma applyRowEndsExtrap_right (hN : 3 ≤ N) (i : Fin M) :
    applyRowEndsExtrap hN T i i ⟨N - 1, by omega⟩ =
      boundaryExtrap (T i ⟨N - 2, by omega⟩) (T i ⟨N - 3, by omega⟩) := by
  rw [applyRowEndsExtrap_def, transposeGrid_apply, applyColEndsExtrap_bot]; rfl
@[simp] lemma extractRow_applyRowEndsExtrap (hN : 3 ≤ N) (i row : Fin M) :
    extractRow (applyRowEndsExtrap hN T i) row = extractRow T row := by
  rw [extractRow_def, applyRowEndsExtrap_def, transposeGrid_transposeGrid,
    extractColumn_applyColEndsExtrap, ← extractRow_def]
/-- Apply outflow boundary extrapolation at `j = 0` and `j = N - 1` across all rows. -/
def applyAllRowBoundaryExtrap (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) : Fin M → Fin N → ℝ :=
  transposeGrid (applyAllColBoundaryExtrap hN (transposeGrid T))
lemma applyAllRowBoundaryExtrap_def (hN : 3 ≤ N) :
    applyAllRowBoundaryExtrap hN T =
      transposeGrid (applyAllColBoundaryExtrap hN (transposeGrid T)) := rfl
@[simp] lemma applyAllRowBoundaryExtrap_left (hN : 3 ≤ N) (row : Fin M) :
    applyAllRowBoundaryExtrap hN T row ⟨0, by omega⟩ =
      boundaryExtrap (T row ⟨1, by omega⟩) (T row ⟨2, by omega⟩) := by
  rw [applyAllRowBoundaryExtrap_def, transposeGrid_apply, applyAllColBoundaryExtrap_top]; rfl
@[simp] lemma applyAllRowBoundaryExtrap_right (hN : 3 ≤ N) (row : Fin M) :
    applyAllRowBoundaryExtrap hN T row ⟨N - 1, by omega⟩ =
      boundaryExtrap (T row ⟨N - 2, by omega⟩) (T row ⟨N - 3, by omega⟩) := by
  rw [applyAllRowBoundaryExtrap_def, transposeGrid_apply, applyAllColBoundaryExtrap_bot]; rfl
@[simp] lemma extractRow_applyAllRowBoundaryExtrap (hN : 3 ≤ N) (row : Fin M) :
    extractRow (applyAllRowBoundaryExtrap hN T) row = extractRow T row := by
  rw [extractRow_def, applyAllRowBoundaryExtrap_def, transposeGrid_transposeGrid,
    extractColumn_applyAllColBoundaryExtrap, ← extractRow_def]
end GridBoundary
end BoundaryExtrapolation

/-! ### 8. Intended-Domain `4 × 4` Non-Vacuity Witness -/

section Witnesses

/-- Concrete `4 × 4` intended-domain witness for `generalizedEikonal2D` with `v ≡ (1/2, 1/4)` and
`F ≡ 2`, verifying exact residuals, smooth-locus Fréchet differentiability, strict row diagonal
dominance, positive Thomas pivots, Varah $\ell_\infty$ bounds, Newton updates, and outflow
boundary extrapolation. -/
theorem lineNewtonJacobian_fin4_witness :
    let H : Fin 4 → Fin 4 → ℝ → ℝ → ℝ := fun _ _ ↦ generalizedEikonal2D (1 / 2) (1 / 4) 2
    let αx : ℝ := lfViscosityParam 2 (1 / 4); let αy : ℝ := lfViscosityParam 2 (1 / 8)
    let T : Fin 4 → Fin 4 → ℝ := fun i j ↦ (3 / 5 : ℝ) * (i : ℝ) + (4 / 5 : ℝ) * (j : ℝ)
    let f : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 3 / 4
    let Tcol := extractColumn T 1; let Trow := extractRow T 1
    let Hu : Fin 2 → ℝ := fun _ ↦ generalizedEikonalDerivU (1 / 2) (1 / 4) 2 (3 / 5) (4 / 5)
    let Hv : Fin 2 → ℝ := fun _ ↦ generalizedEikonalDerivV (1 / 2) (1 / 4) 2 (3 / 5) (4 / 5)
    let Jcol := colNewtonJacobian 4 αx αy 1 1 Hu; let Jrow := rowNewtonJacobian 4 αx αy 1 1 Hv
    let pert : Fin 2 → ℝ := ![1, -2]
    colResidualVec (fun r ↦ H ⟨r.1 + 1, by omega⟩ 1) αx αy 1 1 (T 0 1) (T 3 1)
        (fun r ↦ T ⟨r.1 + 1, by omega⟩ 0) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 2)
        (fun r ↦ f ⟨r.1 + 1, by omega⟩ 1) Tcol = 0 ∧
      rowResidualVec (fun c ↦ H 1 ⟨c.1 + 1, by omega⟩) αx αy 1 1 (T 1 0) (T 1 3)
        (fun c ↦ T 0 ⟨c.1 + 1, by omega⟩) (fun c ↦ T 2 ⟨c.1 + 1, by omega⟩)
        (fun c ↦ f 1 ⟨c.1 + 1, by omega⟩) Trow = 0 ∧
      HasFDerivAt (colResidualVec (fun r ↦ H ⟨r.1 + 1, by omega⟩ 1) αx αy 1 1 (T 0 1) (T 3 1)
          (fun r ↦ T ⟨r.1 + 1, by omega⟩ 0) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 2)
          (fun r ↦ f ⟨r.1 + 1, by omega⟩ 1))
        (LinearMap.toContinuousLinearMap (Matrix.toLin' Jcol)) Tcol ∧
      HasFDerivAt (rowResidualVec (fun c ↦ H 1 ⟨c.1 + 1, by omega⟩) αx αy 1 1 (T 1 0) (T 1 3)
          (fun c ↦ T 0 ⟨c.1 + 1, by omega⟩) (fun c ↦ T 2 ⟨c.1 + 1, by omega⟩)
          (fun c ↦ f 1 ⟨c.1 + 1, by omega⟩))
        (LinearMap.toContinuousLinearMap (Matrix.toLin' Jrow)) Trow ∧
      Jcol.IsStrictlyRowDiagDominant ∧ Jrow.IsStrictlyRowDiagDominant ∧
      0 < Jcol.det ∧ 0 < Jrow.det ∧
      (∀ k, 0 < Matrix.thomasPivots (colJacobianDiag 4 αx αy 1 1)
        (colJacobianSubdiag 4 1 αx Hu) (colJacobianSuperdiag 4 1 αx Hu) k) ∧
      (∀ k, 0 < Matrix.thomasPivots (colJacobianDiag 4 αy αx 1 1)
        (colJacobianSubdiag 4 1 αy Hv) (colJacobianSuperdiag 4 1 αy Hv) k) ∧
      Jcol *ᵥ (Tcol - colNewtonStep 4 αx αy 1 1 Hu Tcol pert) = pert ∧
      Jrow *ᵥ (Trow - rowNewtonStep 4 αx αy 1 1 Hv Trow pert) = pert ∧
      ‖colNewtonStep 4 αx αy 1 1 Hu Tcol pert - Tcol‖ ≤ (1 / αy) * ‖pert‖ ∧
      ‖rowNewtonStep 4 αx αy 1 1 Hv Trow pert - Trow‖ ≤ (1 / αx) * ‖pert‖ ∧
      applyAllColBoundaryExtrap (by omega) T 3 1 = T 3 1 ∧
      applyAllRowBoundaryExtrap (by omega) T 1 3 = T 1 3 := by
  intro H αx αy T f Tcol Trow Hu Hv Jcol Jrow pert
  have hαx_pos : 0 < αx := by norm_num [αx, lfViscosityParam_apply]
  have hαy_pos : 0 < αy := by norm_num [αy, lfViscosityParam_apply]
  have hHu : ∀ k, |Hu k| ≤ αx := fun _ ↦
    abs_generalizedEikonalDerivU_le_lfViscosityParam (by norm_num) (by norm_num) (by norm_num)
      two_pos
  have hHv : ∀ k, |Hv k| ≤ αy := fun _ ↦
    abs_generalizedEikonalDerivV_le_lfViscosityParam (by norm_num) (by norm_num) (by norm_num)
      two_pos
  have hSlopeU : ∀ r : Fin 2,
      (colNeighborRight (T 3 1) Tcol r - colNeighborLeft (T 0 1) Tcol r) / (2 * 1) = 3 / 5 := by
    intro r
    rw [show colNeighborRight (T 3 1) Tcol r = T ⟨r.1 + 2, by omega⟩ 1 from by
        simpa [Tcol] using colNeighborRight_extractColumn T 1 r,
      show colNeighborLeft (T 0 1) Tcol r = T ⟨r.1, by omega⟩ 1 from by
        simpa [Tcol] using colNeighborLeft_extractColumn T 1 r]
    fin_cases r
    · simp [T]
    · simp [T]; norm_num
  have hSlopeV_row : ∀ c : Fin 2,
      (colNeighborRight (T 1 3) Trow c - colNeighborLeft (T 1 0) Trow c) / (2 * 1) = 4 / 5 := by
    intro c
    rw [show colNeighborRight (T 1 3) Trow c = T 1 ⟨c.1 + 2, by omega⟩ from by
        simpa [extractRow_def, Trow] using colNeighborRight_extractColumn (transposeGrid T) 1 c,
      show colNeighborLeft (T 1 0) Trow c = T 1 ⟨c.1, by omega⟩ from by
        simpa [extractRow_def, Trow] using colNeighborLeft_extractColumn (transposeGrid T) 1 c]
    fin_cases c
    · simp [T]
    · simp [T]; norm_num
  refine ⟨?_, ?_, ?_, ?_,
    isStrictlyRowDiagDominant_colNewtonJacobian (by omega) one_pos one_pos hαy_pos hHu,
    isStrictlyRowDiagDominant_rowNewtonJacobian (by omega) one_pos one_pos hαx_pos hHv,
    det_pos_colNewtonJacobian (by omega) one_pos one_pos hαy_pos hHu,
    det_pos_rowNewtonJacobian (by omega) one_pos one_pos hαx_pos hHv,
    thomasPivots_pos_colNewtonJacobian (by omega) one_pos one_pos hαy_pos hHu,
    thomasPivots_pos_rowNewtonJacobian (by omega) one_pos one_pos hαx_pos hHv,
    colNewtonJacobian_mulVec_sub_colNewtonStep (by omega) one_pos one_pos hαy_pos hHu Tcol pert,
    rowNewtonJacobian_mulVec_sub_rowNewtonStep (by omega) one_pos one_pos hαx_pos hHv Trow pert,
    norm_colNewtonStep_sub_le (by omega) one_pos one_pos hαy_pos hHu Tcol pert,
    norm_rowNewtonStep_sub_le (by omega) one_pos one_pos hαx_pos hHv Trow pert, ?_, ?_⟩
  · ext r
    rw [show colResidualVec (fun r ↦ H ⟨r.1 + 1, by omega⟩ 1) αx αy 1 1 (T 0 1) (T 3 1)
        (fun r ↦ T ⟨r.1 + 1, by omega⟩ 0) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 2)
        (fun r ↦ f ⟨r.1 + 1, by omega⟩ 1) Tcol r =
        lfResidual2D H αx αy 1 1 T f ⟨r.1 + 1, by omega⟩ 1
          (Nat.succ_pos _) (by have := r.isLt; dsimp; omega) (by omega) (by omega) from by
      simpa [Tcol] using colResidualVec_apply_eq_lfResidual2D H αx αy one_ne_zero one_ne_zero T f
        (by omega) 1 (by omega) (by omega) r]
    fin_cases r <;> simp [lfResidual2D_apply, lfCellStencilResidual_apply, H,
      generalizedEikonal2D_apply, T, f] <;> norm_num
  · ext c
    rw [show rowResidualVec (fun c ↦ H 1 ⟨c.1 + 1, by omega⟩) αx αy 1 1 (T 1 0) (T 1 3)
        (fun c ↦ T 0 ⟨c.1 + 1, by omega⟩) (fun c ↦ T 2 ⟨c.1 + 1, by omega⟩)
        (fun c ↦ f 1 ⟨c.1 + 1, by omega⟩) Trow c =
        lfResidual2D H αx αy 1 1 T f 1 ⟨c.1 + 1, by omega⟩
          (by omega) (by omega) (Nat.succ_pos _) (by have := c.isLt; dsimp; omega) from by
      simpa [Trow] using rowResidualVec_apply_eq_lfResidual2D H αx αy one_ne_zero one_ne_zero T f
        (by omega) 1 (by omega) (by omega) c]
    fin_cases c <;> simp [lfResidual2D_apply, lfCellStencilResidual_apply, H,
      generalizedEikonal2D_apply, T, f] <;> norm_num
  · exact hasFDerivAt_colResidualVec _ αx αy 1 1 (T 0 1) (T 3 1) _ _ _ Tcol Hu fun r ↦ by
      rw [hSlopeU r, show (T ⟨r.1 + 1, by omega⟩ 2 - T ⟨r.1 + 1, by omega⟩ 0) / (2 * 1) = 4 / 5
        from by fin_cases r <;> simp [T]]
      exact hasDerivAt_generalizedEikonal2D_u (by norm_num) (by norm_num) two_ne_zero
  · exact hasFDerivAt_rowResidualVec _ αx αy 1 1 (T 1 0) (T 1 3) _ _ _ Trow Hv fun c ↦ by
      rw [show (T 2 ⟨c.1 + 1, by omega⟩ - T 0 ⟨c.1 + 1, by omega⟩) / (2 * 1) = 3 / 5 from by
          fin_cases c <;> simp [T], hSlopeV_row c]
      exact hasDerivAt_generalizedEikonal2D_v (by norm_num) (by norm_num) two_ne_zero
  · rw [show (3 : Fin 4) = ⟨4 - 1, by omega⟩ from rfl, applyAllColBoundaryExtrap_bot]
    simp [T, boundaryExtrap_apply]; norm_num
  · rw [show (3 : Fin 4) = ⟨4 - 1, by omega⟩ from rfl, applyAllRowBoundaryExtrap_right]
    simp [T, boundaryExtrap_apply]; norm_num

end Witnesses

end Papers.arxiv_2608_01304
