

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Conjecture About Arbitrary
   Even-Order Convexity of $w$-Optimization of the Split CIF", arXiv:2606.27260,
   https://arxiv.org/abs/2606.27260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27260.SplitCifModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Higher-Order Derivatives of the Split CIF Trace Objective

This module formalizes Appendix A (`\label{app:dif_OF_tr}`) of the Split Covariance Intersection
Filter (Split CIF) paper, establishing the preliminary expansions of $\frac{d^m}{dw^m}\mathbf{P}(w)$
and $\frac{d^m}{dw^m}\mathrm{tr}\{\mathbf{P}(w)\}$ for $m = 1, 2, 3, 4$, the branch variable
transformations ($\mathbf{D}_1, \mathbf{D}_2, w_1, w_2$), and a `Fin 2` counterexample showing
the printed coefficient discrepancy in $\mathbf{C}_4$.

## Main declarations

- **Definitions and `*_def` APIs**:
  `Papers.arxiv_2606_27260.SplitCif.splitCifW1`, `Papers.arxiv_2606_27260.SplitCif.splitCifW1_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifW2`, `Papers.arxiv_2606_27260.SplitCif.splitCifW2_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifD1`, `Papers.arxiv_2606_27260.SplitCif.splitCifD1_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifD2`, `Papers.arxiv_2606_27260.SplitCif.splitCifD2_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC1Term`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC1Term_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC2Term`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC2Term_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC3Term`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC3Term_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC4Term`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC4Term_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC4PrintedTerm`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC4PrintedTerm_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC1`, `Papers.arxiv_2606_27260.SplitCif.splitCifC1_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC2`, `Papers.arxiv_2606_27260.SplitCif.splitCifC2_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC3`, `Papers.arxiv_2606_27260.SplitCif.splitCifC3_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC4`, `Papers.arxiv_2606_27260.SplitCif.splitCifC4_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC4Printed`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC4Printed_def`.
- **Branch derivatives and `C_k` chain**:
  `Papers.arxiv_2606_27260.SplitCif.hasDerivAt_splitCifC1Term`,
  `Papers.arxiv_2606_27260.SplitCif.hasDerivAt_splitCifC2Term`,
  `Papers.arxiv_2606_27260.SplitCif.hasDerivAt_splitCifC3Term`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifC1`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifC2`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifC3`.
- **Preliminary expansions of covariance and trace derivatives (`m = 1..4`)**:
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifCov_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifCov_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifCov_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifCov_eq`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifTraceObj_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifTraceObj_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifTraceObj_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifTraceObj_eq`.
- **Variable transformations**:
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifCov1`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifCov2`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifCov1_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifCov1_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifCov1_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifCov1_eq`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifCov2_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifCov2_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifCov2_eq`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifCov2_eq`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC1_eq_varSimple`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC2_eq_varSimple`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC3_eq_varSimple`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifC4_eq_varSimple`,
  `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifTraceObj_eq_varSimple`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifTraceObj_eq_varSimple`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifTraceObj_eq_varSimple`,
  `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifTraceObj_eq_varSimple`.
- **Counterexample witness**:
  `Papers.arxiv_2606_27260.SplitCif.erratum_C4_finTwo_witness`.

## Source correspondence

- `LI_Hao_CAEOCWO.tex`:
  - `\label{app:dif_OF_tr}`, `\label{eq:trP_Dif}`:
    `Papers.arxiv_2606_27260.SplitCif.splitCifC1Term`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC2Term`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC3Term`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC4Term`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC1`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC2`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC3`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC4`,
    `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifCov_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifCov_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifCov_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifCov_eq`,
    `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifTraceObj_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifTraceObj_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifTraceObj_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifTraceObj_eq`.
  - `\label{eq:var_simple}`: `Papers.arxiv_2606_27260.SplitCif.splitCifD1`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifD2`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifW1`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifW2`.
  - `\label{eq:P1+P2_difs}`: `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifCov1`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_splitCifCov2`,
    `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifCov1_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifCov1_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifCov1_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifCov1_eq`,
    `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifCov2_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifCov2_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifCov2_eq`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifCov2_eq`.
  - `\label{eq:C1+C2+C3+C4}`: `Papers.arxiv_2606_27260.SplitCif.splitCifC1_eq_varSimple`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC2_eq_varSimple`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC3_eq_varSimple`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifC4_eq_varSimple`.
  - `\label{eq:trP_Dif2}`: `Papers.arxiv_2606_27260.SplitCif.deriv_splitCifTraceObj_eq_varSimple`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_two_splitCifTraceObj_eq_varSimple`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_three_splitCifTraceObj_eq_varSimple`,
    `Papers.arxiv_2606_27260.SplitCif.iteratedDeriv_four_splitCifTraceObj_eq_varSimple`.
-/

public section

noncomputable section

open scoped Matrix.Norms.Operator ContDiff Topology MatrixOrder

namespace Papers.arxiv_2606_27260.SplitCif

/-! ### Definitions and Definitional API -/

section Defs

/-- First transformed scalar variable $w_1 = -w$. -/
def splitCifW1 (w : ℝ) : ℝ := -w

/-- Definitional expansion of `SplitCif.splitCifW1`. -/
theorem splitCifW1_def (w : ℝ) : splitCifW1 w = -w := by rfl

/-- Second transformed scalar variable $w_2 = 1 - w$. -/
def splitCifW2 (w : ℝ) : ℝ := 1 - w

/-- Definitional expansion of `SplitCif.splitCifW2`. -/
theorem splitCifW2_def (w : ℝ) : splitCifW2 w = 1 - w := by rfl

variable {ι : Type*}

/-- First transformed matrix variable $\mathbf{D}_1(w) = w^{-1} \mathbf{P}_{1d}$. -/
def splitCifD1 (P1d : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ := w⁻¹ • P1d

/-- Definitional expansion of `SplitCif.splitCifD1`. -/
theorem splitCifD1_def (P1d : Matrix ι ι ℝ) (w : ℝ) : splitCifD1 P1d w = w⁻¹ • P1d := by rfl

/-- Second transformed matrix variable $\mathbf{D}_2(w) = (1 - w)^{-1} \mathbf{P}_{2d}$. -/
def splitCifD2 (P2d : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ := (1 - w)⁻¹ • P2d

/-- Definitional expansion of `SplitCif.splitCifD2`. -/
theorem splitCifD2_def (P2d : Matrix ι ι ℝ) (w : ℝ) :
    splitCifD2 P2d w = (1 - w)⁻¹ • P2d := by rfl

variable [Fintype ι] [DecidableEq ι]

/-- Single-branch first-order auxiliary matrix
$-\frac{d}{dw}(P(w)^{-1}) = P(w)^{-1} P'(w) P(w)^{-1}$. -/
def splitCifC1Term (P : ℝ → Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  (P w)⁻¹ * deriv P w * (P w)⁻¹

/-- Definitional expansion of `SplitCif.splitCifC1Term`. -/
theorem splitCifC1Term_def (P : ℝ → Matrix ι ι ℝ) (w : ℝ) :
    splitCifC1Term P w = (P w)⁻¹ * deriv P w * (P w)⁻¹ := by rfl

/-- Single-branch second-order auxiliary matrix $\frac{d}{dw}(\text{C1Term } P)$. -/
def splitCifC2Term (P : ℝ → Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  let Q := (P w)⁻¹
  let d1 := deriv P w
  let d2 := iteratedDeriv 2 P w
  (-2 : ℝ) • (Q * d1 * Q * d1 * Q) + Q * d2 * Q

/-- Definitional expansion of `SplitCif.splitCifC2Term`. -/
theorem splitCifC2Term_def (P : ℝ → Matrix ι ι ℝ) (w : ℝ) :
    splitCifC2Term P w =
      (-2 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w * (P w)⁻¹) +
        (P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹ := by rfl

/-- Single-branch third-order auxiliary matrix $\frac{d}{dw}(\text{C2Term } P)$. -/
def splitCifC3Term (P : ℝ → Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  let Q := (P w)⁻¹
  let d1 := deriv P w
  let d2 := iteratedDeriv 2 P w
  let d3 := iteratedDeriv 3 P w
  (6 : ℝ) • (Q * d1 * Q * d1 * Q * d1 * Q) - (3 : ℝ) • (Q * d2 * Q * d1 * Q) -
    (3 : ℝ) • (Q * d1 * Q * d2 * Q) + Q * d3 * Q

/-- Definitional expansion of `SplitCif.splitCifC3Term`. -/
theorem splitCifC3Term_def (P : ℝ → Matrix ι ι ℝ) (w : ℝ) :
    splitCifC3Term P w =
      (6 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w * (P w)⁻¹) -
        (3 : ℝ) • ((P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹ * deriv P w * (P w)⁻¹) -
        (3 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹) +
        (P w)⁻¹ * iteratedDeriv 3 P w * (P w)⁻¹ := by rfl

/-- Single-branch fourth-order auxiliary matrix $\frac{d}{dw}(\text{C3Term } P)$ with true
coefficient `+1` on $P(w)^{-1} P^{(4)}(w) P(w)^{-1}$. -/
def splitCifC4Term (P : ℝ → Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  let Q := (P w)⁻¹
  let d1 := deriv P w
  let d2 := iteratedDeriv 2 P w
  let d3 := iteratedDeriv 3 P w
  let d4 := iteratedDeriv 4 P w
  (-24 : ℝ) • (Q * d1 * Q * d1 * Q * d1 * Q * d1 * Q) +
    (12 : ℝ) • (Q * d2 * Q * d1 * Q * d1 * Q) +
    (12 : ℝ) • (Q * d1 * Q * d2 * Q * d1 * Q) +
    (12 : ℝ) • (Q * d1 * Q * d1 * Q * d2 * Q) -
    (4 : ℝ) • (Q * d3 * Q * d1 * Q) -
    (4 : ℝ) • (Q * d1 * Q * d3 * Q) -
    (6 : ℝ) • (Q * d2 * Q * d2 * Q) +
    Q * d4 * Q

/-- Definitional expansion of `SplitCif.splitCifC4Term`. -/
theorem splitCifC4Term_def (P : ℝ → Matrix ι ι ℝ) (w : ℝ) :
    splitCifC4Term P w =
      (-24 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w *
          (P w)⁻¹ * deriv P w * (P w)⁻¹) +
        (12 : ℝ) • ((P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹ * deriv P w * (P w)⁻¹ *
          deriv P w * (P w)⁻¹) +
        (12 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹ *
          deriv P w * (P w)⁻¹) +
        (12 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w * (P w)⁻¹ *
          iteratedDeriv 2 P w * (P w)⁻¹) -
        (4 : ℝ) • ((P w)⁻¹ * iteratedDeriv 3 P w * (P w)⁻¹ * deriv P w * (P w)⁻¹) -
        (4 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * iteratedDeriv 3 P w * (P w)⁻¹) -
        (6 : ℝ) • ((P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹) +
        (P w)⁻¹ * iteratedDeriv 4 P w * (P w)⁻¹ := by rfl

/-- Single-branch printed fourth-order formula from Appendix A with printed coefficient `+4` on
$P(w)^{-1} P^{(4)}(w) P(w)^{-1}$. -/
def splitCifC4PrintedTerm (P : ℝ → Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  let Q := (P w)⁻¹
  let d1 := deriv P w
  let d2 := iteratedDeriv 2 P w
  let d3 := iteratedDeriv 3 P w
  let d4 := iteratedDeriv 4 P w
  (-24 : ℝ) • (Q * d1 * Q * d1 * Q * d1 * Q * d1 * Q) +
    (12 : ℝ) • (Q * d2 * Q * d1 * Q * d1 * Q) +
    (12 : ℝ) • (Q * d1 * Q * d2 * Q * d1 * Q) +
    (12 : ℝ) • (Q * d1 * Q * d1 * Q * d2 * Q) -
    (4 : ℝ) • (Q * d3 * Q * d1 * Q) -
    (4 : ℝ) • (Q * d1 * Q * d3 * Q) -
    (6 : ℝ) • (Q * d2 * Q * d2 * Q) +
    (4 : ℝ) • (Q * d4 * Q)

/-- Definitional expansion of `SplitCif.splitCifC4PrintedTerm`. -/
theorem splitCifC4PrintedTerm_def (P : ℝ → Matrix ι ι ℝ) (w : ℝ) :
    splitCifC4PrintedTerm P w =
      (-24 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w *
          (P w)⁻¹ * deriv P w * (P w)⁻¹) +
        (12 : ℝ) • ((P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹ * deriv P w * (P w)⁻¹ *
          deriv P w * (P w)⁻¹) +
        (12 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹ *
          deriv P w * (P w)⁻¹) +
        (12 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * deriv P w * (P w)⁻¹ *
          iteratedDeriv 2 P w * (P w)⁻¹) -
        (4 : ℝ) • ((P w)⁻¹ * iteratedDeriv 3 P w * (P w)⁻¹ * deriv P w * (P w)⁻¹) -
        (4 : ℝ) • ((P w)⁻¹ * deriv P w * (P w)⁻¹ * iteratedDeriv 3 P w * (P w)⁻¹) -
        (6 : ℝ) • ((P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹ * iteratedDeriv 2 P w * (P w)⁻¹) +
        (4 : ℝ) • ((P w)⁻¹ * iteratedDeriv 4 P w * (P w)⁻¹) := by rfl

/-- First-order Split CIF auxiliary matrix $\mathbf{C}_1(w)$. -/
def splitCifC1 (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCifC1Term (splitCifCov1 P1d P1i) w + splitCifC1Term (splitCifCov2 P2d P2i) w

/-- Definitional expansion of `SplitCif.splitCifC1`. -/
theorem splitCifC1_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifC1 P1d P1i P2d P2i w =
      splitCifC1Term (splitCifCov1 P1d P1i) w + splitCifC1Term (splitCifCov2 P2d P2i) w := by
  rfl

/-- Second-order Split CIF auxiliary matrix $\mathbf{C}_2(w)$. -/
def splitCifC2 (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCifC2Term (splitCifCov1 P1d P1i) w + splitCifC2Term (splitCifCov2 P2d P2i) w

/-- Definitional expansion of `SplitCif.splitCifC2`. -/
theorem splitCifC2_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifC2 P1d P1i P2d P2i w =
      splitCifC2Term (splitCifCov1 P1d P1i) w + splitCifC2Term (splitCifCov2 P2d P2i) w := by
  rfl

/-- Third-order Split CIF auxiliary matrix $\mathbf{C}_3(w)$. -/
def splitCifC3 (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCifC3Term (splitCifCov1 P1d P1i) w + splitCifC3Term (splitCifCov2 P2d P2i) w

/-- Definitional expansion of `SplitCif.splitCifC3`. -/
theorem splitCifC3_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifC3 P1d P1i P2d P2i w =
      splitCifC3Term (splitCifCov1 P1d P1i) w + splitCifC3Term (splitCifCov2 P2d P2i) w := by
  rfl

/-- True fourth-order Split CIF auxiliary matrix $\mathbf{C}_4(w) = \frac{d\mathbf{C}_3}{dw}$. -/
def splitCifC4 (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCifC4Term (splitCifCov1 P1d P1i) w + splitCifC4Term (splitCifCov2 P2d P2i) w

/-- Definitional expansion of `SplitCif.splitCifC4`. -/
theorem splitCifC4_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifC4 P1d P1i P2d P2i w =
      splitCifC4Term (splitCifCov1 P1d P1i) w + splitCifC4Term (splitCifCov2 P2d P2i) w := by
  rfl

/-- Printed fourth-order Split CIF formula from Appendix A with coefficient `+4` on the fourth
branch derivatives. -/
def splitCifC4Printed (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCifC4PrintedTerm (splitCifCov1 P1d P1i) w + splitCifC4PrintedTerm (splitCifCov2 P2d P2i) w

/-- Definitional expansion of `SplitCif.splitCifC4Printed`. -/
theorem splitCifC4Printed_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifC4Printed P1d P1i P2d P2i w =
      splitCifC4PrintedTerm (splitCifCov1 P1d P1i) w +
        splitCifC4PrintedTerm (splitCifCov2 P2d P2i) w := by
  rfl

end Defs

/-! ### Branch Derivatives and `C_k` Chain -/

section BranchDerivatives

section Helpers

variable {ι : Type*} [Fintype ι]

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {k : ℕ} {n : ℕ∞ω}
    {P : ℝ → Matrix ι ι ℝ} {w : ℝ} (hP : ContDiffAt ℝ n P w) (hkn : (k : ℕ∞ω) < n) :
    HasDerivAt (iteratedDeriv k P) (iteratedDeriv (k + 1) P w) w := by
  have h := (contDiffWithinAt_univ.mpr hP).hasDerivAt_iteratedDerivWithin hkn Filter.univ_mem
  rw [iteratedDerivWithin_univ, iteratedDerivWithin_univ] at h
  exact (hasDerivAt_iff_tendsto_slope).mpr ((hasDerivAt_iff_tendsto_slope).mp h)

private lemma hasDerivAt_deriv_of_contDiffAt {n : ℕ∞ω} {P : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hP : ContDiffAt ℝ n P w) (hn : (1 : ℕ∞ω) < n) :
    HasDerivAt (deriv P) (iteratedDeriv 2 P w) w := by
  have h := hasDerivAt_iteratedDeriv_of_contDiffAt hP hn
  rw [iteratedDeriv_one] at h
  exact h

private lemma hasDerivAt_iteratedDeriv2_of_contDiffAt {n : ℕ∞ω} {P : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hP : ContDiffAt ℝ n P w) (hn : (2 : ℕ∞ω) < n) :
    HasDerivAt (iteratedDeriv 2 P) (iteratedDeriv 3 P w) w :=
  hasDerivAt_iteratedDeriv_of_contDiffAt hP hn

private lemma hasDerivAt_iteratedDeriv3_of_contDiffAt {n : ℕ∞ω} {P : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hP : ContDiffAt ℝ n P w) (hn : (3 : ℕ∞ω) < n) :
    HasDerivAt (iteratedDeriv 3 P) (iteratedDeriv 4 P w) w :=
  hasDerivAt_iteratedDeriv_of_contDiffAt hP hn

private lemma hasDerivAt_mul₂ {A B : ℝ → Matrix ι ι ℝ} {A' B' : Matrix ι ι ℝ} {w : ℝ}
    (hA : HasDerivAt A A' w) (hB : HasDerivAt B B' w) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B w + A w * B') w := by
  classical
  have hA' : @HasDerivAt ℝ _ (Matrix ι ι ℝ) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      _ A A' w := (hasDerivAt_iff_tendsto_slope).mpr ((hasDerivAt_iff_tendsto_slope).mp hA)
  have hB' : @HasDerivAt ℝ _ (Matrix ι ι ℝ) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      _ B B' w := (hasDerivAt_iff_tendsto_slope).mpr ((hasDerivAt_iff_tendsto_slope).mp hB)
  have hM := hA'.fun_mul hB'
  exact (hasDerivAt_iff_tendsto_slope).mpr ((hasDerivAt_iff_tendsto_slope).mp hM)

private lemma hasDerivAt_mul₃ {A B C : ℝ → Matrix ι ι ℝ} {A' B' C' : Matrix ι ι ℝ} {w : ℝ}
    (hA : HasDerivAt A A' w) (hB : HasDerivAt B B' w) (hC : HasDerivAt C C' w) :
    HasDerivAt (fun t ↦ A t * B t * C t)
      (A' * B w * C w + A w * B' * C w + A w * B w * C') w := by
  classical
  refine (hasDerivAt_mul₂ (hasDerivAt_mul₂ hA hB) hC).congr_deriv ?_
  noncomm_ring

private lemma hasDerivAt_mul₅ {A B C D E : ℝ → Matrix ι ι ℝ}
    {A' B' C' D' E' : Matrix ι ι ℝ} {w : ℝ}
    (hA : HasDerivAt A A' w) (hB : HasDerivAt B B' w) (hC : HasDerivAt C C' w)
    (hD : HasDerivAt D D' w) (hE : HasDerivAt E E' w) :
    HasDerivAt (fun t ↦ A t * B t * C t * D t * E t)
      (A' * B w * C w * D w * E w + A w * B' * C w * D w * E w +
        A w * B w * C' * D w * E w + A w * B w * C w * D' * E w +
        A w * B w * C w * D w * E') w := by
  classical
  refine (hasDerivAt_mul₂ (hasDerivAt_mul₂ (hasDerivAt_mul₃ hA hB hC) hD) hE).congr_deriv ?_
  noncomm_ring

private lemma hasDerivAt_mul₇ {A B C D E F G : ℝ → Matrix ι ι ℝ}
    {A' B' C' D' E' F' G' : Matrix ι ι ℝ} {w : ℝ}
    (hA : HasDerivAt A A' w) (hB : HasDerivAt B B' w) (hC : HasDerivAt C C' w)
    (hD : HasDerivAt D D' w) (hE : HasDerivAt E E' w) (hF : HasDerivAt F F' w)
    (hG : HasDerivAt G G' w) :
    HasDerivAt (fun t ↦ A t * B t * C t * D t * E t * F t * G t)
      (A' * B w * C w * D w * E w * F w * G w +
        A w * B' * C w * D w * E w * F w * G w +
        A w * B w * C' * D w * E w * F w * G w +
        A w * B w * C w * D' * E w * F w * G w +
        A w * B w * C w * D w * E' * F w * G w +
        A w * B w * C w * D w * E w * F' * G w +
        A w * B w * C w * D w * E w * F w * G') w := by
  classical
  refine (hasDerivAt_mul₂
    (hasDerivAt_mul₂ (hasDerivAt_mul₅ hA hB hC hD hE) hF) hG).congr_deriv ?_
  noncomm_ring

private lemma contDiffAt_splitCifCov1 {n : ℕ∞ω} (P1d P1i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    ContDiffAt ℝ n (splitCifCov1 P1d P1i) w := by
  have hfun : splitCifCov1 P1d P1i = fun t ↦ t⁻¹ • P1d + P1i :=
    funext fun t ↦ splitCifCov1_def P1d P1i t
  rw [hfun]
  exact ((contDiffAt_id.inv hw).smul contDiffAt_const).add contDiffAt_const

private lemma contDiffAt_splitCifCov2 {n : ℕ∞ω} (P2d P2i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    ContDiffAt ℝ n (splitCifCov2 P2d P2i) w := by
  have hfun : splitCifCov2 P2d P2i = fun t ↦ (1 - t)⁻¹ • P2d + P2i :=
    funext fun t ↦ splitCifCov2_def P2d P2i t
  rw [hfun]
  exact (((contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hw.symm)).smul
    contDiffAt_const).add contDiffAt_const

end Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasDerivAt_inv_of_contDiffAt {n : ℕ∞ω} {P : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hP : ContDiffAt ℝ n P w) (hn : (0 : ℕ∞ω) < n) (hdet : (P w).det ≠ 0) :
    HasDerivAt (fun t ↦ (P t)⁻¹) (-(P w)⁻¹ * deriv P w * (P w)⁻¹) w := by
  have h0 : HasDerivAt P (deriv P w) w := by
    have h := hasDerivAt_iteratedDeriv_of_contDiffAt hP hn
    rw [iteratedDeriv_zero, iteratedDeriv_one] at h
    exact h
  exact hasDerivAt_matrix_inv h0 hdet

/-- Derivative of `splitCifC1Term P` at `w` for any `C^2` matrix curve with `(P w).det ≠ 0`,
equaling `splitCifC2Term P w`. -/
theorem hasDerivAt_splitCifC1Term {P : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hP : ContDiffAt ℝ 2 P w) (hdet : (P w).det ≠ 0) :
    HasDerivAt (splitCifC1Term P) (splitCifC2Term P w) w := by
  have hQ := hasDerivAt_inv_of_contDiffAt hP (by norm_num) hdet
  have hd1 := hasDerivAt_deriv_of_contDiffAt hP (by norm_num)
  have hfun : splitCifC1Term P = fun t ↦ (P t)⁻¹ * deriv P t * (P t)⁻¹ :=
    funext fun t ↦ splitCifC1Term_def P t
  rw [hfun, splitCifC2Term_def]
  refine (hasDerivAt_mul₃ hQ hd1 hQ).congr_deriv ?_
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  module

/-- Derivative of `splitCifC2Term P` at `w` for any `C^3` matrix curve with `(P w).det ≠ 0`,
equaling `splitCifC3Term P w`. -/
theorem hasDerivAt_splitCifC2Term {P : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hP : ContDiffAt ℝ 3 P w) (hdet : (P w).det ≠ 0) :
    HasDerivAt (splitCifC2Term P) (splitCifC3Term P w) w := by
  have hQ := hasDerivAt_inv_of_contDiffAt hP (by norm_num) hdet
  have hd1 := hasDerivAt_deriv_of_contDiffAt hP (by norm_num)
  have hd2 := hasDerivAt_iteratedDeriv2_of_contDiffAt hP (by norm_num)
  have hfun : splitCifC2Term P = fun t ↦
      (-2 : ℝ) • ((P t)⁻¹ * deriv P t * (P t)⁻¹ * deriv P t * (P t)⁻¹) +
        (P t)⁻¹ * iteratedDeriv 2 P t * (P t)⁻¹ :=
    funext fun t ↦ splitCifC2Term_def P t
  rw [hfun, splitCifC3Term_def]
  have h1 := (hasDerivAt_mul₅ hQ hd1 hQ hd1 hQ).const_smul (-2 : ℝ)
  have h2 := hasDerivAt_mul₃ hQ hd2 hQ
  refine (h1.add h2).congr_deriv ?_
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_add, smul_neg]
  module

/-- Derivative of `splitCifC3Term P` at `w` for any `C^4` matrix curve with `(P w).det ≠ 0`,
equaling `splitCifC4Term P w`. -/
theorem hasDerivAt_splitCifC3Term {P : ℝ → Matrix ι ι ℝ} {w : ℝ}
    (hP : ContDiffAt ℝ 4 P w) (hdet : (P w).det ≠ 0) :
    HasDerivAt (splitCifC3Term P) (splitCifC4Term P w) w := by
  have hQ := hasDerivAt_inv_of_contDiffAt hP (by norm_num) hdet
  have hd1 := hasDerivAt_deriv_of_contDiffAt hP (by norm_num)
  have hd2 := hasDerivAt_iteratedDeriv2_of_contDiffAt hP (by norm_num)
  have hd3 := hasDerivAt_iteratedDeriv3_of_contDiffAt hP (by norm_num)
  have hfun : splitCifC3Term P = fun t ↦
      (6 : ℝ) • ((P t)⁻¹ * deriv P t * (P t)⁻¹ * deriv P t * (P t)⁻¹ * deriv P t * (P t)⁻¹) -
        (3 : ℝ) • ((P t)⁻¹ * iteratedDeriv 2 P t * (P t)⁻¹ * deriv P t * (P t)⁻¹) -
        (3 : ℝ) • ((P t)⁻¹ * deriv P t * (P t)⁻¹ * iteratedDeriv 2 P t * (P t)⁻¹) +
        (P t)⁻¹ * iteratedDeriv 3 P t * (P t)⁻¹ :=
    funext fun t ↦ splitCifC3Term_def P t
  rw [hfun, splitCifC4Term_def]
  have h1 := (hasDerivAt_mul₇ hQ hd1 hQ hd1 hQ hd1 hQ).const_smul (6 : ℝ)
  have h2 := (hasDerivAt_mul₅ hQ hd2 hQ hd1 hQ).const_smul (3 : ℝ)
  have h3 := (hasDerivAt_mul₅ hQ hd1 hQ hd2 hQ).const_smul (3 : ℝ)
  have h4 := hasDerivAt_mul₃ hQ hd3 hQ
  refine (((h1.sub h2).sub h3).add h4).congr_deriv ?_
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_add, smul_neg]
  module

private lemma hasDerivAt_splitCifC1 {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    HasDerivAt (splitCifC1 P1d P1i P2d P2i) (splitCifC2 P1d P1i P2d P2i w) w := by
  have hfun : splitCifC1 P1d P1i P2d P2i = fun t ↦
      splitCifC1Term (splitCifCov1 P1d P1i) t + splitCifC1Term (splitCifCov2 P2d P2i) t :=
    funext fun t ↦ splitCifC1_def P1d P1i P2d P2i t
  rw [hfun, splitCifC2_def]
  exact (hasDerivAt_splitCifC1Term (contDiffAt_splitCifCov1 P1d P1i hw.1.ne')
      (splitCifCov1_posDef hP1d hP1i hP1 hw.1).det_pos.ne').add
    (hasDerivAt_splitCifC1Term (contDiffAt_splitCifCov2 P2d P2i hw.2.ne)
      (splitCifCov2_posDef hP2d hP2i hP2 hw.2).det_pos.ne')

private lemma hasDerivAt_splitCifC2 {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    HasDerivAt (splitCifC2 P1d P1i P2d P2i) (splitCifC3 P1d P1i P2d P2i w) w := by
  have hfun : splitCifC2 P1d P1i P2d P2i = fun t ↦
      splitCifC2Term (splitCifCov1 P1d P1i) t + splitCifC2Term (splitCifCov2 P2d P2i) t :=
    funext fun t ↦ splitCifC2_def P1d P1i P2d P2i t
  rw [hfun, splitCifC3_def]
  exact (hasDerivAt_splitCifC2Term (contDiffAt_splitCifCov1 P1d P1i hw.1.ne')
      (splitCifCov1_posDef hP1d hP1i hP1 hw.1).det_pos.ne').add
    (hasDerivAt_splitCifC2Term (contDiffAt_splitCifCov2 P2d P2i hw.2.ne)
      (splitCifCov2_posDef hP2d hP2i hP2 hw.2).det_pos.ne')

private lemma hasDerivAt_splitCifC3 {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    HasDerivAt (splitCifC3 P1d P1i P2d P2i) (splitCifC4 P1d P1i P2d P2i w) w := by
  have hfun : splitCifC3 P1d P1i P2d P2i = fun t ↦
      splitCifC3Term (splitCifCov1 P1d P1i) t + splitCifC3Term (splitCifCov2 P2d P2i) t :=
    funext fun t ↦ splitCifC3_def P1d P1i P2d P2i t
  rw [hfun, splitCifC4_def]
  exact (hasDerivAt_splitCifC3Term (contDiffAt_splitCifCov1 P1d P1i hw.1.ne')
      (splitCifCov1_posDef hP1d hP1i hP1 hw.1).det_pos.ne').add
    (hasDerivAt_splitCifC3Term (contDiffAt_splitCifCov2 P2d P2i hw.2.ne)
      (splitCifCov2_posDef hP2d hP2i hP2 hw.2).det_pos.ne')

/-- Derivative of `splitCifC1` on `(0, 1)` under the standing Split CIF positivity hypotheses,
equaling `splitCifC2`. -/
theorem deriv_splitCifC1 {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    deriv (splitCifC1 P1d P1i P2d P2i) w = splitCifC2 P1d P1i P2d P2i w :=
  (hasDerivAt_splitCifC1 hP1d hP1i hP1 hP2d hP2i hP2 hw).deriv

/-- Derivative of `splitCifC2` on `(0, 1)` under the standing Split CIF positivity hypotheses,
equaling `splitCifC3`. -/
theorem deriv_splitCifC2 {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    deriv (splitCifC2 P1d P1i P2d P2i) w = splitCifC3 P1d P1i P2d P2i w :=
  (hasDerivAt_splitCifC2 hP1d hP1i hP1 hP2d hP2i hP2 hw).deriv

/-- Derivative of `splitCifC3` on `(0, 1)` under the standing Split CIF positivity hypotheses,
equaling the repaired `splitCifC4`. -/
theorem deriv_splitCifC3 {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    deriv (splitCifC3 P1d P1i P2d P2i) w = splitCifC4 P1d P1i P2d P2i w :=
  (hasDerivAt_splitCifC3 hP1d hP1i hP1 hP2d hP2i hP2 hw).deriv

end BranchDerivatives

/-! ### Preliminary Expansions of Covariance and Trace Derivatives -/

section PreliminaryExpansions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasDerivAt_splitCifInv1_of_pos {P1d P1i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    {w : ℝ} (hw : 0 < w) :
    HasDerivAt (splitCifInv1 P1d P1i) (-splitCifC1Term (splitCifCov1 P1d P1i) w) w := by
  have hdiff : DifferentiableAt ℝ (splitCifCov1 P1d P1i) w :=
    (contDiffAt_splitCifCov1 (n := 1) P1d P1i hw.ne').differentiableAt one_ne_zero
  have hdet : (splitCifCov1 P1d P1i w).det ≠ 0 :=
    (splitCifCov1_posDef hP1d hP1i hP1 hw).det_pos.ne'
  have hinv := hasDerivAt_matrix_inv hdiff.hasDerivAt hdet
  have hev : (fun t ↦ (splitCifCov1 P1d P1i t)⁻¹) =ᶠ[𝓝 w] splitCifInv1 P1d P1i := by
    filter_upwards [isOpen_Ioi.mem_nhds hw] with t ht
    exact (splitCifInv1_of_ne_zero P1d P1i (Set.mem_Ioi.mp ht).ne').symm
  refine (hinv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [splitCifC1Term_def, Matrix.neg_mul, Matrix.neg_mul]
  rfl

private lemma hasDerivAt_splitCifInv2_of_lt_one {P2d P2i : Matrix ι ι ℝ}
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w < 1) :
    HasDerivAt (splitCifInv2 P2d P2i) (-splitCifC1Term (splitCifCov2 P2d P2i) w) w := by
  have hdiff : DifferentiableAt ℝ (splitCifCov2 P2d P2i) w :=
    (contDiffAt_splitCifCov2 (n := 1) P2d P2i hw.ne).differentiableAt one_ne_zero
  have hdet : (splitCifCov2 P2d P2i w).det ≠ 0 :=
    (splitCifCov2_posDef hP2d hP2i hP2 hw).det_pos.ne'
  have hinv := hasDerivAt_matrix_inv hdiff.hasDerivAt hdet
  have hev : (fun t ↦ (splitCifCov2 P2d P2i t)⁻¹) =ᶠ[𝓝 w] splitCifInv2 P2d P2i := by
    filter_upwards [isOpen_Iio.mem_nhds hw] with t ht
    exact (splitCifInv2_of_ne_one P2d P2i (Set.mem_Iio.mp ht).ne).symm
  refine (hinv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [splitCifC1Term_def, Matrix.neg_mul, Matrix.neg_mul]
  rfl

private lemma hasDerivAt_splitCifInv_sum {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t ↦ splitCifInv1 P1d P1i t + splitCifInv2 P2d P2i t)
      (-splitCifC1 P1d P1i P2d P2i w) w := by
  have h1 := hasDerivAt_splitCifInv1_of_pos hP1d hP1i hP1 hw.1
  have h2 := hasDerivAt_splitCifInv2_of_lt_one hP2d hP2i hP2 hw.2
  refine (h1.add h2).congr_deriv ?_
  rw [splitCifC1_def, neg_add]

private lemma hasDerivAt_splitCifCov {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    HasDerivAt (splitCifCov P1d P1i P2d P2i)
      (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
        splitCifCov P1d P1i P2d P2i w) w := by
  have hG := hasDerivAt_splitCifInv_sum hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hdet : (splitCifInv1 P1d P1i w + splitCifInv2 P2d P2i w).det ≠ 0 :=
    (splitCifInv1_add_splitCifInv2_posDef hP1d hP1i hP1 hP2d hP2i hP2
      ⟨hw.1.le, hw.2.le⟩).det_pos.ne'
  have hinv := hasDerivAt_matrix_inv hG hdet
  have hev : splitCifCov P1d P1i P2d P2i =ᶠ[𝓝 w]
      fun t ↦ (splitCifInv1 P1d P1i t + splitCifInv2 P2d P2i t)⁻¹ :=
    Filter.Eventually.of_forall fun t ↦ splitCifCov_def P1d P1i P2d P2i t
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [splitCifCov_def, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- First derivative of `splitCifCov` on `(0, 1)` expressed both via `splitCifC1` and via the
inverse-branch sum derivative. -/
theorem deriv_splitCifCov_eq {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    deriv (splitCifCov P1d P1i P2d P2i) w =
        splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w ∧
      deriv (splitCifCov P1d P1i P2d P2i) w =
        -splitCifCov P1d P1i P2d P2i w *
          deriv (fun t ↦ splitCifInv1 P1d P1i t + splitCifInv2 P2d P2i t) w *
          splitCifCov P1d P1i P2d P2i w := by
  have hP : deriv (splitCifCov P1d P1i P2d P2i) w =
      splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
        splitCifCov P1d P1i P2d P2i w :=
    (hasDerivAt_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2 hw).deriv
  have hG : deriv (fun t ↦ splitCifInv1 P1d P1i t + splitCifInv2 P2d P2i t) w =
      -splitCifC1 P1d P1i P2d P2i w :=
    (hasDerivAt_splitCifInv_sum hP1d hP1i hP1 hP2d hP2i hP2 hw).deriv
  refine ⟨hP, ?_⟩
  rw [hP, hG, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- Second derivative of `splitCifCov` on `(0, 1)` under the standing Split CIF positivity
hypotheses. -/
theorem iteratedDeriv_two_splitCifCov_eq {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 2 (splitCifCov P1d P1i P2d P2i) w =
      (2 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w := by
  let P := splitCifCov P1d P1i P2d P2i
  let C1 := splitCifC1 P1d P1i P2d P2i
  let C2 := splitCifC2 P1d P1i P2d P2i
  have hP := hasDerivAt_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hC1 := hasDerivAt_splitCifC1 hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hd := hasDerivAt_mul₃ hP hC1 hP
  have hev : iteratedDeriv 1 P =ᶠ[𝓝 w] fun t ↦ P t * C1 t * P t := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with t ht
    rw [iteratedDeriv_one]
    exact (deriv_splitCifCov_eq hP1d hP1i hP1 hP2d hP2i hP2 ht).1
  have hd' : HasDerivAt (iteratedDeriv 1 P) _ w := hd.congr_of_eventuallyEq hev
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hd'.deriv]
  simp only [Matrix.mul_assoc]
  module

/-- Third derivative of `splitCifCov` on `(0, 1)` under the standing Split CIF positivity
hypotheses. -/
theorem iteratedDeriv_three_splitCifCov_eq {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 3 (splitCifCov P1d P1i P2d P2i) w =
      (6 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (3 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (3 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w := by
  let P := splitCifCov P1d P1i P2d P2i
  let C1 := splitCifC1 P1d P1i P2d P2i
  let C2 := splitCifC2 P1d P1i P2d P2i
  let C3 := splitCifC3 P1d P1i P2d P2i
  have hP := hasDerivAt_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hC1 := hasDerivAt_splitCifC1 hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hC2 := hasDerivAt_splitCifC2 hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hd1 := (hasDerivAt_mul₅ hP hC1 hP hC1 hP).const_smul (2 : ℝ)
  have hd2 := hasDerivAt_mul₃ hP hC2 hP
  have hd := hd1.add hd2
  have hev : iteratedDeriv 2 P =ᶠ[𝓝 w]
      fun t ↦ (2 : ℝ) • (P t * C1 t * P t * C1 t * P t) + P t * C2 t * P t := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with t ht
    exact iteratedDeriv_two_splitCifCov_eq hP1d hP1i hP1 hP2d hP2i hP2 ht
  have hd' : HasDerivAt (iteratedDeriv 2 P) _ w := hd.congr_of_eventuallyEq hev
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd'.deriv]
  simp only [Matrix.mul_assoc, smul_add]
  module

/-- Fourth derivative of `splitCifCov` on `(0, 1)` expressed with the repaired `splitCifC4`
under the standing Split CIF positivity hypotheses. -/
theorem iteratedDeriv_four_splitCifCov_eq {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 4 (splitCifCov P1d P1i P2d P2i) w =
      (24 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (6 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (4 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (4 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w * splitCifC4 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w := by
  let P := splitCifCov P1d P1i P2d P2i
  let C1 := splitCifC1 P1d P1i P2d P2i
  let C2 := splitCifC2 P1d P1i P2d P2i
  let C3 := splitCifC3 P1d P1i P2d P2i
  let C4 := splitCifC4 P1d P1i P2d P2i
  have hP := hasDerivAt_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hC1 := hasDerivAt_splitCifC1 hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hC2 := hasDerivAt_splitCifC2 hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hC3 := hasDerivAt_splitCifC3 hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hd1 := (hasDerivAt_mul₇ hP hC1 hP hC1 hP hC1 hP).const_smul (6 : ℝ)
  have hd2 := (hasDerivAt_mul₅ hP hC1 hP hC2 hP).const_smul (3 : ℝ)
  have hd3 := (hasDerivAt_mul₅ hP hC2 hP hC1 hP).const_smul (3 : ℝ)
  have hd4 := hasDerivAt_mul₃ hP hC3 hP
  have hd := ((hd1.add hd2).add hd3).add hd4
  have hev : iteratedDeriv 3 P =ᶠ[𝓝 w]
      fun t ↦ (6 : ℝ) • (P t * C1 t * P t * C1 t * P t * C1 t * P t) +
        (3 : ℝ) • (P t * C1 t * P t * C2 t * P t) +
        (3 : ℝ) • (P t * C2 t * P t * C1 t * P t) + P t * C3 t * P t := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with t ht
    exact iteratedDeriv_three_splitCifCov_eq hP1d hP1i hP1 hP2d hP2i hP2 ht
  have hd' : HasDerivAt (iteratedDeriv 3 P) _ w := hd.congr_of_eventuallyEq hev
  rw [iteratedDeriv_succ (n := 3), hd'.deriv]
  simp only [Matrix.mul_assoc, smul_add]
  module

/-- First derivative of `splitCifTraceObj` on `(0, 1)` (`\label{eq:trP_Dif}`a). -/
theorem deriv_splitCifTraceObj_eq {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    deriv (splitCifTraceObj P1d P1i P2d P2i) w =
      (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
        splitCifCov P1d P1i P2d P2i w).trace := by
  have hfun : splitCifTraceObj P1d P1i P2d P2i =
      fun t ↦ (splitCifCov P1d P1i P2d P2i t).trace :=
    funext fun t ↦ splitCifTraceObj_def P1d P1i P2d P2i t
  rw [hfun]
  exact (hasDerivAt_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2 hw).matrix_trace.deriv

/-- Second derivative of `splitCifTraceObj` on `(0, 1)` (`\label{eq:trP_Dif}`b). -/
theorem iteratedDeriv_two_splitCifTraceObj_eq {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 2 (splitCifTraceObj P1d P1i P2d P2i) w =
      ((2 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w).trace := by
  have hfun : splitCifTraceObj P1d P1i P2d P2i =
      fun t ↦ (splitCifCov P1d P1i P2d P2i t).trace :=
    funext fun t ↦ splitCifTraceObj_def P1d P1i P2d P2i t
  have hcd : ContDiffAt ℝ (2 : ℕ) (splitCifCov P1d P1i P2d P2i) w :=
    splitCifCov_contDiffAt_of_mem_Ioo hP1d hP1i hP1 hP2d hP2i hP2 hw
  rw [hfun, iteratedDeriv_matrix_trace hcd,
    iteratedDeriv_two_splitCifCov_eq hP1d hP1i hP1 hP2d hP2i hP2 hw]

/-- Third derivative of `splitCifTraceObj` on `(0, 1)` (`\label{eq:trP_Dif}`c). -/
theorem iteratedDeriv_three_splitCifTraceObj_eq {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 3 (splitCifTraceObj P1d P1i P2d P2i) w =
      ((6 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (3 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (3 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w).trace := by
  have hfun : splitCifTraceObj P1d P1i P2d P2i =
      fun t ↦ (splitCifCov P1d P1i P2d P2i t).trace :=
    funext fun t ↦ splitCifTraceObj_def P1d P1i P2d P2i t
  have hcd : ContDiffAt ℝ (3 : ℕ) (splitCifCov P1d P1i P2d P2i) w :=
    splitCifCov_contDiffAt_of_mem_Ioo hP1d hP1i hP1 hP2d hP2i hP2 hw
  rw [hfun, iteratedDeriv_matrix_trace hcd,
    iteratedDeriv_three_splitCifCov_eq hP1d hP1i hP1 hP2d hP2i hP2 hw]

/-- Fourth derivative of `splitCifTraceObj` on `(0, 1)` expressed with the repaired `splitCifC4`
(`\label{eq:trP_Dif}`d). -/
theorem iteratedDeriv_four_splitCifTraceObj_eq {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 4 (splitCifTraceObj P1d P1i P2d P2i) w =
      ((24 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (6 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (4 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (4 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w * splitCifC4 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w).trace := by
  have hfun : splitCifTraceObj P1d P1i P2d P2i =
      fun t ↦ (splitCifCov P1d P1i P2d P2i t).trace :=
    funext fun t ↦ splitCifTraceObj_def P1d P1i P2d P2i t
  have hcd : ContDiffAt ℝ (4 : ℕ) (splitCifCov P1d P1i P2d P2i) w :=
    splitCifCov_contDiffAt_of_mem_Ioo hP1d hP1i hP1 hP2d hP2i hP2 hw
  rw [hfun, iteratedDeriv_matrix_trace hcd,
    iteratedDeriv_four_splitCifCov_eq hP1d hP1i hP1 hP2d hP2i hP2 hw]

end PreliminaryExpansions

/-! ### Variable Transformations -/

section VariableTransformations

section BranchFirstDerivs

variable {ι : Type*}

private lemma deriv_eq_of_hasDerivAt_matrix {f : ℝ → Matrix ι ι ℝ} {f' : Matrix ι ι ℝ} {w : ℝ}
    (h : HasDerivAt f f' w) : deriv f w = f' := by
  have hf : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ f') w := h
  have h1 : (fderiv ℝ f w) 1 = (ContinuousLinearMap.toSpanSingleton ℝ f') 1 :=
    congrArg (fun L : ℝ →L[ℝ] Matrix ι ι ℝ ↦ L 1) hf.fderiv
  change deriv f w = (ContinuousLinearMap.toSpanSingleton ℝ f') 1 at h1
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h1

private lemma hasDerivAt_inv_smul_add {c : ℝ → ℝ} {c' : ℝ} {w : ℝ}
    (hc : HasDerivAt c c' w) (A B : Matrix ι ι ℝ) :
    HasDerivAt (fun t ↦ c t • A + B) (c' • A) w := by
  have hL : HasFDerivAt (fun s : ℝ ↦ s • A) (ContinuousLinearMap.toSpanSingleton ℝ A) (c w) :=
    (ContinuousLinearMap.toSpanSingleton ℝ A).hasFDerivAt
  have hc' : HasFDerivAt c (ContinuousLinearMap.toSpanSingleton ℝ c') w := hc
  have h1 : HasFDerivAt (fun t ↦ c t • A) (ContinuousLinearMap.toSpanSingleton ℝ (c' • A)) w := by
    refine (hL.comp w hc').congr_fderiv ?_
    ext x
    simp [mul_comm]
  exact ⟨by simpa only [add_sub_add_right_eq_sub] using h1.1⟩

/-- First derivative of `splitCifCov1` at `w ≠ 0` (`\label{eq:P1+P2_difs}`a). -/
theorem deriv_splitCifCov1_eq (P1d P1i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    deriv (splitCifCov1 P1d P1i) w = (splitCifW1 w)⁻¹ • splitCifD1 P1d w := by
  have hfun : splitCifCov1 P1d P1i = fun t ↦ t⁻¹ • P1d + P1i :=
    funext fun t ↦ splitCifCov1_def P1d P1i t
  have h : HasDerivAt (splitCifCov1 P1d P1i) ((-(w ^ 2)⁻¹) • P1d) w := by
    rw [hfun]
    exact hasDerivAt_inv_smul_add (hasDerivAt_inv hw) P1d P1i
  rw [deriv_eq_of_hasDerivAt_matrix h, splitCifW1_def, splitCifD1_def, smul_smul]
  congr 1
  rw [sq, mul_inv, inv_neg]
  ring

/-- First derivative of `splitCifCov2` at `w ≠ 1` (`\label{eq:P1+P2_difs}`b). -/
theorem deriv_splitCifCov2_eq (P2d P2i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    deriv (splitCifCov2 P2d P2i) w = (splitCifW2 w)⁻¹ • splitCifD2 P2d w := by
  have hfun : splitCifCov2 P2d P2i = fun t ↦ (1 - t)⁻¹ • P2d + P2i :=
    funext fun t ↦ splitCifCov2_def P2d P2i t
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) w := by
    simpa using (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id w)
  have h : HasDerivAt (splitCifCov2 P2d P2i) ((-(-1) / (1 - w) ^ 2) • P2d) w := by
    rw [hfun]
    exact hasDerivAt_inv_smul_add (hsub.inv h1w) P2d P2i
  rw [deriv_eq_of_hasDerivAt_matrix h, splitCifW2_def, splitCifD2_def, smul_smul]
  congr 1
  rw [neg_neg, sq, one_div, mul_inv]

end BranchFirstDerivs

section BranchIteratedDerivs

variable {ι : Type*} [Fintype ι]

/-- General `m`-th derivative (`m ≥ 1`) of `splitCifCov1 P1d P1i` at `w ≠ 0` in terms of
`splitCifW1` and `splitCifD1`. -/
theorem iteratedDeriv_splitCifCov1 (P1d P1i : Matrix ι ι ℝ) {m : ℕ} (hm : 1 ≤ m)
    {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv m (splitCifCov1 P1d P1i) w =
      ((m.factorial : ℝ) / (splitCifW1 w) ^ m) • splitCifD1 P1d w := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_eq_add_one] at hk
  subst hk
  have hfun : splitCifCov1 P1d P1i = fun t ↦ P1i + t⁻¹ • P1d := by
    ext t
    rw [splitCifCov1_def, add_comm]
  rw [hfun, iteratedDeriv_const_add (n := k + 1) (Nat.succ_pos k) P1i]
  have hinv_cd : ContDiffAt ℝ ((k + 1 : ℕ)) (fun t : ℝ ↦ t⁻¹) w := contDiffAt_id.inv hw
  have hsmul := iteratedDeriv_smul_const (n := k + 1) hinv_cd P1d
  change iteratedDeriv (k + 1) (fun t ↦ t⁻¹ • P1d) w = _
  rw [hsmul]
  have hwithin : iteratedDerivWithin (k + 1) (fun t : ℝ ↦ 1 / t) {t : ℝ | t ≠ 0} w =
      iteratedDeriv (k + 1) (fun t : ℝ ↦ t⁻¹) w := by
    have heq : (fun t : ℝ ↦ 1 / t) = fun t ↦ t⁻¹ := funext fun t ↦ one_div t
    rw [heq]
    exact iteratedDerivWithin_of_isOpen isOpen_ne hw
  have hdiv := iteratedDerivWithin_one_div (𝕜 := ℝ) (k + 1) isOpen_ne hw
  rw [hwithin] at hdiv
  rw [hdiv, splitCifW1_def, splitCifD1_def, smul_smul]
  congr 1
  have hm1 : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  dsimp only
  rw [zpow_sub₀ hw, zpow_neg, zpow_natCast, zpow_one, neg_pow]
  have hpow : (-1 : ℝ) ^ (k + 1) * w ^ (k + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hw)
  field_simp
  rw [one_pow, mul_one, neg_pow w (k + 1), div_eq_mul_inv, mul_inv,
    mul_comm ((-1 : ℝ) ^ (k + 1))⁻¹ _, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw), one_mul]
  exact (inv_eq_of_mul_eq_one_left hm1).symm

/-- General `m`-th derivative (`m ≥ 1`) of `splitCifCov2 P2d P2i` at `w ≠ 1` in terms of
`splitCifW2` and `splitCifD2`. -/
theorem iteratedDeriv_splitCifCov2 (P2d P2i : Matrix ι ι ℝ) {m : ℕ} (hm : 1 ≤ m)
    {w : ℝ} (hw : w ≠ 1) :
    iteratedDeriv m (splitCifCov2 P2d P2i) w =
      ((m.factorial : ℝ) / (splitCifW2 w) ^ m) • splitCifD2 P2d w := by
  have hfun : splitCifCov2 P2d P2i = fun t ↦ splitCifCov1 P2d P2i (1 - t) := by
    ext t
    rw [splitCifCov2_def, splitCifCov1_def]
  rw [hfun, iteratedDeriv_comp_const_sub]
  dsimp only
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [iteratedDeriv_splitCifCov1 P2d P2i hm h1w, splitCifW1_def, splitCifW2_def,
    splitCifD1_def, splitCifD2_def, smul_smul]
  congr 1
  rw [neg_pow]
  have hpow : (-1 : ℝ) ^ m * (1 - w) ^ m ≠ 0 := mul_ne_zero (pow_ne_zero m (by norm_num))
    (pow_ne_zero m h1w)
  field_simp
  rw [one_pow, mul_one, ← neg_pow]

/-- Second derivative of `splitCifCov1` at `w ≠ 0` (`\label{eq:P1+P2_difs}`a). -/
theorem iteratedDeriv_two_splitCifCov1_eq (P1d P1i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv 2 (splitCifCov1 P1d P1i) w =
      ((2 : ℝ) / (splitCifW1 w) ^ 2) • splitCifD1 P1d w := by
  simpa only [Nat.factorial_two, Nat.cast_ofNat] using
    iteratedDeriv_splitCifCov1 P1d P1i (m := 2) (by decide) hw

/-- Third derivative of `splitCifCov1` at `w ≠ 0` (`\label{eq:P1+P2_difs}`a). -/
theorem iteratedDeriv_three_splitCifCov1_eq (P1d P1i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv 3 (splitCifCov1 P1d P1i) w =
      ((6 : ℝ) / (splitCifW1 w) ^ 3) • splitCifD1 P1d w := by
  simpa only [show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] using
    iteratedDeriv_splitCifCov1 P1d P1i (m := 3) (by decide) hw

/-- Fourth derivative of `splitCifCov1` at `w ≠ 0` (`\label{eq:P1+P2_difs}`a). -/
theorem iteratedDeriv_four_splitCifCov1_eq (P1d P1i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv 4 (splitCifCov1 P1d P1i) w =
      ((24 : ℝ) / (splitCifW1 w) ^ 4) • splitCifD1 P1d w := by
  simpa only [show (4 : ℕ).factorial = 24 by decide, Nat.cast_ofNat] using
    iteratedDeriv_splitCifCov1 P1d P1i (m := 4) (by decide) hw

/-- Second derivative of `splitCifCov2` at `w ≠ 1` (`\label{eq:P1+P2_difs}`b). -/
theorem iteratedDeriv_two_splitCifCov2_eq (P2d P2i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    iteratedDeriv 2 (splitCifCov2 P2d P2i) w =
      ((2 : ℝ) / (splitCifW2 w) ^ 2) • splitCifD2 P2d w := by
  simpa only [Nat.factorial_two, Nat.cast_ofNat] using
    iteratedDeriv_splitCifCov2 P2d P2i (m := 2) (by decide) hw

/-- Third derivative of `splitCifCov2` at `w ≠ 1` (`\label{eq:P1+P2_difs}`b). -/
theorem iteratedDeriv_three_splitCifCov2_eq (P2d P2i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    iteratedDeriv 3 (splitCifCov2 P2d P2i) w =
      ((6 : ℝ) / (splitCifW2 w) ^ 3) • splitCifD2 P2d w := by
  simpa only [show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] using
    iteratedDeriv_splitCifCov2 P2d P2i (m := 3) (by decide) hw

/-- Fourth derivative of `splitCifCov2` at `w ≠ 1` (`\label{eq:P1+P2_difs}`b). -/
theorem iteratedDeriv_four_splitCifCov2_eq (P2d P2i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    iteratedDeriv 4 (splitCifCov2 P2d P2i) w =
      ((24 : ℝ) / (splitCifW2 w) ^ 4) • splitCifD2 P2d w := by
  simpa only [show (4 : ℕ).factorial = 24 by decide, Nat.cast_ofNat] using
    iteratedDeriv_splitCifCov2 P2d P2i (m := 4) (by decide) hw

end BranchIteratedDerivs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma splitCifC2Term_alg (Q D : Matrix ι ι ℝ) (c : ℝ) :
    (-2 : ℝ) • (Q * (c • D) * Q * (c • D) * Q) + Q * (((2 : ℝ) * c ^ 2) • D) * Q =
      ((2 : ℝ) * c ^ 2) • ((1 - Q * D) * Q * D * Q) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc]
  have hc : c * c = c ^ 2 := (sq c).symm
  rw [hc]
  module

private lemma splitCifC3Term_alg (Q D : Matrix ι ι ℝ) (c : ℝ) :
    (6 : ℝ) • (Q * (c • D) * Q * (c • D) * Q * (c • D) * Q) -
        (3 : ℝ) • (Q * (((2 : ℝ) * c ^ 2) • D) * Q * (c • D) * Q) -
        (3 : ℝ) • (Q * (c • D) * Q * (((2 : ℝ) * c ^ 2) • D) * Q) +
        Q * (((6 : ℝ) * c ^ 3) • D) * Q =
      ((6 : ℝ) * c ^ 3) • ((1 - Q * D) ^ 2 * Q * D * Q) := by
  simp only [sq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [show (3 : ℝ) * (c * (2 * (c * c))) = 6 * c ^ 3 by ring,
    show (3 : ℝ) * (2 * (c * c) * c) = 6 * c ^ 3 by ring,
    show (6 : ℝ) * c ^ 3 = (6 : ℝ) * (c * (c * c)) by ring]
  module

private lemma splitCifC4Term_alg (Q D : Matrix ι ι ℝ) (c : ℝ) :
    (-24 : ℝ) • (Q * (c • D) * Q * (c • D) * Q * (c • D) * Q * (c • D) * Q) +
        (12 : ℝ) • (Q * (((2 : ℝ) * c ^ 2) • D) * Q * (c • D) * Q * (c • D) * Q) +
        (12 : ℝ) • (Q * (c • D) * Q * (((2 : ℝ) * c ^ 2) • D) * Q * (c • D) * Q) +
        (12 : ℝ) • (Q * (c • D) * Q * (c • D) * Q * (((2 : ℝ) * c ^ 2) • D) * Q) -
        (4 : ℝ) • (Q * (((6 : ℝ) * c ^ 3) • D) * Q * (c • D) * Q) -
        (4 : ℝ) • (Q * (c • D) * Q * (((6 : ℝ) * c ^ 3) • D) * Q) -
        (6 : ℝ) • (Q * (((2 : ℝ) * c ^ 2) • D) * Q * (((2 : ℝ) * c ^ 2) • D) * Q) +
        Q * (((24 : ℝ) * c ^ 4) • D) * Q =
      ((24 : ℝ) * c ^ 4) • ((1 - Q * D) ^ 3 * Q * D * Q) := by
  rw [pow_three (1 - Q * D)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [show c * (c * (c * c)) = c ^ 4 by ring,
    show (12 : ℝ) * (c * (c * (2 * c ^ 2))) = 24 * c ^ 4 by ring,
    show (12 : ℝ) * (c * (2 * c ^ 2 * c)) = 24 * c ^ 4 by ring,
    show (12 : ℝ) * (2 * c ^ 2 * (c * c)) = 24 * c ^ 4 by ring,
    show (4 : ℝ) * (c * (6 * c ^ 3)) = 24 * c ^ 4 by ring,
    show (4 : ℝ) * (6 * c ^ 3 * c) = 24 * c ^ 4 by ring,
    show (6 : ℝ) * (2 * c ^ 2 * (2 * c ^ 2)) = 24 * c ^ 4 by ring]
  module

/-- Variable-transformed formula for `splitCifC1` (`\label{eq:C1+C2+C3+C4}`a). -/
theorem splitCifC1_eq_varSimple (P1d P1i P2d P2i : Matrix ι ι ℝ) {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    splitCifC1 P1d P1i P2d P2i w =
      (splitCifW1 w)⁻¹ •
          ((splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w * (splitCifCov1 P1d P1i w)⁻¹) +
        (splitCifW2 w)⁻¹ •
          ((splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w * (splitCifCov2 P2d P2i w)⁻¹) := by
  rw [splitCifC1_def, splitCifC1Term_def, splitCifC1Term_def,
    deriv_splitCifCov1_eq P1d P1i hw0, deriv_splitCifCov2_eq P2d P2i hw1]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Variable-transformed formula for `splitCifC2` (`\label{eq:C1+C2+C3+C4}`b). -/
theorem splitCifC2_eq_varSimple (P1d P1i P2d P2i : Matrix ι ι ℝ) {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    splitCifC2 P1d P1i P2d P2i w =
      ((2 : ℝ) / (splitCifW1 w) ^ 2) •
          ((1 - (splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w) *
            (splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w * (splitCifCov1 P1d P1i w)⁻¹) +
        ((2 : ℝ) / (splitCifW2 w) ^ 2) •
          ((1 - (splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w) *
            (splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w * (splitCifCov2 P2d P2i w)⁻¹) := by
  rw [splitCifC2_def, splitCifC2Term_def, splitCifC2Term_def,
    deriv_splitCifCov1_eq P1d P1i hw0, iteratedDeriv_two_splitCifCov1_eq P1d P1i hw0,
    deriv_splitCifCov2_eq P2d P2i hw1, iteratedDeriv_two_splitCifCov2_eq P2d P2i hw1]
  simp only [div_eq_mul_inv, ← inv_pow]
  rw [splitCifC2Term_alg, splitCifC2Term_alg]

/-- Variable-transformed formula for `splitCifC3` (`\label{eq:C1+C2+C3+C4}`c). -/
theorem splitCifC3_eq_varSimple (P1d P1i P2d P2i : Matrix ι ι ℝ) {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    splitCifC3 P1d P1i P2d P2i w =
      ((6 : ℝ) / (splitCifW1 w) ^ 3) •
          ((1 - (splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w) ^ 2 *
            (splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w * (splitCifCov1 P1d P1i w)⁻¹) +
        ((6 : ℝ) / (splitCifW2 w) ^ 3) •
          ((1 - (splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w) ^ 2 *
            (splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w * (splitCifCov2 P2d P2i w)⁻¹) := by
  rw [splitCifC3_def, splitCifC3Term_def, splitCifC3Term_def,
    deriv_splitCifCov1_eq P1d P1i hw0, iteratedDeriv_two_splitCifCov1_eq P1d P1i hw0,
    iteratedDeriv_three_splitCifCov1_eq P1d P1i hw0,
    deriv_splitCifCov2_eq P2d P2i hw1, iteratedDeriv_two_splitCifCov2_eq P2d P2i hw1,
    iteratedDeriv_three_splitCifCov2_eq P2d P2i hw1]
  simp only [div_eq_mul_inv, ← inv_pow]
  rw [splitCifC3Term_alg, splitCifC3Term_alg]

/-- Variable-transformed formula for the repaired `splitCifC4` (`\label{eq:C1+C2+C3+C4}`d). -/
theorem splitCifC4_eq_varSimple (P1d P1i P2d P2i : Matrix ι ι ℝ) {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    splitCifC4 P1d P1i P2d P2i w =
      ((24 : ℝ) / (splitCifW1 w) ^ 4) •
          ((1 - (splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w) ^ 3 *
            (splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w * (splitCifCov1 P1d P1i w)⁻¹) +
        ((24 : ℝ) / (splitCifW2 w) ^ 4) •
          ((1 - (splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w) ^ 3 *
            (splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w * (splitCifCov2 P2d P2i w)⁻¹) := by
  rw [splitCifC4_def, splitCifC4Term_def, splitCifC4Term_def,
    deriv_splitCifCov1_eq P1d P1i hw0, iteratedDeriv_two_splitCifCov1_eq P1d P1i hw0,
    iteratedDeriv_three_splitCifCov1_eq P1d P1i hw0,
    iteratedDeriv_four_splitCifCov1_eq P1d P1i hw0,
    deriv_splitCifCov2_eq P2d P2i hw1, iteratedDeriv_two_splitCifCov2_eq P2d P2i hw1,
    iteratedDeriv_three_splitCifCov2_eq P2d P2i hw1,
    iteratedDeriv_four_splitCifCov2_eq P2d P2i hw1]
  simp only [div_eq_mul_inv, ← inv_pow]
  rw [splitCifC4Term_alg, splitCifC4Term_alg]

/-- Variable-transformed first derivative of `splitCifTraceObj` on `(0, 1)`
(`\label{eq:trP_Dif2}`a). -/
theorem deriv_splitCifTraceObj_eq_varSimple {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    deriv (splitCifTraceObj P1d P1i P2d P2i) w =
      (splitCifCov P1d P1i P2d P2i w *
          ((splitCifW1 w)⁻¹ •
              ((splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w * (splitCifCov1 P1d P1i w)⁻¹) +
            (splitCifW2 w)⁻¹ •
              ((splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w * (splitCifCov2 P2d P2i w)⁻¹)) *
        splitCifCov P1d P1i P2d P2i w).trace := by
  rw [deriv_splitCifTraceObj_eq hP1d hP1i hP1 hP2d hP2i hP2 hw,
    splitCifC1_eq_varSimple P1d P1i P2d P2i hw.1.ne' hw.2.ne]

/-- Variable-transformed second derivative of `splitCifTraceObj` on `(0, 1)`
(`\label{eq:trP_Dif2}`b). -/
theorem iteratedDeriv_two_splitCifTraceObj_eq_varSimple {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 2 (splitCifTraceObj P1d P1i P2d P2i) w =
      ((2 : ℝ) • ((splitCifCov P1d P1i P2d P2i w *
            ((splitCifW1 w)⁻¹ •
                ((splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w * (splitCifCov1 P1d P1i w)⁻¹) +
              (splitCifW2 w)⁻¹ •
                ((splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w *
                  (splitCifCov2 P2d P2i w)⁻¹))) ^ 2 *
            splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w *
          (((2 : ℝ) / (splitCifW1 w) ^ 2) •
              ((1 - (splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w) *
                (splitCifCov1 P1d P1i w)⁻¹ * splitCifD1 P1d w * (splitCifCov1 P1d P1i w)⁻¹) +
            ((2 : ℝ) / (splitCifW2 w) ^ 2) •
              ((1 - (splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w) *
                (splitCifCov2 P2d P2i w)⁻¹ * splitCifD2 P2d w * (splitCifCov2 P2d P2i w)⁻¹)) *
          splitCifCov P1d P1i P2d P2i w).trace := by
  rw [iteratedDeriv_two_splitCifTraceObj_eq hP1d hP1i hP1 hP2d hP2i hP2 hw,
    splitCifC1_eq_varSimple P1d P1i P2d P2i hw.1.ne' hw.2.ne,
    splitCifC2_eq_varSimple P1d P1i P2d P2i hw.1.ne' hw.2.ne]
  simp only [sq, Matrix.mul_assoc]

/-- Power-grouped third derivative of `splitCifTraceObj` on `(0, 1)` (`\label{eq:trP_Dif2}`c). -/
theorem iteratedDeriv_three_splitCifTraceObj_eq_varSimple {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 3 (splitCifTraceObj P1d P1i P2d P2i) w =
      ((6 : ℝ) • ((splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w) ^ 3 *
            splitCifCov P1d P1i P2d P2i w) +
        (3 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (3 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w).trace := by
  rw [iteratedDeriv_three_splitCifTraceObj_eq hP1d hP1i hP1 hP2d hP2i hP2 hw]
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]

/-- Power-grouped fourth derivative of `splitCifTraceObj` on `(0, 1)` with repaired `splitCifC4`
(`\label{eq:trP_Dif2}`d). -/
theorem iteratedDeriv_four_splitCifTraceObj_eq_varSimple {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    iteratedDeriv 4 (splitCifTraceObj P1d P1i P2d P2i) w =
      ((24 : ℝ) • ((splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w) ^ 4 *
            splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • ((splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w) ^ 2 *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (12 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w *
          (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w) ^ 2 *
          splitCifCov P1d P1i P2d P2i w) +
        (6 : ℝ) • ((splitCifCov P1d P1i P2d P2i w * splitCifC2 P1d P1i P2d P2i w) ^ 2 *
          splitCifCov P1d P1i P2d P2i w) +
        (4 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        (4 : ℝ) • (splitCifCov P1d P1i P2d P2i w * splitCifC3 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w * splitCifC1 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w) +
        splitCifCov P1d P1i P2d P2i w * splitCifC4 P1d P1i P2d P2i w *
          splitCifCov P1d P1i P2d P2i w).trace := by
  rw [iteratedDeriv_four_splitCifTraceObj_eq hP1d hP1i hP1 hP2d hP2i hP2 hw]
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]

end VariableTransformations

/-! ### `Fin 2` Witness for the `C_4` Coefficient Discrepancy -/

section ErratumWitness

private lemma smul_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Standing-assumption-compliant `Fin 2` witness for the printed `+4` coefficient discrepancy in
$\mathbf{C}_4$ (lines 230 and 234 of `LI_Hao_CAEOCWO.tex`): for
`P1d = P1i = P2d = P2i = (1 : Matrix (Fin 2) (Fin 2) ℝ)` and `w = 1 / 2`, all six standing
positivity hypotheses and `w ∈ Set.Ioo 0 1` hold, `splitCifC4` evaluates to `(512 / 81 : ℝ) • 1`
whereas `splitCifC4Printed` evaluates to `(41984 / 81 : ℝ) • 1`, `splitCifC4Printed` does not equal
`deriv (splitCifC3 1 1 1 1) (1 / 2)`, and `splitCifC4Printed` fails both `\label{eq:C1+C2+C3+C4}`d
and `\label{eq:trP_Dif}`d. -/
theorem erratum_C4_finTwo_witness :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : ℝ := 1 / 2
    I₂.PosSemidef ∧ I₂.PosSemidef ∧ (I₂ + I₂).PosDef ∧
      I₂.PosSemidef ∧ I₂.PosSemidef ∧ (I₂ + I₂).PosDef ∧
      w ∈ Set.Ioo (0 : ℝ) 1 ∧
      splitCifC4 I₂ I₂ I₂ I₂ w = (512 / 81 : ℝ) • I₂ ∧
      splitCifC4Printed I₂ I₂ I₂ I₂ w = (41984 / 81 : ℝ) • I₂ ∧
      splitCifC4Printed I₂ I₂ I₂ I₂ w ≠ deriv (splitCifC3 I₂ I₂ I₂ I₂) w ∧
      splitCifC4Printed I₂ I₂ I₂ I₂ w ≠
        ((24 : ℝ) / (splitCifW1 w) ^ 4) •
            ((1 - (splitCifCov1 I₂ I₂ w)⁻¹ * splitCifD1 I₂ w) ^ 3 *
              (splitCifCov1 I₂ I₂ w)⁻¹ * splitCifD1 I₂ w * (splitCifCov1 I₂ I₂ w)⁻¹) +
          ((24 : ℝ) / (splitCifW2 w) ^ 4) •
            ((1 - (splitCifCov2 I₂ I₂ w)⁻¹ * splitCifD2 I₂ w) ^ 3 *
              (splitCifCov2 I₂ I₂ w)⁻¹ * splitCifD2 I₂ w * (splitCifCov2 I₂ I₂ w)⁻¹) ∧
      iteratedDeriv 4 (splitCifTraceObj I₂ I₂ I₂ I₂) w ≠
        ((24 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (12 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (12 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (12 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (6 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (4 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC3 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (4 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC3 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            splitCifCov I₂ I₂ I₂ I₂ w * splitCifC4Printed I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w).trace := by
  intro I₂ w
  have hpsd : I₂.PosSemidef := Matrix.PosSemidef.one
  have hpd2 : (I₂ + I₂).PosDef := Matrix.PosDef.one.add Matrix.PosDef.one
  have hw : w ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [w]
  have hw0 : w ≠ 0 := hw.1.ne'
  have hw1 : w ≠ 1 := hw.2.ne
  have hcov1 : splitCifCov1 I₂ I₂ w = (3 : ℝ) • I₂ := by
    rw [splitCifCov1_def]
    calc
      w⁻¹ • I₂ + I₂ = (2 : ℝ) • I₂ + (1 : ℝ) • I₂ := by norm_num [w, I₂]
      _ = (3 : ℝ) • I₂ := by module
  have hcov2 : splitCifCov2 I₂ I₂ w = (3 : ℝ) • I₂ := by
    rw [splitCifCov2_def]
    calc
      (1 - w)⁻¹ • I₂ + I₂ = (2 : ℝ) • I₂ + (1 : ℝ) • I₂ := by norm_num [w, I₂]
      _ = (3 : ℝ) • I₂ := by module
  have hcov1_inv : (splitCifCov1 I₂ I₂ w)⁻¹ = (1 / 3 : ℝ) • I₂ := by
    rw [hcov1, smul_one_inv (by norm_num)]
    norm_num
  have hcov2_inv : (splitCifCov2 I₂ I₂ w)⁻¹ = (1 / 3 : ℝ) • I₂ := by
    rw [hcov2, smul_one_inv (by norm_num)]
    norm_num
  have hD1 : splitCifD1 I₂ w = (2 : ℝ) • I₂ := by
    rw [splitCifD1_def]; norm_num [w]
  have hD2 : splitCifD2 I₂ w = (2 : ℝ) • I₂ := by
    rw [splitCifD2_def]; norm_num [w]
  have hW1 : splitCifW1 w = (-1 / 2 : ℝ) := by rw [splitCifW1_def]; norm_num [w]
  have hW2 : splitCifW2 w = (1 / 2 : ℝ) := by rw [splitCifW2_def]; norm_num [w]
  have hC4 : splitCifC4 I₂ I₂ I₂ I₂ w = (512 / 81 : ℝ) • I₂ := by
    rw [splitCifC4_eq_varSimple I₂ I₂ I₂ I₂ hw0 hw1, hcov1_inv, hcov2_inv, hD1, hD2, hW1, hW2]
    have hmul : (1 / 3 : ℝ) • I₂ * ((2 : ℝ) • I₂) = (2 / 3 : ℝ) • I₂ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num
    have hsub : I₂ - (2 / 3 : ℝ) • I₂ = (1 / 3 : ℝ) • I₂ := by
      calc
        I₂ - (2 / 3 : ℝ) • I₂ = (1 : ℝ) • I₂ - (2 / 3 : ℝ) • I₂ := by rw [one_smul]
        _ = (1 / 3 : ℝ) • I₂ := by rw [← sub_smul]; norm_num
    change ((24 : ℝ) / (-1 / 2 : ℝ) ^ 4) •
          ((I₂ - (1 / 3 : ℝ) • I₂ * ((2 : ℝ) • I₂)) ^ 3 *
            ((1 / 3 : ℝ) • I₂) * ((2 : ℝ) • I₂) * ((1 / 3 : ℝ) • I₂)) +
        ((24 : ℝ) / (1 / 2 : ℝ) ^ 4) •
          ((I₂ - (1 / 3 : ℝ) • I₂ * ((2 : ℝ) • I₂)) ^ 3 *
            ((1 / 3 : ℝ) • I₂) * ((2 : ℝ) • I₂) * ((1 / 3 : ℝ) • I₂)) = (512 / 81 : ℝ) • I₂
    rw [hmul, hsub, smul_pow, one_pow]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← add_smul]
    norm_num
  have hdiff_branch (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
      splitCifC4PrintedTerm P w - splitCifC4Term P w =
        (3 : ℝ) • ((P w)⁻¹ * iteratedDeriv 4 P w * (P w)⁻¹) := by
    rw [splitCifC4PrintedTerm_def, splitCifC4Term_def]
    module
  have hd4_1 : iteratedDeriv 4 (splitCifCov1 I₂ I₂) w = (768 : ℝ) • I₂ := by
    rw [iteratedDeriv_four_splitCifCov1_eq I₂ I₂ hw0, hW1, hD1, smul_smul]
    norm_num
  have hd4_2 : iteratedDeriv 4 (splitCifCov2 I₂ I₂) w = (768 : ℝ) • I₂ := by
    rw [iteratedDeriv_four_splitCifCov2_eq I₂ I₂ hw1, hW2, hD2, smul_smul]
    norm_num
  have hC4p_diff : splitCifC4Printed I₂ I₂ I₂ I₂ w =
      splitCifC4 I₂ I₂ I₂ I₂ w + (512 : ℝ) • I₂ := by
    have h1 : splitCifC4PrintedTerm (splitCifCov1 I₂ I₂) w =
        splitCifC4Term (splitCifCov1 I₂ I₂) w + (256 : ℝ) • I₂ := by
      have hd := hdiff_branch (splitCifCov1 I₂ I₂)
      rw [hcov1_inv, hd4_1] at hd
      dsimp only [I₂] at hd ⊢
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul] at hd
      have h256 : (3 : ℝ) * (1 / 3 * (768 * (1 / 3))) = 256 := by norm_num
      rw [h256] at hd
      exact eq_add_of_sub_eq' hd
    have h2 : splitCifC4PrintedTerm (splitCifCov2 I₂ I₂) w =
        splitCifC4Term (splitCifCov2 I₂ I₂) w + (256 : ℝ) • I₂ := by
      have hd := hdiff_branch (splitCifCov2 I₂ I₂)
      rw [hcov2_inv, hd4_2] at hd
      dsimp only [I₂] at hd ⊢
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul] at hd
      have h256 : (3 : ℝ) * (1 / 3 * (768 * (1 / 3))) = 256 := by norm_num
      rw [h256] at hd
      exact eq_add_of_sub_eq' hd
    rw [splitCifC4Printed_def, splitCifC4_def, h1, h2]
    module
  have hC4p : splitCifC4Printed I₂ I₂ I₂ I₂ w = (41984 / 81 : ℝ) • I₂ := by
    rw [hC4p_diff, hC4, ← add_smul]
    norm_num
  have hne_mat : (41984 / 81 : ℝ) • I₂ ≠ (512 / 81 : ℝ) • I₂ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp only [I₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00
  have hderiv : deriv (splitCifC3 I₂ I₂ I₂ I₂) w = splitCifC4 I₂ I₂ I₂ I₂ w :=
    deriv_splitCifC3 hpsd hpsd hpd2 hpsd hpsd hpd2 hw
  have hvar :
      ((24 : ℝ) / (splitCifW1 w) ^ 4) •
          ((1 - (splitCifCov1 I₂ I₂ w)⁻¹ * splitCifD1 I₂ w) ^ 3 *
            (splitCifCov1 I₂ I₂ w)⁻¹ * splitCifD1 I₂ w * (splitCifCov1 I₂ I₂ w)⁻¹) +
        ((24 : ℝ) / (splitCifW2 w) ^ 4) •
          ((1 - (splitCifCov2 I₂ I₂ w)⁻¹ * splitCifD2 I₂ w) ^ 3 *
            (splitCifCov2 I₂ I₂ w)⁻¹ * splitCifD2 I₂ w * (splitCifCov2 I₂ I₂ w)⁻¹) =
        splitCifC4 I₂ I₂ I₂ I₂ w :=
    (splitCifC4_eq_varSimple I₂ I₂ I₂ I₂ hw0 hw1).symm
  have hP : splitCifCov I₂ I₂ I₂ I₂ w = (3 / 2 : ℝ) • I₂ := by
    rw [splitCifCov_eq_inv_add_inv I₂ I₂ I₂ I₂ hw0 hw1, hcov1_inv, hcov2_inv, ← add_smul]
    have h23 : (1 / 3 : ℝ) + 1 / 3 = 2 / 3 := by norm_num
    rw [h23, smul_one_inv (by norm_num)]
    norm_num
  have htr_lhs := iteratedDeriv_four_splitCifTraceObj_eq hpsd hpsd hpd2 hpsd hpsd hpd2 hw
  have htr_ne :
      iteratedDeriv 4 (splitCifTraceObj I₂ I₂ I₂ I₂) w ≠
        ((24 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (12 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (12 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (12 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (6 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC2 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (4 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC3 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            (4 : ℝ) • (splitCifCov I₂ I₂ I₂ I₂ w * splitCifC3 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w * splitCifC1 I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w) +
            splitCifCov I₂ I₂ I₂ I₂ w * splitCifC4Printed I₂ I₂ I₂ I₂ w *
              splitCifCov I₂ I₂ I₂ I₂ w).trace := by
    rw [htr_lhs, hC4p_diff]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have hextra : (splitCifCov I₂ I₂ I₂ I₂ w * ((512 : ℝ) • I₂) *
        splitCifCov I₂ I₂ I₂ I₂ w).trace = 2304 := by
      rw [hP]
      dsimp only [I₂]
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin]
      norm_num
    rw [hextra]
    linarith
  refine ⟨hpsd, hpsd, hpd2, hpsd, hpsd, hpd2, hw, hC4, hC4p, ?_, ?_, htr_ne⟩
  · rw [hderiv, hC4p, hC4]
    exact hne_mat
  · rw [hvar, hC4p, hC4]
    exact hne_mat

end ErratumWitness

end Papers.arxiv_2606_27260.SplitCif
