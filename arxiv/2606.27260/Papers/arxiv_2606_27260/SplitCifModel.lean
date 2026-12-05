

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

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Papers.arxiv_2606_27260.MatrixCalculus

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PosDef

/-!
# Split CIF Covariance Formulation, Positivity, Smooth Extension, and Optimization Objectives

This module formalizes the Split Covariance Intersection Filter (Split CIF) parameterized
covariance model $\mathbf{P}_1(w)$, $\mathbf{P}_2(w)$, and $\mathbf{P}(w)$ on $w \in [0, 1]$ with
boundary limit conventions at $w = 0$ and $w = 1$, Loewner positivity and parallel-sum bounds,
smooth rational extensions across $[0, 1]$, continuity and boundary limits, and the determinant,
log-determinant, and trace $w$-optimization problems.

## Main declarations

- **Model definitions and evaluation API**:
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov1`, `Papers.arxiv_2606_27260.SplitCif.splitCifCov2`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1`, `Papers.arxiv_2606_27260.SplitCif.splitCifInv2`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov`, `Papers.arxiv_2606_27260.SplitCif.splitCifDetObj`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetObj`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceObj`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov1_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov2_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv2_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifDetObj_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetObj_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceObj_def`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1_of_ne_zero`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1_zero`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv2_of_ne_one`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv2_one`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_eq_inv_add_inv`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1_zero_left`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv2_zero_left`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1_zero_right_posDef`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv2_zero_right_posDef`.
- **Positivity and Loewner order bounds**:
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov1_posDef`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov1_ge`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov2_posDef`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov2_ge`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1_posDef_of_pos`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1_posSemidef_of_nonneg`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv2_posDef_of_lt_one`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv2_posSemidef_of_le_one`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifInv1_add_splitCifInv2_posDef`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_posDef`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_eq_parallelSum`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_ge_parallelSum_add`.
- **Smooth extension, continuity, and boundary limits**:
  `Papers.arxiv_2606_27260.SplitCif.exists_contDiffOn_ext_splitCifInv1`,
  `Papers.arxiv_2606_27260.SplitCif.exists_contDiffOn_ext_splitCifCov`,
  `Papers.arxiv_2606_27260.SplitCif.exists_contDiffOn_ext_splitCifLogDetObj`,
  `Papers.arxiv_2606_27260.SplitCif.exists_contDiffOn_ext_splitCifTraceObj`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_continuousOn_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifDetObj_continuousOn_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetObj_continuousOn_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceObj_continuousOn_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.tendsto_splitCifCov_nhdsGT_zero`,
  `Papers.arxiv_2606_27260.SplitCif.tendsto_splitCifCov_nhdsLT_one`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_zero_eq_limUnder`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_one_eq_limUnder`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_contDiffOn_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_contDiffAt_of_mem_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifCov_contDiffWithinAt_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifDetObj_contDiffOn_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifDetObj_contDiffAt_of_mem_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifDetObj_contDiffWithinAt_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetObj_contDiffOn_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetObj_contDiffAt_of_mem_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetObj_contDiffWithinAt_Icc`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceObj_contDiffOn_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceObj_contDiffAt_of_mem_Ioo`,
  `Papers.arxiv_2606_27260.SplitCif.splitCifTraceObj_contDiffWithinAt_Icc`.
- **Optimization problems and objective equivalence**:
  `Papers.arxiv_2606_27260.SplitCif.isMinOn_splitCifDetObj_iff_logDetObj`,
  `Papers.arxiv_2606_27260.SplitCif.exists_isMinOn_splitCifDetObj`,
  `Papers.arxiv_2606_27260.SplitCif.exists_isMinOn_splitCifLogDetObj`,
  `Papers.arxiv_2606_27260.SplitCif.exists_isMinOn_splitCifTraceObj`.

## Source correspondence

- `LI_Hao_CAEOCWO.tex`:
  - `\label{eq:defineP}`: `Papers.arxiv_2606_27260.SplitCif.splitCifCov1`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov2`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifInv1`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifInv2`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov`,
    `Papers.arxiv_2606_27260.SplitCif.tendsto_splitCifCov_nhdsGT_zero`,
    `Papers.arxiv_2606_27260.SplitCif.tendsto_splitCifCov_nhdsLT_one`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov_zero_eq_limUnder`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov_one_eq_limUnder`,
    `Papers.arxiv_2606_27260.SplitCif.exists_contDiffOn_ext_splitCifCov`.
  - `\label{eq:P_pos_def}`: `Papers.arxiv_2606_27260.SplitCif.splitCifCov1_posDef`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov1_ge`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov2_posDef`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov2_ge`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov_posDef`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov_eq_parallelSum`,
    `Papers.arxiv_2606_27260.SplitCif.splitCifCov_ge_parallelSum_add`.
  - `\label{eq:wopt_org}`: `Papers.arxiv_2606_27260.SplitCif.splitCifDetObj`,
    `Papers.arxiv_2606_27260.SplitCif.exists_isMinOn_splitCifDetObj`.
  - `\label{eq:wopt}`: `Papers.arxiv_2606_27260.SplitCif.splitCifLogDetObj`,
    `Papers.arxiv_2606_27260.SplitCif.isMinOn_splitCifDetObj_iff_logDetObj`,
    `Papers.arxiv_2606_27260.SplitCif.exists_isMinOn_splitCifLogDetObj`.
  - `\label{eq:wopt_tr}`: `Papers.arxiv_2606_27260.SplitCif.splitCifTraceObj`,
    `Papers.arxiv_2606_27260.SplitCif.exists_isMinOn_splitCifTraceObj`.
-/

public section

noncomputable section

open scoped Matrix.Norms.Operator ContDiff Topology MatrixOrder

namespace Papers.arxiv_2606_27260.SplitCif

/-! ### Core Definitions and Evaluation API -/

section Defs

variable {ι : Type*}

/-- First Split CIF branch covariance $\mathbf{P}_1(w) = w^{-1} \mathbf{P}_{1d} +
\mathbf{P}_{1i}$. -/
def splitCifCov1 (P1d P1i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ := w⁻¹ • P1d + P1i

/-- Definitional expansion of `SplitCif.splitCifCov1`. -/
theorem splitCifCov1_def (P1d P1i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifCov1 P1d P1i w = w⁻¹ • P1d + P1i := by rfl

/-- Second Split CIF branch covariance $\mathbf{P}_2(w) = (1 - w)^{-1} \mathbf{P}_{2d} +
\mathbf{P}_{2i}$. -/
def splitCifCov2 (P2d P2i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ := (1 - w)⁻¹ • P2d + P2i

/-- Definitional expansion of `SplitCif.splitCifCov2`. -/
theorem splitCifCov2_def (P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifCov2 P2d P2i w = (1 - w)⁻¹ • P2d + P2i := by rfl

variable [Fintype ι] [DecidableEq ι]

/-- First Split CIF branch information matrix $\mathbf{P}_1(w)^{-1}$, extended continuously to
$w = 0$ by the right-hand limit as $t \to 0^+$. -/
def splitCifInv1 (P1d P1i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  if w = 0 then Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (t⁻¹ • P1d + P1i)⁻¹)
  else (w⁻¹ • P1d + P1i)⁻¹

/-- Definitional expansion of `SplitCif.splitCifInv1`. -/
theorem splitCifInv1_def (P1d P1i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifInv1 P1d P1i w =
      if w = 0 then Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (t⁻¹ • P1d + P1i)⁻¹)
      else (w⁻¹ • P1d + P1i)⁻¹ := by rfl

/-- Second Split CIF branch information matrix $\mathbf{P}_2(w)^{-1}$, defined symmetrically
as `splitCifInv1 P2d P2i (1 - w)`. -/
def splitCifInv2 (P2d P2i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ := splitCifInv1 P2d P2i (1 - w)

/-- Definitional expansion of `SplitCif.splitCifInv2`. -/
theorem splitCifInv2_def (P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifInv2 P2d P2i w = splitCifInv1 P2d P2i (1 - w) := by rfl

/-- Fused Split CIF covariance $\mathbf{P}(w) = (\mathbf{P}_1(w)^{-1} + \mathbf{P}_2(w)^{-1})^{-1}$
including the boundary limits at $w = 0$ and $w = 1$. -/
def splitCifCov (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  (splitCifInv1 P1d P1i w + splitCifInv2 P2d P2i w)⁻¹

/-- Definitional expansion of `SplitCif.splitCifCov`. -/
theorem splitCifCov_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifCov P1d P1i P2d P2i w = (splitCifInv1 P1d P1i w + splitCifInv2 P2d P2i w)⁻¹ := by rfl

/-- Determinant objective $\det(\mathbf{P}(w))$ of the Split CIF $w$-optimization problem. -/
def splitCifDetObj (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  (splitCifCov P1d P1i P2d P2i w).det

/-- Definitional expansion of `SplitCif.splitCifDetObj`. -/
theorem splitCifDetObj_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifDetObj P1d P1i P2d P2i w = (splitCifCov P1d P1i P2d P2i w).det := by rfl

/-- Log-determinant objective $\ln\det(\mathbf{P}(w))$ of the Split CIF $w$-optimization problem.
-/
def splitCifLogDetObj (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  Real.log (splitCifCov P1d P1i P2d P2i w).det

/-- Definitional expansion of `SplitCif.splitCifLogDetObj`. -/
theorem splitCifLogDetObj_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifLogDetObj P1d P1i P2d P2i w = Real.log (splitCifCov P1d P1i P2d P2i w).det := by rfl

/-- Trace objective $\mathrm{tr}\{\mathbf{P}(w)\}$ of the Split CIF $w$-optimization problem. -/
def splitCifTraceObj (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  (splitCifCov P1d P1i P2d P2i w).trace

/-- Definitional expansion of `SplitCif.splitCifTraceObj`. -/
theorem splitCifTraceObj_def (P1d P1i P2d P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifTraceObj P1d P1i P2d P2i w = (splitCifCov P1d P1i P2d P2i w).trace := by rfl

/-- Evaluation of `splitCifInv1` away from `w = 0` as `(splitCifCov1 P1d P1i w)⁻¹`. -/
@[simp, grind =]
theorem splitCifInv1_of_ne_zero (P1d P1i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    splitCifInv1 P1d P1i w = (splitCifCov1 P1d P1i w)⁻¹ := by
  rw [splitCifInv1_def, ite_eq_right hw, splitCifCov1_def]

/-- Evaluation of `splitCifInv1` at `w = 0` as the right-hand limit at `0⁺`. -/
@[simp, grind =]
theorem splitCifInv1_zero (P1d P1i : Matrix ι ι ℝ) :
    splitCifInv1 P1d P1i 0 = Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (t⁻¹ • P1d + P1i)⁻¹) := by
  rw [splitCifInv1_def, ite_eq_left rfl]

/-- Evaluation of `splitCifInv2` away from `w = 1` as `(splitCifCov2 P2d P2i w)⁻¹`. -/
@[simp, grind =]
theorem splitCifInv2_of_ne_one (P2d P2i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    splitCifInv2 P2d P2i w = (splitCifCov2 P2d P2i w)⁻¹ := by
  rw [splitCifInv2_def, splitCifInv1_of_ne_zero _ _ (sub_ne_zero.mpr (Ne.symm hw)),
    splitCifCov1_def, splitCifCov2_def]

/-- Evaluation of `splitCifInv2` at `w = 1` as the `0⁺`-limit of `(t⁻¹ • P2d + P2i)⁻¹`. -/
@[simp, grind =]
theorem splitCifInv2_one (P2d P2i : Matrix ι ι ℝ) :
    splitCifInv2 P2d P2i 1 = Filter.limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (t⁻¹ • P2d + P2i)⁻¹) := by
  rw [splitCifInv2_def, sub_self, splitCifInv1_zero]

/-- Interior evaluation of `splitCifCov` for `w ≠ 0` and `w ≠ 1`. -/
@[simp, grind =]
theorem splitCifCov_eq_inv_add_inv (P1d P1i P2d P2i : Matrix ι ι ℝ) {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    splitCifCov P1d P1i P2d P2i w =
      ((splitCifCov1 P1d P1i w)⁻¹ + (splitCifCov2 P2d P2i w)⁻¹)⁻¹ := by
  rw [splitCifCov_def, splitCifInv1_of_ne_zero _ _ hw0, splitCifInv2_of_ne_one _ _ hw1]

/-- When `P1d = 0`, `splitCifInv1 0 P1i w = P1i⁻¹` for all `w : ℝ`. -/
@[simp, grind =]
theorem splitCifInv1_zero_left (P1i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifInv1 0 P1i w = P1i⁻¹ := by
  by_cases hw : w = 0
  · subst hw
    rw [splitCifInv1_zero]
    simp only [smul_zero, zero_add]
    exact tendsto_const_nhds.limUnder_eq
  · rw [splitCifInv1_of_ne_zero (0 : Matrix ι ι ℝ) P1i hw, splitCifCov1_def, smul_zero,
      zero_add]

/-- When `P2d = 0`, `splitCifInv2 0 P2i w = P2i⁻¹` for all `w : ℝ`. -/
@[simp, grind =]
theorem splitCifInv2_zero_left (P2i : Matrix ι ι ℝ) (w : ℝ) :
    splitCifInv2 0 P2i w = P2i⁻¹ := by
  rw [splitCifInv2_def, splitCifInv1_zero_left]

/-- When `P1i = 0` and `P1d.PosDef`, `splitCifInv1 P1d 0 w = w • P1d⁻¹` for all `w : ℝ`. -/
@[simp, grind =]
theorem splitCifInv1_zero_right_posDef {P1d : Matrix ι ι ℝ} (hP1d : P1d.PosDef) (w : ℝ) :
    splitCifInv1 P1d 0 w = w • P1d⁻¹ := by
  have hinv (t : ℝ) (ht : t ≠ 0) : (t⁻¹ • P1d + 0)⁻¹ = t • P1d⁻¹ := by
    rw [add_zero]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]
    exact Matrix.mul_nonsing_inv P1d (isUnit_iff_ne_zero.mpr hP1d.det_pos.ne')
  by_cases hw : w = 0
  · subst hw
    rw [splitCifInv1_zero]
    have htend : Filter.Tendsto (fun t : ℝ ↦ t • P1d⁻¹) (𝓝[>] 0) (𝓝 ((0 : ℝ) • P1d⁻¹)) :=
      ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    have hcongr : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹ • P1d + 0)⁻¹) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) • P1d⁻¹)) :=
      htend.congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hinv t (Set.mem_Ioi.mp ht).ne').symm)
    exact hcongr.limUnder_eq
  · rw [splitCifInv1_of_ne_zero _ _ hw, splitCifCov1_def, hinv w hw]

/-- When `P2i = 0` and `P2d.PosDef`, `splitCifInv2 P2d 0 w = (1 - w) • P2d⁻¹` for all `w : ℝ`. -/
@[simp, grind =]
theorem splitCifInv2_zero_right_posDef {P2d : Matrix ι ι ℝ} (hP2d : P2d.PosDef) (w : ℝ) :
    splitCifInv2 P2d 0 w = (1 - w) • P2d⁻¹ := by
  rw [splitCifInv2_def, splitCifInv1_zero_right_posDef hP2d (1 - w)]

end Defs

/-! ### Positivity and Loewner Order Bounds -/

section PositivityOrder

section CovBounds

variable {ι : Type*}

/-- Positive definiteness of `splitCifCov1 P1d P1i w` for `w > 0` when `P1d`, `P1i` are
positive semidefinite and `P1d + P1i` is positive definite. -/
theorem splitCifCov1_posDef {P1d P1i : Matrix ι ι ℝ} (hP1d : P1d.PosSemidef)
    (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef) {w : ℝ} (hw : 0 < w) :
    (splitCifCov1 P1d P1i w).PosDef := by
  rw [splitCifCov1_def]
  exact posDef_inv_smul_add_of_pos hP1d hP1i hP1 hw

/-- Loewner lower bound `P1d + P1i ≤ splitCifCov1 P1d P1i w` for positive-semidefinite `P1d`,
arbitrary `P1i`, and `w ∈ Set.Ioc 0 1`. -/
theorem splitCifCov1_ge {P1d : Matrix ι ι ℝ} (hP1d : P1d.PosSemidef) (P1i : Matrix ι ι ℝ)
    {w : ℝ} (hw : w ∈ Set.Ioc 0 1) :
    P1d + P1i ≤ splitCifCov1 P1d P1i w := by
  rw [splitCifCov1_def]
  exact le_inv_smul_add_of_mem_Ioc hP1d P1i hw

/-- Positive definiteness of `splitCifCov2 P2d P2i w` for `w < 1` when `P2d`, `P2i` are
positive semidefinite and `P2d + P2i` is positive definite. -/
theorem splitCifCov2_posDef {P2d P2i : Matrix ι ι ℝ} (hP2d : P2d.PosSemidef)
    (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) {w : ℝ} (hw : w < 1) :
    (splitCifCov2 P2d P2i w).PosDef := by
  rw [splitCifCov2_def]
  exact posDef_inv_smul_add_of_pos hP2d hP2i hP2 (sub_pos.mpr hw)

/-- Loewner lower bound `P2d + P2i ≤ splitCifCov2 P2d P2i w` for positive-semidefinite `P2d`,
arbitrary `P2i`, and `w ∈ Set.Ico 0 1`. -/
theorem splitCifCov2_ge {P2d : Matrix ι ι ℝ} (hP2d : P2d.PosSemidef) (P2i : Matrix ι ι ℝ)
    {w : ℝ} (hw : w ∈ Set.Ico 0 1) :
    P2d + P2i ≤ splitCifCov2 P2d P2i w := by
  rw [splitCifCov2_def]
  exact le_inv_smul_add_of_mem_Ioc hP2d P2i ⟨sub_pos.mpr hw.2, sub_le_self 1 hw.1⟩

end CovBounds

section InvCovBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive definiteness of `splitCifInv1 P1d P1i w` for `w > 0` when `P1d`, `P1i` are
positive semidefinite and `P1d + P1i` is positive definite. -/
theorem splitCifInv1_posDef_of_pos {P1d P1i : Matrix ι ι ℝ} (hP1d : P1d.PosSemidef)
    (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef) {w : ℝ} (hw : 0 < w) :
    (splitCifInv1 P1d P1i w).PosDef := by
  rw [splitCifInv1_of_ne_zero _ _ hw.ne']
  exact (splitCifCov1_posDef hP1d hP1i hP1 hw).inv

/-- Positive semidefiniteness of `splitCifInv1 P1d P1i w` for `w ≥ 0` when `P1d`, `P1i` are
positive semidefinite and `P1d + P1i` is positive definite. -/
theorem splitCifInv1_posSemidef_of_nonneg {P1d P1i : Matrix ι ι ℝ} (hP1d : P1d.PosSemidef)
    (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef) {w : ℝ} (hw : 0 ≤ w) :
    (splitCifInv1 P1d P1i w).PosSemidef := by
  rcases eq_or_lt_of_le hw with rfl | hpos
  · rw [splitCifInv1_zero]
    exact posSemidef_limUnder_inv_smul_add hP1d hP1i hP1
  · exact (splitCifInv1_posDef_of_pos hP1d hP1i hP1 hpos).posSemidef

/-- Positive definiteness of `splitCifInv2 P2d P2i w` for `w < 1` when `P2d`, `P2i` are
positive semidefinite and `P2d + P2i` is positive definite. -/
theorem splitCifInv2_posDef_of_lt_one {P2d P2i : Matrix ι ι ℝ} (hP2d : P2d.PosSemidef)
    (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) {w : ℝ} (hw : w < 1) :
    (splitCifInv2 P2d P2i w).PosDef := by
  rw [splitCifInv2_def]
  exact splitCifInv1_posDef_of_pos hP2d hP2i hP2 (sub_pos.mpr hw)

/-- Positive semidefiniteness of `splitCifInv2 P2d P2i w` for `w ≤ 1` when `P2d`, `P2i` are
positive semidefinite and `P2d + P2i` is positive definite. -/
theorem splitCifInv2_posSemidef_of_le_one {P2d P2i : Matrix ι ι ℝ} (hP2d : P2d.PosSemidef)
    (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) {w : ℝ} (hw : w ≤ 1) :
    (splitCifInv2 P2d P2i w).PosSemidef := by
  rw [splitCifInv2_def]
  exact splitCifInv1_posSemidef_of_nonneg hP2d hP2i hP2 (sub_nonneg.mpr hw)

/-- Positive definiteness of `splitCifInv1 P1d P1i w + splitCifInv2 P2d P2i w` on `[0, 1]`
under the standing Split CIF positivity hypotheses (`P1d, P1i, P2d, P2i` positive semidefinite
and `P1d + P1i`, `P2d + P2i` positive definite). -/
theorem splitCifInv1_add_splitCifInv2_posDef {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    (splitCifInv1 P1d P1i w + splitCifInv2 P2d P2i w).PosDef := by
  rcases eq_or_lt_of_le hw.1 with rfl | hpos
  · have h1 : (splitCifInv1 P1d P1i 0).PosSemidef :=
      splitCifInv1_posSemidef_of_nonneg hP1d hP1i hP1 le_rfl
    have h2 : (splitCifInv2 P2d P2i 0).PosDef :=
      splitCifInv2_posDef_of_lt_one hP2d hP2i hP2 zero_lt_one
    rw [add_comm]
    exact h2.add_posSemidef h1
  · have h1 : (splitCifInv1 P1d P1i w).PosDef :=
      splitCifInv1_posDef_of_pos hP1d hP1i hP1 hpos
    have h2 : (splitCifInv2 P2d P2i w).PosSemidef :=
      splitCifInv2_posSemidef_of_le_one hP2d hP2i hP2 hw.2
    exact h1.add_posSemidef h2

/-- Positive definiteness of `splitCifCov P1d P1i P2d P2i w` for all `w ∈ Set.Icc 0 1` under the
standing Split CIF positivity hypotheses (`P1d, P1i, P2d, P2i` positive semidefinite and
`P1d + P1i`, `P2d + P2i` positive definite). -/
theorem splitCifCov_posDef {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    (splitCifCov P1d P1i P2d P2i w).PosDef := by
  rw [splitCifCov_def]
  exact (splitCifInv1_add_splitCifInv2_posDef hP1d hP1i hP1 hP2d hP2i hP2 hw).inv

/-- Representation of `splitCifCov` on `(0, 1)` as the Anderson–Duffin parallel sum of
`splitCifCov1` and `splitCifCov2` under the standing Split CIF positivity hypotheses. -/
theorem splitCifCov_eq_parallelSum {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    splitCifCov P1d P1i P2d P2i w =
      Matrix.parallelSum (splitCifCov1 P1d P1i w) (splitCifCov2 P2d P2i w) := by
  rw [splitCifCov_eq_inv_add_inv _ _ _ _ hw.1.ne' hw.2.ne]
  exact ((splitCifCov1_posDef hP1d hP1i hP1 hw.1).parallelSum_eq_inv_add_inv
    (splitCifCov2_posDef hP2d hP2i hP2 hw.2)).symm

/-- Loewner lower bound `Matrix.parallelSum (P1d + P1i) (P2d + P2i) ≤ splitCifCov P1d P1i P2d P2i w`
for `w ∈ Set.Ioo 0 1` under the standing Split CIF positivity hypotheses. -/
theorem splitCifCov_ge_parallelSum_add {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    Matrix.parallelSum (P1d + P1i) (P2d + P2i) ≤ splitCifCov P1d P1i P2d P2i w := by
  rw [splitCifCov_eq_parallelSum hP1d hP1i hP1 hP2d hP2i hP2 hw]
  exact hP1.parallelSum_mono hP2 (splitCifCov1_ge hP1d P1i ⟨hw.1, hw.2.le⟩)
    (splitCifCov2_ge hP2d P2i ⟨hw.1.le, hw.2⟩)

end InvCovBounds

end PositivityOrder

/-! ### Smooth Rational Extension, Continuity, and Boundary Limits -/

private def traceLinearCLM (ι : Type*) [Fintype ι] : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩

section SmoothContinuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-analytic extension of `splitCifInv1 P1d P1i` across `0` onto `Set.Ioi (-δ)` for some
`δ > 0`, preserving Hermitian symmetry on `Set.Ioi (-δ)` and agreeing with `splitCifInv1` on
`Set.Ici 0`, when `P1d`, `P1i` are positive semidefinite and `P1d + P1i` is positive definite. -/
theorem exists_contDiffOn_ext_splitCifInv1 {P1d P1i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef) :
    ∃ δ > 0, ∃ F : ℝ → Matrix ι ι ℝ,
      ContDiffOn ℝ ω F (Set.Ioi (-δ)) ∧
        (∀ t ∈ Set.Ioi (-δ), (F t).IsHermitian) ∧
        (∀ t ∈ Set.Ici 0, F t = splitCifInv1 P1d P1i t) := by
  obtain ⟨δ, hδ_pos, F, hF_cd, hF_herm, _, hF_pos⟩ :=
    exists_contDiffOn_ext_inv_smul_add hP1d hP1i hP1
  refine ⟨δ, hδ_pos, F, hF_cd, hF_herm, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
  · have hcont0 : ContinuousAt F 0 :=
      hF_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hδ_pos))
    have htendF : Filter.Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
      hcont0.tendsto.mono_left nhdsWithin_le_nhds
    have htend_rhs : Filter.Tendsto F (𝓝[>] 0)
        (𝓝 (Filter.limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ (s⁻¹ • P1d + P1i)⁻¹))) :=
      (tendsto_inv_smul_add_zero_left hP1d hP1i hP1).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hF_pos s hs).symm)
    rw [splitCifInv1_zero]
    exact tendsto_nhds_unique htendF htend_rhs
  · rw [hF_pos t hgt, splitCifInv1_of_ne_zero _ _ hgt.ne', splitCifCov1_def]

/-- Real-analytic extension of `splitCifCov P1d P1i P2d P2i` across `[0, 1]` onto an open
interval `Set.Ioo (-δ) (1 + δ)` for some `δ > 0`, taking positive-definite values throughout
`Set.Ioo (-δ) (1 + δ)`, under the standing Split CIF positivity hypotheses. -/
theorem exists_contDiffOn_ext_splitCifCov {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ∃ δ > 0, ∃ Pext : ℝ → Matrix ι ι ℝ,
      ContDiffOn ℝ ω Pext (Set.Ioo (-δ) (1 + δ)) ∧
        (∀ w ∈ Set.Ioo (-δ) (1 + δ), (Pext w).PosDef) ∧
        (∀ w ∈ Set.Icc 0 1, Pext w = splitCifCov P1d P1i P2d P2i w) := by
  obtain ⟨δ₁, hδ₁, F₁, hF₁_cd, hF₁_herm, hF₁_eq⟩ :=
    exists_contDiffOn_ext_splitCifInv1 hP1d hP1i hP1
  obtain ⟨δ₂, hδ₂, F₂, hF₂_cd, hF₂_herm, hF₂_eq⟩ :=
    exists_contDiffOn_ext_splitCifInv1 hP2d hP2i hP2
  let δ₀ : ℝ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  let G : ℝ → Matrix ι ι ℝ := fun w ↦ F₁ w + F₂ (1 - w)
  have hsub₁ : Set.Ioo (-δ₀) (1 + δ₀) ⊆ Set.Ioi (-δ₁) := fun w hw ↦
    lt_of_le_of_lt (neg_le_neg (min_le_left δ₁ δ₂)) hw.1
  have hsub₂ : Set.MapsTo (fun w : ℝ ↦ 1 - w) (Set.Ioo (-δ₀) (1 + δ₀)) (Set.Ioi (-δ₂)) :=
    fun _ hw ↦ Set.mem_Ioi.mpr (by linarith [hw.2, min_le_right δ₁ δ₂])
  have hG_cd : ContDiffOn ℝ ω G (Set.Ioo (-δ₀) (1 + δ₀)) :=
    (hF₁_cd.mono hsub₁).add (hF₂_cd.comp (contDiffOn_const.sub contDiffOn_id) hsub₂)
  have hG_herm : ∀ w ∈ Set.Ioo (-δ₀) (1 + δ₀), (G w).IsHermitian := fun w hw ↦
    (hF₁_herm w (hsub₁ hw)).add (hF₂_herm (1 - w) (hsub₂ hw))
  have hG_eq : ∀ w ∈ Set.Icc 0 1, G w = splitCifInv1 P1d P1i w + splitCifInv2 P2d P2i w :=
    fun w hw ↦ by
      rw [splitCifInv2_def]
      exact congrArg₂ (· + ·) (hF₁_eq w hw.1) (hF₂_eq (1 - w) (sub_nonneg.mpr hw.2))
  have hG_pd_Icc : ∀ w ∈ Set.Icc 0 1, (G w).PosDef := fun w hw ↦ by
    rw [hG_eq w hw]
    exact splitCifInv1_add_splitCifInv2_posDef hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hG_cont0 : ContinuousAt G 0 :=
    hG_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ₀, by linarith [hδ₀]⟩)
  have hG_cont1 : ContinuousAt G 1 :=
    hG_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hδ₀], by linarith [hδ₀]⟩)
  let posSet : Set (Matrix ι ι ℝ) :=
    {M : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M.mulVec x)}
  have hposOpen : IsOpen posSet := by
    convert TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)
  have hnhds0 : G ⁻¹' posSet ∈ 𝓝 (0 : ℝ) :=
    hG_cont0.preimage_mem_nhds <|
      hposOpen.mem_nhds fun x hx ↦ (hG_pd_Icc 0 ⟨le_rfl, zero_le_one⟩).re_dotProduct_pos hx
  have hnhds1 : G ⁻¹' posSet ∈ 𝓝 (1 : ℝ) :=
    hG_cont1.preimage_mem_nhds <|
      hposOpen.mem_nhds fun x hx ↦ (hG_pd_Icc 1 ⟨zero_le_one, le_rfl⟩).re_dotProduct_pos hx
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hnhds0
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hnhds1
  let δ : ℝ := min δ₀ (min r₀ r₁)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hr₀_pos hr₁_pos)
  have hsub_ext : Set.Ioo (-δ) (1 + δ) ⊆ Set.Ioo (-δ₀) (1 + δ₀) := fun w hw ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hw.1,
     lt_of_lt_of_le hw.2 (add_le_add_right (min_le_left _ _) 1)⟩
  have hG_pd_ext : ∀ w ∈ Set.Ioo (-δ) (1 + δ), (G w).PosDef := fun w hw ↦ by
    by_cases hw0 : w < 0
    · have hball : w ∈ Metric.ball (0 : ℝ) r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hw0, neg_lt]
        exact lt_of_le_of_lt (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _))) hw.1
      have hH := hG_herm w (hsub_ext hw)
      exact Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ by
        simpa only [RCLike.re_to_real] using hr₀_ball hball x hx
    · by_cases hw1 : w ≤ 1
      · exact hG_pd_Icc w ⟨not_lt.mp hw0, hw1⟩
      · have hgt : 1 < w := not_le.mp hw1
        have hball : w ∈ Metric.ball (1 : ℝ) r₁ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt), sub_lt_iff_lt_add']
          exact lt_of_lt_of_le hw.2
            (add_le_add_right (le_trans (min_le_right _ _) (min_le_right _ _)) 1)
        have hH := hG_herm w (hsub_ext hw)
        exact Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ by
          simpa only [RCLike.re_to_real] using hr₁_ball hball x hx
  let Pext : ℝ → Matrix ι ι ℝ := fun w ↦ (G w)⁻¹
  refine ⟨δ, hδ, Pext, ?_, ?_, ?_⟩
  · exact contDiffOn_matrix_inv (hG_cd.mono hsub_ext) fun w hw ↦ (hG_pd_ext w hw).det_pos.ne'
  · exact fun w hw ↦ (hG_pd_ext w hw).inv
  · intro w hw
    dsimp only [Pext]
    rw [splitCifCov_def, hG_eq w hw]

/-- Real-analytic extension of `splitCifLogDetObj P1d P1i P2d P2i` across `[0, 1]` onto an open
interval `Set.Ioo (-δ) (1 + δ)` under the standing Split CIF positivity hypotheses. -/
theorem exists_contDiffOn_ext_splitCifLogDetObj {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ∃ δ > 0, ∃ f : ℝ → ℝ,
      ContDiffOn ℝ ω f (Set.Ioo (-δ) (1 + δ)) ∧
        ∀ w ∈ Set.Icc 0 1, f w = splitCifLogDetObj P1d P1i P2d P2i w := by
  obtain ⟨δ, hδ, Pext, hPext_cd, hPext_pd, hPext_eq⟩ :=
    exists_contDiffOn_ext_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2
  refine ⟨δ, hδ, fun w ↦ Real.log (Pext w).det,
    contDiffOn_log_det_matrix hPext_cd fun w hw ↦ (hPext_pd w hw).det_pos.ne', fun w hw ↦ ?_⟩
  dsimp only
  rw [splitCifLogDetObj_def, hPext_eq w hw]

/-- Real-analytic extension of `splitCifTraceObj P1d P1i P2d P2i` across `[0, 1]` onto an open
interval `Set.Ioo (-δ) (1 + δ)` under the standing Split CIF positivity hypotheses. -/
theorem exists_contDiffOn_ext_splitCifTraceObj {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ∃ δ > 0, ∃ f : ℝ → ℝ,
      ContDiffOn ℝ ω f (Set.Ioo (-δ) (1 + δ)) ∧
        ∀ w ∈ Set.Icc 0 1, f w = splitCifTraceObj P1d P1i P2d P2i w := by
  obtain ⟨δ, hδ, Pext, hPext_cd, _, hPext_eq⟩ :=
    exists_contDiffOn_ext_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2
  refine ⟨δ, hδ, fun w ↦ (Pext w).trace,
    (traceLinearCLM ι).contDiff.comp_contDiffOn hPext_cd, fun w hw ↦ ?_⟩
  dsimp only
  rw [splitCifTraceObj_def, hPext_eq w hw]

/-- Continuity of `splitCifCov` on `[0, 1]` under the standing Split CIF positivity hypotheses. -/
theorem splitCifCov_continuousOn_Icc {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContinuousOn (splitCifCov P1d P1i P2d P2i) (Set.Icc 0 1) := by
  obtain ⟨δ, hδ, Pext, hPext_cd, _, hPext_eq⟩ :=
    exists_contDiffOn_ext_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2
  have hsub : Set.Icc 0 1 ⊆ Set.Ioo (-δ) (1 + δ) := fun w hw ↦
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ) hw.1, lt_of_le_of_lt hw.2 (lt_add_of_pos_right 1 hδ)⟩
  exact (hPext_cd.continuousOn.mono hsub).congr fun w hw ↦ (hPext_eq w hw).symm

/-- Continuity of `splitCifDetObj` on `[0, 1]` under the standing Split CIF positivity hypotheses.
-/
theorem splitCifDetObj_continuousOn_Icc {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContinuousOn (splitCifDetObj P1d P1i P2d P2i) (Set.Icc 0 1) := by
  have heq : splitCifDetObj P1d P1i P2d P2i = fun w ↦ (splitCifCov P1d P1i P2d P2i w).det :=
    funext fun w ↦ splitCifDetObj_def P1d P1i P2d P2i w
  rw [heq]
  exact continuous_id.matrix_det.comp_continuousOn
    (splitCifCov_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2)

/-- Continuity of `splitCifLogDetObj` on `[0, 1]` under the standing Split CIF positivity
hypotheses. -/
theorem splitCifLogDetObj_continuousOn_Icc {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContinuousOn (splitCifLogDetObj P1d P1i P2d P2i) (Set.Icc 0 1) := by
  have heq : splitCifLogDetObj P1d P1i P2d P2i =
      fun w ↦ Real.log (splitCifDetObj P1d P1i P2d P2i w) :=
    funext fun w ↦ by rw [splitCifLogDetObj_def, splitCifDetObj_def]
  rw [heq]
  exact (splitCifDetObj_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2).log fun w hw ↦
    (splitCifCov_posDef hP1d hP1i hP1 hP2d hP2i hP2 hw).det_pos.ne'

/-- Continuity of `splitCifTraceObj` on `[0, 1]` under the standing Split CIF positivity
hypotheses. -/
theorem splitCifTraceObj_continuousOn_Icc {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContinuousOn (splitCifTraceObj P1d P1i P2d P2i) (Set.Icc 0 1) := by
  have heq : splitCifTraceObj P1d P1i P2d P2i =
      fun w ↦ (splitCifCov P1d P1i P2d P2i w).trace :=
    funext fun w ↦ splitCifTraceObj_def P1d P1i P2d P2i w
  rw [heq]
  exact continuous_id.matrix_trace.comp_continuousOn
    (splitCifCov_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2)

/-- Right-hand continuity limit of `splitCifCov` as `w → 0⁺` under the standing Split CIF
positivity hypotheses. -/
theorem tendsto_splitCifCov_nhdsGT_zero {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    Filter.Tendsto (splitCifCov P1d P1i P2d P2i) (𝓝[>] 0)
      (𝓝 (splitCifCov P1d P1i P2d P2i 0)) := by
  have hcont := (splitCifCov_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2) 0
    ⟨le_rfl, zero_le_one⟩
  have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds
      (Filter.le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
  exact hcont.tendsto.mono_left hnhds

/-- Left-hand continuity limit of `splitCifCov` as `w → 1⁻` under the standing Split CIF
positivity hypotheses. -/
theorem tendsto_splitCifCov_nhdsLT_one {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    Filter.Tendsto (splitCifCov P1d P1i P2d P2i) (𝓝[<] 1)
      (𝓝 (splitCifCov P1d P1i P2d P2i 1)) := by
  have hcont := (splitCifCov_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2) 1
    ⟨zero_le_one, le_rfl⟩
  have hnhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc 0 1] 1 :=
    le_inf nhdsWithin_le_nhds
      (Filter.le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
  exact hcont.tendsto.mono_left hnhds

/-- Boundary value of `splitCifCov` at `w = 0` equals `Filter.limUnder (𝓝[>] 0)` under the
standing Split CIF positivity hypotheses. -/
theorem splitCifCov_zero_eq_limUnder {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    splitCifCov P1d P1i P2d P2i 0 =
      Filter.limUnder (𝓝[>] (0 : ℝ)) (splitCifCov P1d P1i P2d P2i) :=
  (tendsto_splitCifCov_nhdsGT_zero hP1d hP1i hP1 hP2d hP2i hP2).limUnder_eq.symm

/-- Boundary value of `splitCifCov` at `w = 1` equals `Filter.limUnder (𝓝[<] 1)` under the
standing Split CIF positivity hypotheses. -/
theorem splitCifCov_one_eq_limUnder {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    splitCifCov P1d P1i P2d P2i 1 =
      Filter.limUnder (𝓝[<] (1 : ℝ)) (splitCifCov P1d P1i P2d P2i) :=
  (tendsto_splitCifCov_nhdsLT_one hP1d hP1i hP1 hP2d hP2i hP2).limUnder_eq.symm

/-- `C^n` regularity of `splitCifCov` within `[0, 1]` at every `w ∈ [0, 1]` under the standing
Split CIF positivity hypotheses. -/
theorem splitCifCov_contDiffWithinAt_Icc {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    ContDiffWithinAt ℝ n (splitCifCov P1d P1i P2d P2i) (Set.Icc 0 1) w := by
  obtain ⟨δ, hδ, Pext, hPext_cd, _, hPext_eq⟩ :=
    exists_contDiffOn_ext_splitCifCov hP1d hP1i hP1 hP2d hP2i hP2
  have hsub : Set.Icc 0 1 ⊆ Set.Ioo (-δ) (1 + δ) := fun t ht ↦
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht.1, lt_of_le_of_lt ht.2 (lt_add_of_pos_right 1 hδ)⟩
  have hcd : ContDiffOn ℝ n (splitCifCov P1d P1i P2d P2i) (Set.Icc 0 1) :=
    ((hPext_cd.of_le le_top).mono hsub).congr fun t ht ↦ (hPext_eq t ht).symm
  exact hcd w hw

/-- `C^n` regularity of `splitCifCov` on `(0, 1)` under the standing Split CIF positivity
hypotheses. -/
theorem splitCifCov_contDiffOn_Ioo {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContDiffOn ℝ n (splitCifCov P1d P1i P2d P2i) (Set.Ioo 0 1) := fun _ hw ↦
  (splitCifCov_contDiffWithinAt_Icc hP1d hP1i hP1 hP2d hP2i hP2 ⟨hw.1.le, hw.2.le⟩).mono
    Set.Ioo_subset_Icc_self

/-- `C^n` regularity of `splitCifCov` at any interior point `w ∈ (0, 1)` under the standing Split
CIF positivity hypotheses. -/
theorem splitCifCov_contDiffAt_of_mem_Ioo {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ n (splitCifCov P1d P1i P2d P2i) w :=
  (splitCifCov_contDiffOn_Ioo hP1d hP1i hP1 hP2d hP2i hP2).contDiffAt (isOpen_Ioo.mem_nhds hw)

private lemma splitCifCov_contDiffOn_Icc {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContDiffOn ℝ n (splitCifCov P1d P1i P2d P2i) (Set.Icc 0 1) := fun _ hw ↦
  splitCifCov_contDiffWithinAt_Icc hP1d hP1i hP1 hP2d hP2i hP2 hw

/-- `C^n` regularity of `splitCifDetObj` within `[0, 1]` at every `w ∈ [0, 1]` under the standing
Split CIF positivity hypotheses. -/
theorem splitCifDetObj_contDiffWithinAt_Icc {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    ContDiffWithinAt ℝ n (splitCifDetObj P1d P1i P2d P2i) (Set.Icc 0 1) w := by
  have hcov := splitCifCov_contDiffWithinAt_Icc (n := n) hP1d hP1i hP1 hP2d hP2i hP2 hw
  have hdet :=
    (Matrix.contDiff_det.contDiffAt (x := splitCifCov P1d P1i P2d P2i w)).comp_contDiffWithinAt w
      hcov
  have heq : splitCifDetObj P1d P1i P2d P2i = Matrix.det ∘ splitCifCov P1d P1i P2d P2i :=
    funext fun t ↦ splitCifDetObj_def P1d P1i P2d P2i t
  rwa [← heq] at hdet

/-- `C^n` regularity of `splitCifDetObj` on `(0, 1)` under the standing Split CIF positivity
hypotheses. -/
theorem splitCifDetObj_contDiffOn_Ioo {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContDiffOn ℝ n (splitCifDetObj P1d P1i P2d P2i) (Set.Ioo 0 1) := fun _ hw ↦
  (splitCifDetObj_contDiffWithinAt_Icc hP1d hP1i hP1 hP2d hP2i hP2 ⟨hw.1.le, hw.2.le⟩).mono
    Set.Ioo_subset_Icc_self

/-- `C^n` regularity of `splitCifDetObj` at any interior point `w ∈ (0, 1)` under the standing
Split CIF positivity hypotheses. -/
theorem splitCifDetObj_contDiffAt_of_mem_Ioo {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ n (splitCifDetObj P1d P1i P2d P2i) w :=
  (splitCifDetObj_contDiffOn_Ioo hP1d hP1i hP1 hP2d hP2i hP2).contDiffAt (isOpen_Ioo.mem_nhds hw)

/-- `C^n` regularity of `splitCifLogDetObj` within `[0, 1]` at every `w ∈ [0, 1]` under the
standing Split CIF positivity hypotheses. -/
theorem splitCifLogDetObj_contDiffWithinAt_Icc {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    ContDiffWithinAt ℝ n (splitCifLogDetObj P1d P1i P2d P2i) (Set.Icc 0 1) w := by
  have hlog := contDiffOn_log_det_matrix
    (splitCifCov_contDiffOn_Icc (n := n) hP1d hP1i hP1 hP2d hP2i hP2) fun t ht ↦
      (splitCifCov_posDef hP1d hP1i hP1 hP2d hP2i hP2 ht).det_pos.ne'
  have heq : splitCifLogDetObj P1d P1i P2d P2i =
      fun t ↦ Real.log (splitCifCov P1d P1i P2d P2i t).det :=
    funext fun t ↦ splitCifLogDetObj_def P1d P1i P2d P2i t
  rw [heq]
  exact hlog w hw

/-- `C^n` regularity of `splitCifLogDetObj` on `(0, 1)` under the standing Split CIF positivity
hypotheses. -/
theorem splitCifLogDetObj_contDiffOn_Ioo {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContDiffOn ℝ n (splitCifLogDetObj P1d P1i P2d P2i) (Set.Ioo 0 1) := fun _ hw ↦
  (splitCifLogDetObj_contDiffWithinAt_Icc hP1d hP1i hP1 hP2d hP2i hP2 ⟨hw.1.le, hw.2.le⟩).mono
    Set.Ioo_subset_Icc_self

/-- `C^n` regularity of `splitCifLogDetObj` at any interior point `w ∈ (0, 1)` under the standing
Split CIF positivity hypotheses. -/
theorem splitCifLogDetObj_contDiffAt_of_mem_Ioo {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ n (splitCifLogDetObj P1d P1i P2d P2i) w :=
  (splitCifLogDetObj_contDiffOn_Ioo hP1d hP1i hP1 hP2d hP2i hP2).contDiffAt
    (isOpen_Ioo.mem_nhds hw)

/-- `C^n` regularity of `splitCifTraceObj` within `[0, 1]` at every `w ∈ [0, 1]` under the
standing Split CIF positivity hypotheses. -/
theorem splitCifTraceObj_contDiffWithinAt_Icc {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    ContDiffWithinAt ℝ n (splitCifTraceObj P1d P1i P2d P2i) (Set.Icc 0 1) w := by
  have htr := (traceLinearCLM ι).contDiff.comp_contDiffWithinAt
    (splitCifCov_contDiffWithinAt_Icc (n := n) hP1d hP1i hP1 hP2d hP2i hP2 hw)
  have heq : splitCifTraceObj P1d P1i P2d P2i =
      (traceLinearCLM ι) ∘ splitCifCov P1d P1i P2d P2i :=
    funext fun t ↦ splitCifTraceObj_def P1d P1i P2d P2i t
  rw [heq]
  exact htr

/-- `C^n` regularity of `splitCifTraceObj` on `(0, 1)` under the standing Split CIF positivity
hypotheses. -/
theorem splitCifTraceObj_contDiffOn_Ioo {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ContDiffOn ℝ n (splitCifTraceObj P1d P1i P2d P2i) (Set.Ioo 0 1) := fun _ hw ↦
  (splitCifTraceObj_contDiffWithinAt_Icc hP1d hP1i hP1 hP2d hP2i hP2 ⟨hw.1.le, hw.2.le⟩).mono
    Set.Ioo_subset_Icc_self

/-- `C^n` regularity of `splitCifTraceObj` at any interior point `w ∈ (0, 1)` under the standing
Split CIF positivity hypotheses. -/
theorem splitCifTraceObj_contDiffAt_of_mem_Ioo {n : ℕ∞ω} {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ n (splitCifTraceObj P1d P1i P2d P2i) w :=
  (splitCifTraceObj_contDiffOn_Ioo hP1d hP1i hP1 hP2d hP2i hP2).contDiffAt
    (isOpen_Ioo.mem_nhds hw)

end SmoothContinuity

/-! ### Optimization Problems and Objective Equivalence -/

section Optimization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalence of minimizers on `[0, 1]` between `splitCifDetObj` and `splitCifLogDetObj` for
`w ∈ Set.Icc 0 1` under the standing Split CIF positivity hypotheses. -/
theorem isMinOn_splitCifDetObj_iff_logDetObj {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    IsMinOn (splitCifDetObj P1d P1i P2d P2i) (Set.Icc 0 1) w ↔
      IsMinOn (splitCifLogDetObj P1d P1i P2d P2i) (Set.Icc 0 1) w := by
  have hw_pos : 0 < (splitCifCov P1d P1i P2d P2i w).det :=
    (splitCifCov_posDef hP1d hP1i hP1 hP2d hP2i hP2 hw).det_pos
  refine forall₂_congr fun y hy ↦ ?_
  have hy_pos : 0 < (splitCifCov P1d P1i P2d P2i y).det :=
    (splitCifCov_posDef hP1d hP1i hP1 hP2d hP2i hP2 hy).det_pos
  dsimp only [Set.mem_ofPred_eq]
  rw [splitCifDetObj_def, splitCifDetObj_def, splitCifLogDetObj_def, splitCifLogDetObj_def,
    Real.log_le_log_iff hw_pos hy_pos]

/-- Existence of a minimizer of `splitCifDetObj` on `[0, 1]` under the standing Split CIF
positivity hypotheses. -/
theorem exists_isMinOn_splitCifDetObj {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ∃ w ∈ Set.Icc (0 : ℝ) 1, IsMinOn (splitCifDetObj P1d P1i P2d P2i) (Set.Icc 0 1) w :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (splitCifDetObj_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2)

/-- Existence of a minimizer of `splitCifLogDetObj` on `[0, 1]` under the standing Split CIF
positivity hypotheses. -/
theorem exists_isMinOn_splitCifLogDetObj {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ∃ w ∈ Set.Icc (0 : ℝ) 1, IsMinOn (splitCifLogDetObj P1d P1i P2d P2i) (Set.Icc 0 1) w :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (splitCifLogDetObj_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2)

/-- Existence of a minimizer of `splitCifTraceObj` on `[0, 1]` under the standing Split CIF
positivity hypotheses. -/
theorem exists_isMinOn_splitCifTraceObj {P1d P1i P2d P2i : Matrix ι ι ℝ}
    (hP1d : P1d.PosSemidef) (hP1i : P1i.PosSemidef) (hP1 : (P1d + P1i).PosDef)
    (hP2d : P2d.PosSemidef) (hP2i : P2i.PosSemidef) (hP2 : (P2d + P2i).PosDef) :
    ∃ w ∈ Set.Icc (0 : ℝ) 1, IsMinOn (splitCifTraceObj P1d P1i P2d P2i) (Set.Icc 0 1) w :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (splitCifTraceObj_continuousOn_Icc hP1d hP1i hP1 hP2d hP2i hP2)

end Optimization

end Papers.arxiv_2606_27260.SplitCif
