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

public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weno7
public import Papers.arxiv_2608_01304.LineNewtonJacobian

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Statement Discrepancies, Counterexamples, and Repaired Counterparts

Self-contained formalization of the four compiled mathematical statement discrepancies in Yuan Liu
and Jianliang Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping methods for
static Hamilton-Jacobi equations* (`arXiv:2608.01304v1`), together with general algebraic comparison
identities, unintended-behavior counterexamples under all standing and local assumptions of the
paper ($F > 0$, $\Delta x > 0$, $\Delta y > 0$, strict Lax–Friedrichs viscosity domination
$1 + |v_1 / F| < \alpha^x$ and $1 + |v_2 / F| < \alpha^y$, smooth-locus differentiability, and
$\varepsilon_{\mathrm{weno}} > 0$), and their repaired counterparts.

## Main declarations

* `Papers.arxiv_2608_01304.literalPointwiseLFStep`,
  `Papers.arxiv_2608_01304.literalPointwiseLFStep_eq_add_pointwiseLFUpdate`,
  `Papers.arxiv_2608_01304.literalPointwiseLFStep_sub_pointwiseLFStep`,
  `Papers.arxiv_2608_01304.literalPointwiseLFStep_eq_two_mul_of_residual_zero`,
  `Papers.arxiv_2608_01304.erratum1_h8_strict_viscosity_counterexample`.
* `Papers.arxiv_2608_01304.colResidualComponent_sub_literalColResidualComponent`,
  `Papers.arxiv_2608_01304.colResidualVec_sub_literalColResidualVec_apply`,
  `Papers.arxiv_2608_01304.literalColJacobian`,
  `Papers.arxiv_2608_01304.hasFDerivAt_literalColResidualVec`,
  `Papers.arxiv_2608_01304.literalColJacobian_diag_neg_and_ne`,
  `Papers.arxiv_2608_01304.erratum2_h10_strict_viscosity_counterexample`.
* `Papers.arxiv_2608_01304.literalRowJacobian_apply_self`,
  `Papers.arxiv_2608_01304.literalRowJacobian_subdiag`,
  `Papers.arxiv_2608_01304.literalRowJacobian_superdiag`,
  `Papers.arxiv_2608_01304.literalRowJacobian_subdiag_sub_rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.literalRowJacobian_superdiag_sub_rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.erratum3_h15_singular_jacobian_counterexample`.
* `Papers.arxiv_2608_01304.literalWeno7Beta2`, `Papers.arxiv_2608_01304.literalWeno7Beta`,
  `Papers.arxiv_2608_01304.literalWeno7Weights`,
  `Papers.arxiv_2608_01304.literalWeno7Beta2_eq_sub_ten_sq`,
  `Papers.arxiv_2608_01304.literalWeno7Beta2_const`,
  `Papers.arxiv_2608_01304.hjWeno7DiffLeft_affine`,
  `Papers.arxiv_2608_01304.erratum4_w6_weno7_beta2_counterexample`.

## Source correspondence

`report_staticHJ_arxiv.tex` (`arXiv:2608.01304v1`):
* `\label{h8}` (lines 214–222): `Papers.arxiv_2608_01304.literalPointwiseLFStep`,
  `Papers.arxiv_2608_01304.literalPointwiseLFStep_sub_pointwiseLFStep`,
  `Papers.arxiv_2608_01304.erratum1_h8_strict_viscosity_counterexample`.
* `\label{h10}` (line 246) and `\label{h13}` (line 289):
  `Papers.arxiv_2608_01304.colResidualComponent_sub_literalColResidualComponent`,
  `Papers.arxiv_2608_01304.literalColJacobian`,
  `Papers.arxiv_2608_01304.hasFDerivAt_literalColResidualVec`,
  `Papers.arxiv_2608_01304.erratum2_h10_strict_viscosity_counterexample`.
* `\label{h14}`–`\label{h15}` (lines 297, 314–315):
  `Papers.arxiv_2608_01304.literalRowJacobian_subdiag_sub_rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.literalRowJacobian_superdiag_sub_rowNewtonJacobian`,
  `Papers.arxiv_2608_01304.erratum3_h15_singular_jacobian_counterexample`.
* `\label{w3}` (line 448) and `\label{w6}` (lines 480–482):
  `Papers.arxiv_2608_01304.literalWeno7Beta2`, `Papers.arxiv_2608_01304.literalWeno7Beta`,
  `Papers.arxiv_2608_01304.literalWeno7Weights`,
  `Papers.arxiv_2608_01304.literalWeno7Beta2_eq_sub_ten_sq`,
  `Papers.arxiv_2608_01304.erratum4_w6_weno7_beta2_counterexample`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_01304

/-! ### 1. Discrepancy 1: Point-Wise Sweeping Update (`\label{h8}`, lines 214–222) -/

section Erratum1PointwiseStep

/-- Uncorrected point-wise Lax–Friedrichs right-hand side retaining $T^{\mathrm{old}}_{i,j} +$
outside the bracket while omitting $-2 T^{\mathrm{old}}_{i,j}$ inside both diffusive numerators.
-/
noncomputable def literalPointwiseLFStep (H : ℝ → ℝ → ℝ)
    (αx αy Δx Δy fVal tOld tW tE tS tN : ℝ) : ℝ :=
  tOld + (1 / (αx / Δx + αy / Δy)) *
    (fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
      αx * ((tE + tW) / (2 * Δx)) + αy * ((tN + tS) / (2 * Δy)))
lemma literalPointwiseLFStep_def (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal : ℝ) :
    literalPointwiseLFStep H αx αy Δx Δy fVal = fun tOld tW tE tS tN ↦
      tOld + (1 / (αx / Δx + αy / Δy)) *
        (fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
          αx * ((tE + tW) / (2 * Δx)) + αy * ((tN + tS) / (2 * Δy))) := rfl
@[simp, grind =] lemma literalPointwiseLFStep_apply (H : ℝ → ℝ → ℝ)
    (αx αy Δx Δy fVal tOld tW tE tS tN : ℝ) :
    literalPointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN =
      tOld + (1 / (αx / Δx + αy / Δy)) *
        (fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
          αx * ((tE + tW) / (2 * Δx)) + αy * ((tN + tS) / (2 * Δy))) := rfl

/-- Decomposition expressing `literalPointwiseLFStep` as `tOld + pointwiseLFUpdate`. -/
theorem literalPointwiseLFStep_eq_add_pointwiseLFUpdate (H : ℝ → ℝ → ℝ)
    (αx αy Δx Δy fVal tOld tW tE tS tN : ℝ) :
    literalPointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN =
      tOld + pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN := by
  rw [literalPointwiseLFStep_apply, pointwiseLFUpdate_apply]

/-- Exact algebraic discrepancy identity for `literalPointwiseLFStep`: whenever
$\alpha^x / \Delta x + \alpha^y / \Delta y \neq 0$, the literal printed formula exceeds the
repaired Gauss–Seidel step `pointwiseLFStep` by exactly `tOld`. -/
theorem literalPointwiseLFStep_sub_pointwiseLFStep (H : ℝ → ℝ → ℝ)
    {αx αy Δx Δy : ℝ} (hD : αx / Δx + αy / Δy ≠ 0) (fVal tOld tW tE tS tN : ℝ) :
    literalPointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN -
      pointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN = tOld := by
  rw [literalPointwiseLFStep_eq_add_pointwiseLFUpdate,
    pointwiseLFStep_eq_pointwiseLFUpdate H hD, add_sub_cancel_right]

/-- At any exact discrete steady state (`lfCellStencilResidual = 0`) with
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, the repaired updates `pointwiseLFStep` and
`pointwiseLFUpdate` preserve `tOld`, whereas `literalPointwiseLFStep` doubles `tOld`. -/
theorem literalPointwiseLFStep_eq_two_mul_of_residual_zero (H : ℝ → ℝ → ℝ)
    {αx αy Δx Δy fVal tOld tW tE tS tN : ℝ} (hD : 0 < αx / Δx + αy / Δy)
    (hres : lfCellStencilResidual H αx αy Δx Δy fVal tOld tW tE tS tN = 0) :
    pointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN = tOld ∧
      pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN = tOld ∧
      literalPointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN = 2 * tOld := by
  have hstep : pointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN = tOld :=
    (pointwiseLFStep_eq_self_iff H hD fVal tOld tW tE tS tN).mpr hres
  have hupd : pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN = tOld :=
    (pointwiseLFStep_eq_pointwiseLFUpdate H hD.ne' fVal tOld tW tE tS tN).symm.trans hstep
  refine ⟨hstep, hupd, ?_⟩
  rw [literalPointwiseLFStep_eq_add_pointwiseLFUpdate, hupd]; ring

/-- Counterexample for `literalPointwiseLFStep` on a `Fin 3 × Fin 3` grid for the moving-fluid
generalized
Eikonal Hamiltonian `generalizedEikonal2D (1/2) (1/4) 2` (`F = 2 > 0`, `v = (1/2, 1/4)`), uniform
mesh `Δx = Δy = 1 > 0`, strict viscosity parameters `αx = 5/2 > 5/4 = 1 + |v_1/F|` and
`αy = 9/4 > 9/8 = 1 + |v_2/F|`, and smooth affine steady state
`T(i, j) = (3/5) * i + (4/5) * j + 1` with `f ≡ 3/4`: the discrete residual vanishes and both
repaired updates fix `T 1 1 = 12/5`, whereas `literalPointwiseLFStep` evaluates to `24/5 ≠ T 1 1`.
-/
theorem erratum1_h8_strict_viscosity_counterexample :
    let v1 : ℝ := 1 / 2; let v2 : ℝ := 1 / 4; let Fval : ℝ := 2
    let H : Fin 3 → Fin 3 → ℝ → ℝ → ℝ := fun _ _ ↦ generalizedEikonal2D v1 v2 Fval
    let αx : ℝ := lfViscosityParam 2 (1 / 4); let αy : ℝ := lfViscosityParam 2 (1 / 8)
    let Δx : ℝ := 1; let Δy : ℝ := 1
    let T : Fin 3 → Fin 3 → ℝ := fun i j ↦ (3 / 5 : ℝ) * (i : ℝ) + (4 / 5 : ℝ) * (j : ℝ) + 1
    let f : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 3 / 4
    (0 < Fval ∧ 0 < Δx ∧ 0 < Δy ∧ 1 + |v1 / Fval| < αx ∧ 1 + |v2 / Fval| < αy ∧
        |generalizedEikonalDerivU v1 v2 Fval (3 / 5) (4 / 5)| < αx ∧
        |generalizedEikonalDerivV v1 v2 Fval (3 / 5) (4 / 5)| < αy) ∧
      lfResidual2D H αx αy Δx Δy T f 1 1 (by omega) (by omega) (by omega) (by omega) = 0 ∧
      (T 1 1 = 12 / 5 ∧
        pointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1) (T 0 1) (T 2 1) (T 1 0) (T 1 2) =
          T 1 1 ∧
        pointwiseLFUpdate (H 1 1) αx αy Δx Δy (f 1 1) (T 0 1) (T 2 1) (T 1 0) (T 1 2) = T 1 1) ∧
      (literalPointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1)
          (T 0 1) (T 2 1) (T 1 0) (T 1 2) = 24 / 5 ∧
        literalPointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1)
          (T 0 1) (T 2 1) (T 1 0) (T 1 2) ≠ T 1 1) := by
  intro v1 v2 Fval H αx αy Δx Δy T f
  have hF : 0 < Fval := by norm_num [Fval]
  have hα : (1 : ℝ) < 2 := by norm_num
  have hbX : |v1 / Fval| ≤ 1 / 4 := by norm_num [v1, Fval]
  have hbY : |v2 / Fval| ≤ 1 / 8 := by norm_num [v2, Fval]
  have hD : 0 < αx / Δx + αy / Δy := by simp only [αx, αy, lfViscosityParam_apply, Δx, Δy]; norm_num
  have hT11 : T 1 1 = 12 / 5 := by norm_num [T]
  have hres : lfResidual2D H αx αy Δx Δy T f 1 1
      (by omega) (by omega) (by omega) (by omega) = 0 := by
    simp only [lfResidual2D_apply, lfCellStencilResidual_apply, H, generalizedEikonal2D_apply,
      T, f, Δx, Δy, v1, v2, Fval]; norm_num
  have hresCell : lfCellStencilResidual (H 1 1) αx αy Δx Δy (f 1 1)
      (T 1 1) (T 0 1) (T 2 1) (T 1 0) (T 1 2) = 0 := hres
  have hsteady := literalPointwiseLFStep_eq_two_mul_of_residual_zero (H 1 1) hD hresCell
  have hlit_val : literalPointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1)
      (T 0 1) (T 2 1) (T 1 0) (T 1 2) = 24 / 5 := by rw [hsteady.2.2, hT11]; norm_num
  refine ⟨⟨hF, by norm_num [Δx], by norm_num [Δy],
      one_add_abs_lt_lfViscosityParam hα (by norm_num) hbX,
      one_add_abs_lt_lfViscosityParam hα (by norm_num) hbY,
      abs_generalizedEikonalDerivU_lt_lfViscosityParam hα (by norm_num) hbX hF,
      abs_generalizedEikonalDerivV_lt_lfViscosityParam hα (by norm_num) hbY hF⟩,
    hres, ⟨hT11, hsteady.1, hsteady.2.1⟩, hlit_val, ?_⟩
  rw [hlit_val, hT11]; norm_num

end Erratum1PointwiseStep

/-! ### 2. Discrepancy 2: Column-Wise Residual Diagonal Sign (`\label{h10}`, line 246) -/

section Erratum2ColumnSign

/-- Exact algebraic discrepancy between the repaired column residual component
`colResidualComponent` and `literalColResidualComponent`. -/
theorem colResidualComponent_sub_literalColResidualComponent (H : ℝ → ℝ → ℝ)
    (αx αy Δx Δy fVal tC tW tE tS tN : ℝ) :
    colResidualComponent H αx αy Δx Δy fVal tC tW tE tS tN -
      literalColResidualComponent H αx αy Δx Δy fVal tC tW tE tS tN =
      2 * (αx / Δx + αy / Δy) * tC := by
  rw [colResidualComponent_apply, literalColResidualComponent_apply]; ring

/-- Componentwise discrepancy identity between `colResidualVec` and `literalColResidualVec`. -/
theorem colResidualVec_sub_literalColResidualVec_apply {M : ℕ}
    (Hcol : Fin (M - 2) → ℝ → ℝ → ℝ) (αx αy Δx Δy tTop tBot : ℝ)
    (tS tN fCol Tcol : Fin (M - 2) → ℝ) (k : Fin (M - 2)) :
    colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol k -
      literalColResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol k =
      2 * (αx / Δx + αy / Δy) * Tcol k := by
  rw [colResidualVec_apply, literalColResidualVec_apply]
  exact colResidualComponent_sub_literalColResidualComponent (Hcol k) αx αy Δx Δy _ _ _ _ _ _

/-- Tridiagonal Jacobian of `literalColResidualVec`, carrying the negated main diagonal
$-(\alpha^x / \Delta x + \alpha^y / \Delta y)$. -/
noncomputable def literalColJacobian (M : ℕ) (αx αy Δx Δy : ℝ) (Hu : Fin (M - 2) → ℝ) :
    Matrix (Fin (M - 2)) (Fin (M - 2)) ℝ :=
  Matrix.tridiag (M - 2) (fun _ ↦ -(αx / Δx + αy / Δy))
    (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu)
lemma literalColJacobian_def (M : ℕ) (αx αy Δx Δy : ℝ) (Hu : Fin (M - 2) → ℝ) :
    literalColJacobian M αx αy Δx Δy Hu =
      Matrix.tridiag (M - 2) (fun _ ↦ -(αx / Δx + αy / Δy))
        (colJacobianSubdiag M Δx αx Hu) (colJacobianSuperdiag M Δx αx Hu) := rfl
@[simp, grind =] lemma literalColJacobian_apply_self (M : ℕ) (αx αy Δx Δy : ℝ)
    (Hu : Fin (M - 2) → ℝ) (k : Fin (M - 2)) :
    literalColJacobian M αx αy Δx Δy Hu k k = -(αx / Δx + αy / Δy) := by
  rw [literalColJacobian_def, Matrix.tridiag_apply_self]
@[simp, grind =] lemma literalColJacobian_subdiag (M : ℕ) (αx αy Δx Δy : ℝ)
    (Hu : Fin (M - 2) → ℝ) (k : Fin ((M - 2) - 1)) :
    literalColJacobian M αx αy Δx Δy Hu ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
      -Hu ⟨k.1 + 1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := by
  rw [literalColJacobian_def, Matrix.tridiag_subdiag, colJacobianSubdiag_apply]
@[simp, grind =] lemma literalColJacobian_superdiag (M : ℕ) (αx αy Δx Δy : ℝ)
    (Hu : Fin (M - 2) → ℝ) (k : Fin ((M - 2) - 1)) :
    literalColJacobian M αx αy Δx Δy Hu ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      Hu ⟨k.1, by omega⟩ / (2 * Δx) - αx / (2 * Δx) := by
  rw [literalColJacobian_def, Matrix.tridiag_superdiag, colJacobianSuperdiag_apply]

/-- Exact Fréchet derivative of `literalColResidualVec`: differentiating the negated-diagonal
residual produces `literalColJacobian` with negative diagonal $-(\alpha^x / \Delta x + \alpha^y /
\Delta y)$ rather than `colNewtonJacobian`. -/
theorem hasFDerivAt_literalColResidualVec {M : ℕ} (Hcol : Fin (M - 2) → ℝ → ℝ → ℝ)
    (αx αy Δx Δy tTop tBot : ℝ) (tS tN fCol Tcol Hu : Fin (M - 2) → ℝ)
    (hH : ∀ r : Fin (M - 2),
      HasDerivAt (fun u ↦ Hcol r u ((tN r - tS r) / (2 * Δy))) (Hu r)
        ((colNeighborRight tBot Tcol r - colNeighborLeft tTop Tcol r) / (2 * Δx))) :
    HasFDerivAt (literalColResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (literalColJacobian M αx αy Δx Δy Hu)))
      Tcol := by
  have hRep := hasFDerivAt_colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol Tcol Hu hH
  let shiftL : (Fin (M - 2) → ℝ) →L[ℝ] (Fin (M - 2) → ℝ) :=
    (2 * (αx / Δx + αy / Δy)) • ContinuousLinearMap.id ℝ (Fin (M - 2) → ℝ)
  have hShift : HasFDerivAt (fun x : Fin (M - 2) → ℝ ↦ shiftL x) shiftL Tcol :=
    shiftL.hasFDerivAt
  have hEq : literalColResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol =
      fun x ↦ colResidualVec Hcol αx αy Δx Δy tTop tBot tS tN fCol x - shiftL x := by
    ext x k
    simp only [Pi.sub_apply, shiftL, smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith [colResidualVec_sub_literalColResidualVec_apply Hcol αx αy Δx Δy tTop tBot
      tS tN fCol x k]
  rw [hEq]
  refine (hRep.sub hShift).congr_fderiv ?_
  ext v r
  simp only [sub_apply, shiftL, smul_apply, ContinuousLinearMap.id_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    colNewtonJacobian_def, literalColJacobian_def, Matrix.mulVec_tridiag_apply,
    colJacobianDiag_apply]
  ring

/-- Sign opposition between the diagonal of `literalColJacobian` and the positive diagonal of
`colNewtonJacobian` whenever $0 < \alpha^x / \Delta x + \alpha^y / \Delta y$. -/
theorem literalColJacobian_diag_neg_and_ne {M : ℕ} {αx αy Δx Δy : ℝ}
    (hD : 0 < αx / Δx + αy / Δy) (Hu : Fin (M - 2) → ℝ) (k : Fin (M - 2)) :
    literalColJacobian M αx αy Δx Δy Hu k k < 0 ∧
      0 < colNewtonJacobian M αx αy Δx Δy Hu k k ∧
      literalColJacobian M αx αy Δx Δy Hu k k ≠ colNewtonJacobian M αx αy Δx Δy Hu k k := by
  rw [literalColJacobian_apply_self, colNewtonJacobian_apply_self]
  exact ⟨neg_lt_zero.mpr hD, hD, by linarith⟩

/-- Counterexample for `literalColResidualVec` and `literalColJacobian` on the `Fin 3 × Fin 3`
generalized Eikonal setup
`generalizedEikonal2D (1/2) (1/4) 2` (`F = 2 > 0`, `v = (1/2, 1/4)`, `Δx = Δy = 1 > 0`,
`αx = 5/2 > 5/4`, `αy = 9/4 > 9/8`, `T(i, j) = (3/5) * i + (4/5) * j + 1`, `f ≡ 3/4`):
`lfResidual2D = 0` and repaired `colResidualVec = 0`, whereas `literalColResidualVec ≠ 0` (its
entry equals `-114/5`) and its Fréchet derivative has negative diagonal `-19/4 < 0` in contrast to
`colNewtonJacobian` diagonal `+19/4 > 0`. -/
theorem erratum2_h10_strict_viscosity_counterexample :
    let v1 : ℝ := 1 / 2; let v2 : ℝ := 1 / 4; let Fval : ℝ := 2
    let H : Fin 3 → Fin 3 → ℝ → ℝ → ℝ := fun _ _ ↦ generalizedEikonal2D v1 v2 Fval
    let αx : ℝ := lfViscosityParam 2 (1 / 4); let αy : ℝ := lfViscosityParam 2 (1 / 8)
    let Δx : ℝ := 1; let Δy : ℝ := 1
    let T : Fin 3 → Fin 3 → ℝ := fun i j ↦ (3 / 5 : ℝ) * (i : ℝ) + (4 / 5 : ℝ) * (j : ℝ) + 1
    let f : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 3 / 4
    let Tcol := extractColumn T 1
    let Hu : Fin (3 - 2) → ℝ := fun _ ↦ generalizedEikonalDerivU v1 v2 Fval (3 / 5) (4 / 5)
    let FcolRep := colResidualVec (M := 3) (fun r ↦ H ⟨r.1 + 1, by omega⟩ 1) αx αy Δx Δy
      (T 0 1) (T 2 1) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 0) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 2)
      (fun r ↦ f ⟨r.1 + 1, by omega⟩ 1)
    let FcolLit := literalColResidualVec (M := 3) (fun r ↦ H ⟨r.1 + 1, by omega⟩ 1) αx αy Δx Δy
      (T 0 1) (T 2 1) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 0) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 2)
      (fun r ↦ f ⟨r.1 + 1, by omega⟩ 1)
    (0 < Fval ∧ 0 < Δx ∧ 0 < Δy ∧ 1 + |v1 / Fval| < αx ∧ 1 + |v2 / Fval| < αy) ∧
      lfResidual2D H αx αy Δx Δy T f 1 1 (by omega) (by omega) (by omega) (by omega) = 0 ∧
      FcolRep Tcol = 0 ∧ (FcolLit Tcol 0 = -114 / 5 ∧ FcolLit Tcol ≠ 0) ∧
      (HasFDerivAt FcolLit
          (LinearMap.toContinuousLinearMap (Matrix.toLin' (literalColJacobian 3 αx αy Δx Δy Hu)))
          Tcol ∧
        literalColJacobian 3 αx αy Δx Δy Hu 0 0 = -19 / 4 ∧
        literalColJacobian 3 αx αy Δx Δy Hu 0 0 < 0 ∧
        colNewtonJacobian 3 αx αy Δx Δy Hu 0 0 = 19 / 4) := by
  intro v1 v2 Fval H αx αy Δx Δy T f Tcol Hu FcolRep FcolLit
  have hF : 0 < Fval := by norm_num [Fval]
  have hα : (1 : ℝ) < 2 := by norm_num
  have hres : lfResidual2D H αx αy Δx Δy T f 1 1
      (by omega) (by omega) (by omega) (by omega) = 0 := by
    simp only [lfResidual2D_apply, lfCellStencilResidual_apply, H, generalizedEikonal2D_apply,
      T, f, Δx, Δy, v1, v2, Fval]; norm_num
  have hΔx_ne : Δx ≠ 0 := by norm_num [Δx]
  have hΔy_ne : Δy ≠ 0 := by norm_num [Δy]
  have hRep0 : FcolRep Tcol 0 = 0 :=
    (colResidualVec_apply_eq_lfResidual2D H αx αy hΔx_ne hΔy_ne T f
      (by omega) 1 (by omega) (by omega) 0).trans hres
  have hRepVec : FcolRep Tcol = 0 := by ext r; fin_cases r; exact hRep0
  have hLit0 : FcolLit Tcol 0 = -114 / 5 := by
    have hdiff := colResidualVec_sub_literalColResidualVec_apply (M := 3)
      (fun r ↦ H ⟨r.1 + 1, by omega⟩ 1) αx αy Δx Δy (T 0 1) (T 2 1)
      (fun r ↦ T ⟨r.1 + 1, by omega⟩ 0) (fun r ↦ T ⟨r.1 + 1, by omega⟩ 2)
      (fun r ↦ f ⟨r.1 + 1, by omega⟩ 1) Tcol 0
    change FcolRep Tcol 0 - FcolLit Tcol 0 = 2 * (αx / Δx + αy / Δy) * Tcol 0 at hdiff
    have hTcol0 : Tcol 0 = 12 / 5 := by simp only [Tcol, extractColumn_apply, T]; norm_num
    have hCoeff : 2 * (αx / Δx + αy / Δy) = 19 / 2 := by
      simp only [αx, αy, lfViscosityParam_apply, Δx, Δy]; norm_num
    rw [hRep0, hCoeff, hTcol0] at hdiff; linarith
  have hLitNe : FcolLit Tcol ≠ 0 := fun h0 ↦ by
    have hval : FcolLit Tcol 0 = 0 := congrFun h0 0
    rw [hLit0] at hval; norm_num at hval
  have hFDeriv : HasFDerivAt FcolLit
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (literalColJacobian 3 αx αy Δx Δy Hu)))
      Tcol := by
    refine hasFDerivAt_literalColResidualVec (M := 3) _ αx αy Δx Δy (T 0 1) (T 2 1) _ _ _ Tcol Hu
      fun r ↦ ?_
    fin_cases r
    have hL : colNeighborLeft (T 0 1) Tcol 0 = T 0 1 := colNeighborLeft_zero (T 0 1) Tcol (by omega)
    have hR : colNeighborRight (T 2 1) Tcol 0 = T 2 1 :=
      colNeighborRight_last (T 2 1) Tcol (by omega)
    have hu_eq : (colNeighborRight (T 2 1) Tcol 0 - colNeighborLeft (T 0 1) Tcol 0) /
        (2 * Δx) = 3 / 5 := by rw [hL, hR]; norm_num [T, Δx]
    have hv_eq : (T 1 2 - T 1 0) / (2 * Δy) = 4 / 5 := by norm_num [T, Δy]
    change HasDerivAt (fun u ↦ generalizedEikonal2D v1 v2 Fval u ((T 1 2 - T 1 0) / (2 * Δy)))
      (Hu 0) ((colNeighborRight (T 2 1) Tcol 0 - colNeighborLeft (T 0 1) Tcol 0) / (2 * Δx))
    rw [hu_eq, hv_eq]
    exact hasDerivAt_generalizedEikonal2D_u (by norm_num) (by norm_num [v1, v2]) hF.ne'
  have hDiagLit : literalColJacobian 3 αx αy Δx Δy Hu 0 0 = -19 / 4 := by
    rw [literalColJacobian_apply_self]; simp only [αx, αy, lfViscosityParam_apply, Δx, Δy]; norm_num
  have hDiagRep : colNewtonJacobian 3 αx αy Δx Δy Hu 0 0 = 19 / 4 := by
    rw [colNewtonJacobian_apply_self]; simp only [αx, αy, lfViscosityParam_apply, Δx, Δy]; norm_num
  exact ⟨⟨hF, by norm_num [Δx], by norm_num [Δy],
      one_add_abs_lt_lfViscosityParam hα (by norm_num) (by norm_num [v1, Fval]),
      one_add_abs_lt_lfViscosityParam hα (by norm_num) (by norm_num [v2, Fval])⟩,
    hres, hRepVec, ⟨hLit0, hLitNe⟩, hFDeriv, hDiagLit, by linarith, hDiagRep⟩

end Erratum2ColumnSign

/-! ### 3. Discrepancy 3: Row-Wise Jacobian Off-Diagonal Viscosity (`\label{h15}`, lines 314–315) -/

section Erratum3RowJacobian

@[simp, grind =] lemma literalRowJacobian_apply_self (N : ℕ) (αx αy Δx Δy : ℝ)
    (Hv : Fin (N - 2) → ℝ) (k : Fin (N - 2)) :
    literalRowJacobian N αx αy Δx Δy Hv k k = αx / Δx + αy / Δy := by
  rw [literalRowJacobian_def, Matrix.tridiag_apply_self, colJacobianDiag_apply]
@[simp, grind =] lemma literalRowJacobian_subdiag (N : ℕ) (αx αy Δx Δy : ℝ)
    (Hv : Fin (N - 2) → ℝ) (k : Fin ((N - 2) - 1)) :
    literalRowJacobian N αx αy Δx Δy Hv ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
      -Hv ⟨k.1 + 1, by omega⟩ / (2 * Δy) - αx / (2 * Δy) := by
  rw [literalRowJacobian_def, Matrix.tridiag_subdiag, colJacobianSubdiag_apply]
@[simp, grind =] lemma literalRowJacobian_superdiag (N : ℕ) (αx αy Δx Δy : ℝ)
    (Hv : Fin (N - 2) → ℝ) (k : Fin ((N - 2) - 1)) :
    literalRowJacobian N αx αy Δx Δy Hv ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      Hv ⟨k.1, by omega⟩ / (2 * Δy) - αx / (2 * Δy) := by
  rw [literalRowJacobian_def, Matrix.tridiag_superdiag, colJacobianSuperdiag_apply]

/-- Exact subdiagonal shift between `literalRowJacobian` and `rowNewtonJacobian`. -/
theorem literalRowJacobian_subdiag_sub_rowNewtonJacobian (N : ℕ) (αx αy Δx Δy : ℝ)
    (Hv : Fin (N - 2) → ℝ) (k : Fin ((N - 2) - 1)) :
    literalRowJacobian N αx αy Δx Δy Hv ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ -
      rowNewtonJacobian N αx αy Δx Δy Hv ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
      -(αx - αy) / (2 * Δy) := by
  rw [literalRowJacobian_subdiag, rowNewtonJacobian_subdiag]; ring

/-- Exact superdiagonal shift between `literalRowJacobian` and `rowNewtonJacobian`. -/
theorem literalRowJacobian_superdiag_sub_rowNewtonJacobian (N : ℕ) (αx αy Δx Δy : ℝ)
    (Hv : Fin (N - 2) → ℝ) (k : Fin ((N - 2) - 1)) :
    literalRowJacobian N αx αy Δx Δy Hv ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ -
      rowNewtonJacobian N αx αy Δx Δy Hv ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      -(αx - αy) / (2 * Δy) := by
  rw [literalRowJacobian_superdiag, rowNewtonJacobian_superdiag]; ring

/-- Counterexample for `literalRowJacobian` on `N = 4` (`2 × 2` interior row) for the generalized
Eikonal
Hamiltonian `generalizedEikonal2D (1/2) 0 1` (`F = 1 > 0`, moving fluid `v = (1/2, 0)`), anisotropic
mesh `Δx = 4 > 0`, `Δy = 1 > 0`, strict viscosity parameters `αx = 8 > 3/2 = 1 + |v_1/F|` and
`αy = 2 > 1 = 1 + |v_2/F|`, and smooth-locus gradient `(u, v) = (1, 0)` (`Hv ≡ 0`):
`literalRowJacobian` fails strict row diagonal dominance, has zero determinant (`¬ IsUnit`), and
annihilates the nonzero vector `![1, 1]`, whereas repaired `rowNewtonJacobian` is strictly row
diagonally dominant with positive Thomas pivots and positive determinant. -/
theorem erratum3_h15_singular_jacobian_counterexample :
    let v1 : ℝ := 1 / 2; let v2 : ℝ := 0; let Fval : ℝ := 1
    let Δx : ℝ := 4; let Δy : ℝ := 1; let αx : ℝ := 8; let αy : ℝ := 2
    let Hv : Fin 2 → ℝ := fun _ ↦ generalizedEikonalDerivV v1 v2 Fval 1 0
    let Jlit : Matrix (Fin 2) (Fin 2) ℝ := literalRowJacobian 4 αx αy Δx Δy Hv
    let Jrep : Matrix (Fin 2) (Fin 2) ℝ := rowNewtonJacobian 4 αx αy Δx Δy Hv
    let kerVec : Fin 2 → ℝ := ![1, 1]
    (0 < Fval ∧ 0 < Δx ∧ 0 < Δy ∧ 1 + |v1 / Fval| < αx ∧ 1 + |v2 / Fval| < αy ∧
        (∀ k, |Hv k| < αy) ∧
        HasDerivAt (fun t ↦ generalizedEikonal2D v1 v2 Fval 1 t) (Hv 0) 0) ∧
      (¬ Jlit.IsStrictlyRowDiagDominant ∧ Jlit.det = 0 ∧ ¬ IsUnit Jlit ∧
        kerVec ≠ 0 ∧ Jlit *ᵥ kerVec = 0) ∧
      (Jrep.IsStrictlyRowDiagDominant ∧
        (∀ k, 0 < Matrix.thomasPivots (colJacobianDiag 4 αy αx Δy Δx)
          (colJacobianSubdiag 4 Δy αy Hv) (colJacobianSuperdiag 4 Δy αy Hv) k) ∧
        0 < Jrep.det ∧ IsUnit Jrep) := by
  intro v1 v2 Fval Δx Δy αx αy Hv Jlit Jrep kerVec
  have hHv0 : ∀ k : Fin 2, Hv k = 0 := fun _ ↦ by
    simp only [Hv, generalizedEikonalDerivV_apply, v2, Fval]; norm_num
  have hHv_lt : ∀ k : Fin 2, |Hv k| < αy := fun k ↦ by rw [hHv0 k]; norm_num [αy]
  have hHv_le : ∀ k : Fin 2, |Hv k| ≤ αy := fun k ↦ (hHv_lt k).le
  have hNotDom : ¬ Jlit.IsStrictlyRowDiagDominant := fun hdom ↦ by
    have h0 := (Matrix.isStrictlyRowDiagDominant_tridiag_iff _ _ _).mp hdom 0
    simp only [colJacobianDiag_apply, colJacobianSuperdiag_apply, hHv0, αx, αy, Δx, Δy,
      Real.norm_eq_abs] at h0
    norm_num at h0
  have hDetZero : Jlit.det = 0 := by
    rw [Matrix.det_fin_two,
      show Jlit 0 0 = αx / Δx + αy / Δy from literalRowJacobian_apply_self 4 αx αy Δx Δy Hv 0,
      show Jlit 1 1 = αx / Δx + αy / Δy from literalRowJacobian_apply_self 4 αx αy Δx Δy Hv 1,
      show Jlit 0 1 = Hv 0 / (2 * Δy) - αx / (2 * Δy) from
        literalRowJacobian_superdiag 4 αx αy Δx Δy Hv 0,
      show Jlit 1 0 = -Hv 1 / (2 * Δy) - αx / (2 * Δy) from
        literalRowJacobian_subdiag 4 αx αy Δx Δy Hv 0]
    simp only [hHv0]; norm_num [αx, αy, Δx, Δy]
  have hNotUnit : ¬ IsUnit Jlit := by
    rw [Matrix.isUnit_iff_isUnit_det, hDetZero]; exact not_isUnit_zero
  have hKerNe : kerVec ≠ 0 := fun h0 ↦ by
    have hval : kerVec 0 = 0 := congrFun h0 0
    norm_num [kerVec] at hval
  have hKerMul : Jlit *ᵥ kerVec = 0 := by
    ext i
    rw [show Jlit = Matrix.tridiag 2 (colJacobianDiag 4 αx αy Δx Δy)
        (colJacobianSubdiag 4 Δy αx Hv) (colJacobianSuperdiag 4 Δy αx Hv) from rfl,
      Matrix.mulVec_tridiag_apply]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
        Nat.one_lt_ofNat, colJacobianDiag_apply, colJacobianSuperdiag_apply, hHv0, kerVec,
        Matrix.cons_val_zero]
      norm_num [αx, αy, Δx, Δy]
    · simp only [Fin.mk_one, zero_lt_one, ↓reduceDIte, Nat.sub_self,
        lt_self_iff_false, add_zero, colJacobianSubdiag_apply, colJacobianDiag_apply, hHv0, kerVec,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num [αx, αy, Δx, Δy]
  refine ⟨⟨by norm_num [Fval], by norm_num [Δx], by norm_num [Δy],
      by norm_num [v1, Fval, αx], by norm_num [v2, Fval, αy], hHv_lt,
      hasDerivAt_generalizedEikonal2D_v (by norm_num) (by norm_num [v1, v2])
        (by norm_num [Fval])⟩,
    ⟨hNotDom, hDetZero, hNotUnit, hKerNe, hKerMul⟩,
    isStrictlyRowDiagDominant_rowNewtonJacobian (by omega) (by norm_num [Δx]) (by norm_num [Δy])
      (by norm_num [αx]) hHv_le,
    thomasPivots_pos_rowNewtonJacobian (by omega) (by norm_num [Δx]) (by norm_num [Δy])
      (by norm_num [αx]) hHv_le,
    det_pos_rowNewtonJacobian (by omega) (by norm_num [Δx]) (by norm_num [Δy])
      (by norm_num [αx]) hHv_le,
    isUnit_rowNewtonJacobian (by omega) (by norm_num [Δx]) (by norm_num [Δy])
      (by norm_num [αx]) hHv_le⟩

end Erratum3RowJacobian

/-! ### 4. Discrepancy 4: WENO7 Smoothness Indicator $\beta_2$ (`\label{w6}`, line 481) -/

section Erratum4Weno7Beta2

/-- Uncorrected WENO7 smoothness indicator $\beta_2$ carrying coefficient `3433` in place of the
Balsara–Shu coefficient `3443` on `D 3 ^ 2`. -/
def literalWeno7Beta2 (D : Fin 7 → ℝ) : ℝ :=
  D 2 * (547 * D 2 - 2522 * D 3 + 1922 * D 4 - 494 * D 5) +
    D 3 * (3433 * D 3 - 5966 * D 4 + 1602 * D 5) + D 4 * (2843 * D 4 - 1642 * D 5) +
    267 * D 5 ^ 2
lemma literalWeno7Beta2_def (D : Fin 7 → ℝ) :
    literalWeno7Beta2 D =
      D 2 * (547 * D 2 - 2522 * D 3 + 1922 * D 4 - 494 * D 5) +
        D 3 * (3433 * D 3 - 5966 * D 4 + 1602 * D 5) + D 4 * (2843 * D 4 - 1642 * D 5) +
        267 * D 5 ^ 2 := rfl
@[simp, grind =] lemma literalWeno7Beta2_apply (D : Fin 7 → ℝ) :
    literalWeno7Beta2 D =
      D 2 * (547 * D 2 - 2522 * D 3 + 1922 * D 4 - 494 * D 5) +
        D 3 * (3433 * D 3 - 5966 * D 4 + 1602 * D 5) + D 4 * (2843 * D 4 - 1642 * D 5) +
        267 * D 5 ^ 2 := rfl

/-- Four-stencil WENO7 smoothness indicator vector agreeing with `NumericalAnalysis.hjWeno7Beta`
on substencils `0, 1, 3` and using `literalWeno7Beta2` on `2`. -/
def literalWeno7Beta (D : Fin 7 → ℝ) : Fin 4 → ℝ := fun k ↦ match k with
  | 0 => NumericalAnalysis.hjWeno7Beta D 0 | 1 => NumericalAnalysis.hjWeno7Beta D 1
  | 2 => literalWeno7Beta2 D | 3 => NumericalAnalysis.hjWeno7Beta D 3
lemma literalWeno7Beta_def (D : Fin 7 → ℝ) (k : Fin 4) :
    literalWeno7Beta D k = match k with
      | 0 => NumericalAnalysis.hjWeno7Beta D 0 | 1 => NumericalAnalysis.hjWeno7Beta D 1
      | 2 => literalWeno7Beta2 D | 3 => NumericalAnalysis.hjWeno7Beta D 3 := rfl
@[simp, grind =] lemma literalWeno7Beta_zero (D : Fin 7 → ℝ) :
    literalWeno7Beta D 0 = NumericalAnalysis.hjWeno7Beta D 0 := rfl
@[simp, grind =] lemma literalWeno7Beta_one (D : Fin 7 → ℝ) :
    literalWeno7Beta D 1 = NumericalAnalysis.hjWeno7Beta D 1 := rfl
@[simp, grind =] lemma literalWeno7Beta_two (D : Fin 7 → ℝ) :
    literalWeno7Beta D 2 = literalWeno7Beta2 D := rfl
@[simp, grind =] lemma literalWeno7Beta_three (D : Fin 7 → ℝ) :
    literalWeno7Beta D 3 = NumericalAnalysis.hjWeno7Beta D 3 := rfl

/-- Normalized WENO7 nonlinear weights evaluated with `literalWeno7Beta`. -/
noncomputable def literalWeno7Weights (ε : ℝ) (D : Fin 7 → ℝ) : Fin 4 → ℝ :=
  NumericalAnalysis.wenoWeights ε NumericalAnalysis.hjWeno7LinearWeights (literalWeno7Beta D)
lemma literalWeno7Weights_def (ε : ℝ) (D : Fin 7 → ℝ) :
    literalWeno7Weights ε D =
      NumericalAnalysis.wenoWeights ε NumericalAnalysis.hjWeno7LinearWeights
        (literalWeno7Beta D) := rfl
@[simp, grind =] lemma literalWeno7Weights_apply (ε : ℝ) (D : Fin 7 → ℝ) (k : Fin 4) :
    literalWeno7Weights ε D k =
      NumericalAnalysis.wenoWeights ε NumericalAnalysis.hjWeno7LinearWeights
        (literalWeno7Beta D) k := rfl

/-- Exact algebraic relation between printed `literalWeno7Beta2` (`3433`) and Balsara–Shu
`NumericalAnalysis.hjWeno7Beta D 2` (`3443`). -/
theorem literalWeno7Beta2_eq_sub_ten_sq (D : Fin 7 → ℝ) :
    literalWeno7Beta2 D = NumericalAnalysis.hjWeno7Beta D 2 - 10 * (D 3) ^ 2 := by
  rw [literalWeno7Beta2_apply, NumericalAnalysis.hjWeno7Beta_two]; ring

/-- On any constant divided-difference vector `fun _ ↦ c`, `literalWeno7Beta2` evaluates to
`-10 * c ^ 2`. -/
theorem literalWeno7Beta2_const (c : ℝ) : literalWeno7Beta2 (fun _ ↦ c) = -10 * c ^ 2 := by
  rw [literalWeno7Beta2_eq_sub_ten_sq, NumericalAnalysis.hjWeno7Beta_const]; ring

/-- Every smooth 1D affine function `t ↦ a * t + b` has constant WENO7 divided-difference vector
`fun _ ↦ a` for any nonzero mesh spacing `Δx ≠ 0`. -/
theorem hjWeno7DiffLeft_affine {Δx : ℝ} (hΔx : Δx ≠ 0) (a b x₀ : ℝ) :
    NumericalAnalysis.hjWeno7DiffLeft Δx (fun t ↦ a * t + b) x₀ = fun _ ↦ a := by
  ext j; rw [NumericalAnalysis.hjWeno7DiffLeft_def]; dsimp only; field_simp [hΔx]; ring

/-- Counterexample for `literalWeno7Beta2` and `literalWeno7Weights`:
1. **Negativity on smooth linear functions**: for $T(x) = x$ (`D = fun _ ↦ 1` for every
   $\Delta x > 0$), `literalWeno7Beta2 D = -10 < 0`, whereas the Balsara–Shu $L^2$ indicator
   satisfies `240 * balsaraShuBeta (hjWeno7BasisPoly 2) (fun _ ↦ 1) = hjWeno7Beta D 2 = 0`;
2. **Denominator pole in WENO7 weights for every $\varepsilon_{\mathrm{weno}} > 0$**: on smooth
   linear $T(x) = \sqrt{\varepsilon_{\mathrm{weno}} / 10} \, x$ (`D = fun _ ↦ √(ε / 10)`),
   `ε + literalWeno7Beta2 D = 0` so the denominator $(\varepsilon_{\mathrm{weno}} + \beta_2)^2 = 0$
   in the normalized weight denominator vanishes (and under totalized division
`literalWeno7Weights ε D 2 = 0 ≠ 18/35`),
   whereas repaired `hjWeno7Weights ε D` recovers all optimal linear weights `hjWeno7LinearWeights`;
3. **Failure of optimal linear weight recovery at $\varepsilon_{\mathrm{weno}} = 10^{-9}$ with
   nonzero denominators**: on $T(x) = x$, all four denominators $(\varepsilon_0 + \beta_k)^2$ are
   nonzero, yet `literalWeno7Weights (10 ^ (-9 : ℤ)) (fun _ ↦ 1) 2 ≠ 18 / 35`, whereas repaired
   `hjWeno7Weights (10 ^ (-9 : ℤ)) (fun _ ↦ 1) 2 = 18 / 35`. -/
theorem erratum4_w6_weno7_beta2_counterexample :
    ((∀ {Δx : ℝ} (x₀ : ℝ), 0 < Δx →
        NumericalAnalysis.hjWeno7DiffLeft Δx (fun x ↦ x) x₀ = fun _ ↦ 1) ∧
      literalWeno7Beta2 (fun _ ↦ 1) = -10 ∧ literalWeno7Beta2 (fun _ ↦ 1) < 0 ∧
      240 * NumericalAnalysis.balsaraShuBeta (NumericalAnalysis.hjWeno7BasisPoly 2) (fun _ ↦ 1) =
        NumericalAnalysis.hjWeno7Beta (fun _ ↦ 1) 2 ∧
      NumericalAnalysis.hjWeno7Beta (fun _ ↦ 1) 2 = 0) ∧
    (∀ {ε : ℝ}, 0 < ε →
      let D : Fin 7 → ℝ := fun _ ↦ √(ε / 10)
      (∀ {Δx : ℝ} (x₀ : ℝ), 0 < Δx →
          NumericalAnalysis.hjWeno7DiffLeft Δx (fun x ↦ √(ε / 10) * x) x₀ = D) ∧
        ε + literalWeno7Beta2 D = 0 ∧ (ε + literalWeno7Beta2 D) ^ 2 = 0 ∧
        literalWeno7Weights ε D 2 = 0 ∧
        literalWeno7Weights ε D 2 ≠ NumericalAnalysis.hjWeno7LinearWeights 2 ∧
        (∀ k : Fin 4,
          NumericalAnalysis.hjWeno7Weights ε D k = NumericalAnalysis.hjWeno7LinearWeights k)) ∧
    (let ε₀ : ℝ := (10 : ℝ) ^ (-9 : ℤ)
     0 < ε₀ ∧ (∀ k : Fin 4, (ε₀ + literalWeno7Beta (fun _ ↦ 1) k) ^ 2 ≠ 0) ∧
       literalWeno7Weights ε₀ (fun _ ↦ 1) 2 ≠ 18 / 35 ∧
       NumericalAnalysis.hjWeno7Weights ε₀ (fun _ ↦ 1) 2 = 18 / 35 ∧
       (∀ k : Fin 4, NumericalAnalysis.hjWeno7Weights ε₀ (fun _ ↦ 1) k =
         NumericalAnalysis.hjWeno7LinearWeights k)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hdiff : ∀ {Δx : ℝ} (x₀ : ℝ), 0 < Δx →
        NumericalAnalysis.hjWeno7DiffLeft Δx (fun x ↦ x) x₀ = fun _ ↦ 1 :=
      fun x₀ hΔx ↦ by simpa using hjWeno7DiffLeft_affine hΔx.ne' 1 0 x₀
    have hlit1 : literalWeno7Beta2 (fun _ ↦ 1) = -10 := by rw [literalWeno7Beta2_const]; norm_num
    exact ⟨hdiff, hlit1, by linarith,
      (NumericalAnalysis.hjWeno7Beta_eq_240_mul_balsaraShuBeta (fun _ ↦ 1) 2).symm,
      NumericalAnalysis.hjWeno7Beta_const 1 2⟩
  · intro ε hε D
    have hdiff : ∀ {Δx : ℝ} (x₀ : ℝ), 0 < Δx →
        NumericalAnalysis.hjWeno7DiffLeft Δx (fun x ↦ √(ε / 10) * x) x₀ = D :=
      fun x₀ hΔx ↦ by simpa [D] using hjWeno7DiffLeft_affine hΔx.ne' √(ε / 10) 0 x₀
    have hpole : ε + literalWeno7Beta2 D = 0 := by
      rw [show D = fun _ ↦ √(ε / 10) from rfl, literalWeno7Beta2_const,
        Real.sq_sqrt (div_nonneg hε.le (by norm_num))]; ring
    have hsq : (ε + literalWeno7Beta2 D) ^ 2 = 0 := by rw [hpole]; ring
    have hw0 : literalWeno7Weights ε D 2 = 0 := by
      rw [literalWeno7Weights_apply, NumericalAnalysis.wenoWeights_apply,
        NumericalAnalysis.wenoRawWeight_def, literalWeno7Beta_two, hsq, div_zero, zero_div]
    refine ⟨hdiff, hpole, hsq, hw0, ?_, NumericalAnalysis.hjWeno7Weights_eq_linear_of_const hε _⟩
    rw [hw0, NumericalAnalysis.hjWeno7LinearWeights_two]; norm_num
  · dsimp only
    set ε₀ : ℝ := (10 : ℝ) ^ (-9 : ℤ)
    have hε₀ : 0 < ε₀ := by positivity
    have hlit1 : literalWeno7Beta2 (fun _ ↦ 1) = -10 := by rw [literalWeno7Beta2_const]; norm_num
    have hden : ∀ k : Fin 4, (ε₀ + literalWeno7Beta (fun _ ↦ 1) k) ^ 2 ≠ 0 := fun k ↦ by
      rw [literalWeno7Beta_def]; fin_cases k
      · dsimp only; rw [NumericalAnalysis.hjWeno7Beta_const]; norm_num [ε₀]
      · dsimp only; rw [NumericalAnalysis.hjWeno7Beta_const]; norm_num [ε₀]
      · dsimp only; rw [hlit1]; norm_num [ε₀]
      · dsimp only; rw [NumericalAnalysis.hjWeno7Beta_const]; norm_num [ε₀]
    have hne : literalWeno7Weights ε₀ (fun _ ↦ 1) 2 ≠ 18 / 35 := by
      rw [literalWeno7Weights_apply, NumericalAnalysis.wenoWeights_apply, Fin.sum_univ_four]
      simp only [Fin.isValue, NumericalAnalysis.wenoRawWeight_def,
        NumericalAnalysis.hjWeno7LinearWeights_zero, NumericalAnalysis.hjWeno7LinearWeights_one,
        NumericalAnalysis.hjWeno7LinearWeights_two, NumericalAnalysis.hjWeno7LinearWeights_three,
        literalWeno7Beta_zero, literalWeno7Beta_one, literalWeno7Beta_two, literalWeno7Beta_three,
        NumericalAnalysis.hjWeno7Beta_const, hlit1]
      norm_num [ε₀]
    have hrep_all : ∀ k : Fin 4,
        NumericalAnalysis.hjWeno7Weights ε₀ (fun _ ↦ 1) k =
          NumericalAnalysis.hjWeno7LinearWeights k :=
      NumericalAnalysis.hjWeno7Weights_eq_linear_of_const hε₀ 1
    exact ⟨hε₀, hden, hne,
      (hrep_all 2).trans NumericalAnalysis.hjWeno7LinearWeights_two, hrep_all⟩

end Erratum4Weno7Beta2

end Papers.arxiv_2608_01304
