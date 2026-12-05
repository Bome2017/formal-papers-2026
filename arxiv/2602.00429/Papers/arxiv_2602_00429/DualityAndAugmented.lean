module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zayn Wang, "A Hybrid Relaxation-Heuristic
   Framework for Solving MIP with Binary Variables", arXiv:2602.00429,
   https://arxiv.org/abs/2602.00429. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00429.PrimalAndMV
public import Papers.arxiv_2602_00429.DiagonalBound

/-!
# Lagrangian Duality, Diagonal Dual Lower Bound, and Augmented Model (`arXiv:2602.00429`)

Formalization of the Lagrangian dual model `(Dual)`, its diagonalized relaxation using the
positive-definite Loewner lower-bound matrix $\Phi = \mathrm{diagInvL1Matrix}(Q)$, and the
quadratic-penalty augmented Lagrangian model `(Augm)` for mixed-integer quadratic programs with
binary variables.

## Main declarations

- **Initial Lagrangian and grouping identity**:
  `Papers.arxiv_2602_00429.dualGradX`, `Papers.arxiv_2602_00429.dualGradX_def`,
  `Papers.arxiv_2602_00429.dualGradX_apply`, `Papers.arxiv_2602_00429.dualGradB`,
  `Papers.arxiv_2602_00429.dualGradB_def`, `Papers.arxiv_2602_00429.dualGradB_apply`,
  `Papers.arxiv_2602_00429.primLagrangian`, `Papers.arxiv_2602_00429.primLagrangian_def`,
  `Papers.arxiv_2602_00429.primLagrangian_apply`,
  `Papers.arxiv_2602_00429.primLagrangian_eq_grouped`,
  `Papers.arxiv_2602_00429.primLagrangian_le_primObj`.
- **Closed-form Dual Model `(Dual)` under positive definiteness and weak duality**:
  `Papers.arxiv_2602_00429.dualXHat`, `Papers.arxiv_2602_00429.dualXHat_def`,
  `Papers.arxiv_2602_00429.dualXHat_apply`,
  `Papers.arxiv_2602_00429.quad_linear_dualXHat_eq`,
  `Papers.arxiv_2602_00429.quad_linear_dualXHat_eq_neg_inv`,
  `Papers.arxiv_2602_00429.isMinOn_quad_linear_dualXHat`,
  `Papers.arxiv_2602_00429.dualBinaryOpt`, `Papers.arxiv_2602_00429.dualBinaryOpt_def`,
  `Papers.arxiv_2602_00429.dualBinaryOpt_apply`,
  `Papers.arxiv_2602_00429.isBinaryVec_dualBinaryOpt`,
  `Papers.arxiv_2602_00429.dotProduct_dualBinaryOpt_le`,
  `Papers.arxiv_2602_00429.dotProduct_dualBinaryOpt_eq_dotProduct_one_of_nonpos`,
  `Papers.arxiv_2602_00429.IsDualFeasible`, `Papers.arxiv_2602_00429.isDualFeasible_def`,
  `Papers.arxiv_2602_00429.isDualFeasible_iff`,
  `Papers.arxiv_2602_00429.IsDualFeasible.lamL_nonneg`,
  `Papers.arxiv_2602_00429.IsDualFeasible.lamU_nonneg`,
  `Papers.arxiv_2602_00429.IsDualFeasible.dualGradB_nonpos`,
  `Papers.arxiv_2602_00429.dualObj`, `Papers.arxiv_2602_00429.dualObj_def`,
  `Papers.arxiv_2602_00429.dualObj_apply`, `Papers.arxiv_2602_00429.dualOptimalVal`,
  `Papers.arxiv_2602_00429.dualOptimalVal_def`, `Papers.arxiv_2602_00429.dualOptimalVal_apply`,
  `Papers.arxiv_2602_00429.dualObj_le_primLagrangian`,
  `Papers.arxiv_2602_00429.dualObj_le_primObj`,
  `Papers.arxiv_2602_00429.bddAbove_dualObj_of_feasible`,
  `Papers.arxiv_2602_00429.dualObj_le_dualOptimalVal`,
  `Papers.arxiv_2602_00429.dualOptimalVal_le_primObj`,
  `Papers.arxiv_2602_00429.dualOptimalVal_le_primOptimalVal`.
- **Diagonalized Dual Model lower bound (`Φ` relaxation)**:
  `Papers.arxiv_2602_00429.diagDualObj`, `Papers.arxiv_2602_00429.diagDualObj_def`,
  `Papers.arxiv_2602_00429.diagDualObj_apply`,
  `Papers.arxiv_2602_00429.diagDualOptimalVal`,
  `Papers.arxiv_2602_00429.diagDualOptimalVal_def`,
  `Papers.arxiv_2602_00429.diagDualOptimalVal_apply`,
  `Papers.arxiv_2602_00429.diagDualObj_le_dualObj`,
  `Papers.arxiv_2602_00429.diagDualObj_le_primObj`,
  `Papers.arxiv_2602_00429.diagDualOptimalVal_le_dualOptimalVal`,
  `Papers.arxiv_2602_00429.diagDualOptimalVal_le_primOptimalVal`.
- **Augmented Model `(Augm)`, exact shifted-Hessian dual bound, and closed-form surrogate**:
  `Papers.arxiv_2602_00429.augmLagrangian`, `Papers.arxiv_2602_00429.augmLagrangian_def`,
  `Papers.arxiv_2602_00429.augmLagrangian_apply`,
  `Papers.arxiv_2602_00429.augmLagrangian_zero_lamG`,
  `Papers.arxiv_2602_00429.augmLagrangian_eq_primLagrangian_of_feasible`,
  `Papers.arxiv_2602_00429.augmLagrangian_le_primObj`,
  `Papers.arxiv_2602_00429.diagAugmLagrangian`,
  `Papers.arxiv_2602_00429.diagAugmLagrangian_def`,
  `Papers.arxiv_2602_00429.diagAugmLagrangian_apply`,
  `Papers.arxiv_2602_00429.diagAugmLagrangian_le_augmLagrangian`,
  `Papers.arxiv_2602_00429.augmHessian`, `Papers.arxiv_2602_00429.augmHessian_def`,
  `Papers.arxiv_2602_00429.augmHessian_apply`, `Papers.arxiv_2602_00429.augmLinGrad`,
  `Papers.arxiv_2602_00429.augmLinGrad_def`, `Papers.arxiv_2602_00429.augmLinGrad_apply`,
  `Papers.arxiv_2602_00429.diagAugmLagrangian_eq_grouped`,
  `Papers.arxiv_2602_00429.augmHessian_posDef`,
  `Papers.arxiv_2602_00429.diagAugmXHat`, `Papers.arxiv_2602_00429.diagAugmXHat_def`,
  `Papers.arxiv_2602_00429.diagAugmXHat_apply`,
  `Papers.arxiv_2602_00429.diagAugmDualObj`, `Papers.arxiv_2602_00429.diagAugmDualObj_def`,
  `Papers.arxiv_2602_00429.diagAugmDualObj_apply`,
  `Papers.arxiv_2602_00429.diagAugmDualObj_le_diagAugmLagrangian`,
  `Papers.arxiv_2602_00429.diagAugmDualObj_le_primObj`,
  `Papers.arxiv_2602_00429.augmHeuristicObj`,
  `Papers.arxiv_2602_00429.augmHeuristicObj_def`,
  `Papers.arxiv_2602_00429.augmHeuristicObj_apply`,
  `Papers.arxiv_2602_00429.augmHeuristicObj_zero_lamG`,
  `Papers.arxiv_2602_00429.augmHeuristicObj_zero_lamG_eq_diagDualObj`,
  `Papers.arxiv_2602_00429.exists_augmHeuristicObj_gt_primOptimalVal`.

## Source correspondence

Formalizes compiled LaTeX from `paper.tex` (`arXiv:2602.00429v1`):
- Section 2.3 ("Duality Model (Dual Model)"), Definition 2.4: `dualGradX`,
  `dualGradB`, `primLagrangian`, `primLagrangian_eq_grouped`, `primLagrangian_le_primObj`.
- Section 2.3, Theorem 2.5 and Eqs. (18)–(23): `dualXHat`,
  `isMinOn_quad_linear_dualXHat`, `dualBinaryOpt`, `IsDualFeasible`, `dualObj`, `dualOptimalVal`,
  `dualObj_le_primObj`, `dualOptimalVal_le_primOptimalVal`.
- Section 2.3, Theorem 2.6: `diagDualObj`, `diagDualOptimalVal`,
  `diagDualObj_le_dualObj`, `diagDualObj_le_primObj`, `diagDualOptimalVal_le_dualOptimalVal`,
  `diagDualOptimalVal_le_primOptimalVal`.
- Section 2.4 ("Augmented Model (Augm Model)"), Definition 2.7 and Theorem 2.8 (Eqs. (24)–(29)):
  `augmLagrangian`, `diagAugmLagrangian`, `augmHessian`, `augmLinGrad`, `diagAugmXHat`,
  `diagAugmDualObj`, `diagAugmDualObj_le_primObj`, `augmHeuristicObj`, and the `Fin 1`
  counterexample `exists_augmHeuristicObj_gt_primOptimalVal`.

## Formalization notes

- In Theorem 2.8, Eqs. (24)–(27), the paper writes the closed-form augmented dual
  objective with $+\lambda_g |A \hat{\mathbf{x}} - \mathbf{c}_a|^2$ evaluated at the
  unaugmented optimizer $\hat{\mathbf{x}} = -\frac{1}{2} Q^{-1}(q + \lambda_a^T A - \lambda_l^T +
  \lambda_u^T)$ rather than minimizing over $\mathbf{x}$ with the shifted Hessian
  $\Phi + \lambda_g A^T A$. For $\lambda_g > 0$ and $A \hat{\mathbf{x}} \neq \mathbf{c}_a$, the
  positive penalty term can push Eq. (24) strictly above the primal optimal value; we formalize
  both the exact shifted-Hessian lower bound (`diagAugmDualObj_le_primObj`) and a `Fin 1`
  witness (`exists_augmHeuristicObj_gt_primOptimalVal`) exhibiting the violation for Eq. (24).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2602_00429

section Helpers

private lemma transpose_mulVec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (u : κ → ℝ) (v : ι → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma inv_two_smul_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    (2 • Q)⁻¹ = (1 / 2 : ℝ) • Q⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have hmul : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit)
  ext i j
  have hij := congr_fun (congr_fun hmul i) j
  simp only [two_smul, add_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  linarith

private lemma two_smul_posDef {ι : Type*} {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    (2 • Q).PosDef := by
  rw [two_smul]
  exact hQ.add hQ

private lemma quad_linear_minVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ) :
    let xHat : ι → ℝ := -((1 / 2 : ℝ) • (H⁻¹ *ᵥ g));
    xHat ⬝ᵥ (H *ᵥ xHat) + g ⬝ᵥ xHat = -(xHat ⬝ᵥ (H *ᵥ xHat)) := by
  intro xHat
  have h2H : (2 • H).PosDef := two_smul_posDef hH
  have hxEq : Optimization.qpUnconstrainedMin (2 • H) g = xHat := by
    rw [Optimization.qpUnconstrainedMin_def, inv_two_smul_of_posDef hH, Matrix.smul_mulVec]
  have hmul : (2 • H) *ᵥ xHat = -g := by
    rw [← hxEq]
    exact Optimization.mulVec_qpUnconstrainedMin h2H g
  have hneg : -g = 2 • (H *ᵥ xHat) := by
    rw [Matrix.smul_mulVec] at hmul
    exact hmul.symm
  have hgdot : g ⬝ᵥ xHat = -2 * (xHat ⬝ᵥ (H *ᵥ xHat)) := by
    have h1 : (-g) ⬝ᵥ xHat = (2 • (H *ᵥ xHat)) ⬝ᵥ xHat := congrArg (· ⬝ᵥ xHat) hneg
    rw [neg_dotProduct, smul_dotProduct, nsmul_eq_mul, Nat.cast_ofNat,
      dotProduct_comm (H *ᵥ xHat) xHat] at h1
    linarith
  linarith

private lemma quad_linear_minVec_eq_neg_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ) :
    let xHat : ι → ℝ := -((1 / 2 : ℝ) • (H⁻¹ *ᵥ g));
    -(xHat ⬝ᵥ (H *ᵥ xHat)) = -(1 / 4 : ℝ) * (g ⬝ᵥ (H⁻¹ *ᵥ g)) := by
  intro xHat
  have h2H : (2 • H).PosDef := two_smul_posDef hH
  have hxEq : Optimization.qpUnconstrainedMin (2 • H) g = xHat := by
    rw [Optimization.qpUnconstrainedMin_def, inv_two_smul_of_posDef hH, Matrix.smul_mulVec]
  have hqp : Optimization.qpObj (2 • H) g xHat = -(xHat ⬝ᵥ (H *ᵥ xHat)) := by
    rw [← primObj_eq_qpObj, primObj_apply]
    exact quad_linear_minVec_eq hH g
  rw [← hqp, ← hxEq, Optimization.qpObj_qpUnconstrainedMin h2H g, inv_two_smul_of_posDef hH,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma isMinOn_quad_linear_minVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (g x : ι → ℝ) :
    let xHat : ι → ℝ := -((1 / 2 : ℝ) • (H⁻¹ *ᵥ g));
    -(xHat ⬝ᵥ (H *ᵥ xHat)) ≤ x ⬝ᵥ (H *ᵥ x) + g ⬝ᵥ x := by
  intro xHat
  have h2H : (2 • H).PosDef := two_smul_posDef hH
  have hxEq : Optimization.qpUnconstrainedMin (2 • H) g = xHat := by
    rw [Optimization.qpUnconstrainedMin_def, inv_two_smul_of_posDef hH, Matrix.smul_mulVec]
  have hle := Optimization.qpObj_qpUnconstrainedMin_le h2H g x
  rw [hxEq, ← primObj_eq_qpObj, ← primObj_eq_qpObj, primObj_apply, primObj_apply,
    quad_linear_minVec_eq hH g] at hle
  exact hle

end Helpers

/-! ### Initial Lagrangian and Grouping Identity -/

section InitialLagrangian

/-- Linear gradient coefficient $q + A^\top \lambda_a - \lambda_l + \lambda_u$ multiplying
$\mathbf{x}$ in the grouped Lagrangian. -/
def dualGradX {ι κa : Type*} [Fintype κa] (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) : ι → ℝ :=
  q + Aᵀ *ᵥ lamA - lamL + lamU

/-- Definitional expansion of `dualGradX`. -/
lemma dualGradX_def {ι κa : Type*} [Fintype κa] (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) :
    dualGradX q A lamA lamL lamU = q + Aᵀ *ᵥ lamA - lamL + lamU := rfl

/-- Coordinate evaluation of `dualGradX`. -/
@[simp, grind =]
lemma dualGradX_apply {ι κa : Type*} [Fintype κa] (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) (i : ι) :
    dualGradX q A lamA lamL lamU i = q i + (Aᵀ *ᵥ lamA) i - lamL i + lamU i := rfl

/-- Linear gradient coefficient $B^\top \lambda_b + L^\top \lambda_l - U^\top \lambda_u$
multiplying $\mathbf{b}$ in the grouped Lagrangian. -/
def dualGradB {ι κb : Type*} [Fintype ι] [Fintype κb] (B : Matrix κb ι ℝ)
    (L U : Matrix ι ι ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) : ι → ℝ :=
  Bᵀ *ᵥ lamB + Lᵀ *ᵥ lamL - Uᵀ *ᵥ lamU

/-- Definitional expansion of `dualGradB`. -/
lemma dualGradB_def {ι κb : Type*} [Fintype ι] [Fintype κb] (B : Matrix κb ι ℝ)
    (L U : Matrix ι ι ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    dualGradB B L U lamB lamL lamU = Bᵀ *ᵥ lamB + Lᵀ *ᵥ lamL - Uᵀ *ᵥ lamU := rfl

/-- Coordinate evaluation of `dualGradB`. -/
@[simp, grind =]
lemma dualGradB_apply {ι κb : Type*} [Fintype ι] [Fintype κb] (B : Matrix κb ι ℝ)
    (L U : Matrix ι ι ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (i : ι) :
    dualGradB B L U lamB lamL lamU i =
      (Bᵀ *ᵥ lamB) i + (Lᵀ *ᵥ lamL) i - (Uᵀ *ᵥ lamU) i := rfl

variable {ι κa κb : Type*} [Fintype ι] [Fintype κa] [Fintype κb]

/-- Lagrangian function of the primal MIQP model `(Prim)` with multipliers
`lamA`, `lamB`, `lamL`, and `lamU`. -/
def primLagrangian (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU x b : ι → ℝ) : ℝ :=
  primObj Q q x + lamA ⬝ᵥ (A *ᵥ x - ca) + lamB ⬝ᵥ (B *ᵥ b - cb) +
    lamL ⬝ᵥ (L *ᵥ b - x) + lamU ⬝ᵥ (x - U *ᵥ b)

/-- Definitional expansion of `primLagrangian`. -/
lemma primLagrangian_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU x b : ι → ℝ) :
    primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b =
      primObj Q q x + lamA ⬝ᵥ (A *ᵥ x - ca) + lamB ⬝ᵥ (B *ᵥ b - cb) +
        lamL ⬝ᵥ (L *ᵥ b - x) + lamU ⬝ᵥ (x - U *ᵥ b) := rfl

/-- Evaluation lemma for `primLagrangian`. -/
@[simp, grind =]
lemma primLagrangian_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU x b : ι → ℝ) :
    primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b =
      primObj Q q x + lamA ⬝ᵥ (A *ᵥ x - ca) + lamB ⬝ᵥ (B *ᵥ b - cb) +
        lamL ⬝ᵥ (L *ᵥ b - x) + lamU ⬝ᵥ (x - U *ᵥ b) := rfl

/-- Exact algebraic grouping of `primLagrangian` into separate $\mathbf{x}$-quadratic/linear,
$\mathbf{b}$-linear, and constant multiplier terms. -/
theorem primLagrangian_eq_grouped (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU x b : ι → ℝ) :
    primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b =
      x ⬝ᵥ (Q *ᵥ x) + dualGradX q A lamA lamL lamU ⬝ᵥ x +
        dualGradB B L U lamB lamL lamU ⬝ᵥ b - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb := by
  rw [primLagrangian_def, primObj_apply, dualGradX_def, dualGradB_def]
  simp only [add_dotProduct, sub_dotProduct, dotProduct_sub, transpose_mulVec_dotProduct]
  ring

/-- Lagrangian lower bound on `primObj`: for any primal feasible `(x, b)` and nonnegative box
multipliers `lamL ≥ 0`, `lamU ≥ 0`, `primLagrangian ≤ primObj`. -/
theorem primLagrangian_le_primObj {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {lamA : κa → ℝ} {lamB : κb → ℝ} {lamL lamU x b : ι → ℝ}
    (hfeas : IsPrimFeasible A ca L U B cb x b)
    (hL : ∀ i, 0 ≤ lamL i) (hU : ∀ i, 0 ≤ lamU i) :
    primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b ≤ primObj Q q x := by
  rw [primLagrangian_def, hfeas.mulVec_x_eq, hfeas.mulVec_b_eq, sub_self, sub_self,
    dotProduct_zero, dotProduct_zero, add_zero, add_zero]
  have hL_le : lamL ⬝ᵥ (L *ᵥ b - x) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hL i) (sub_nonpos.mpr (hfeas.bounds i).1)
  have hU_le : lamU ⬝ᵥ (x - U *ᵥ b) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hU i) (sub_nonpos.mpr (hfeas.bounds i).2)
  linarith

end InitialLagrangian

/-! ### Closed-Form Dual Model `(Dual)` and Weak Duality -/

section DualModel

/-- Coordinatewise binary minimizer of `gB ⬝ᵥ b` over `IsBinaryVec b`, setting coordinate `i` to
`1` if `gB i < 0` and `0` otherwise. -/
noncomputable def dualBinaryOpt {ι : Type*} (gB : ι → ℝ) : ι → ℝ :=
  fun i ↦ if gB i < 0 then 1 else 0

/-- Definitional expansion of `dualBinaryOpt`. -/
lemma dualBinaryOpt_def {ι : Type*} (gB : ι → ℝ) :
    dualBinaryOpt gB = fun i ↦ if gB i < 0 then 1 else 0 := rfl

/-- Coordinate evaluation of `dualBinaryOpt`. -/
@[simp, grind =]
lemma dualBinaryOpt_apply {ι : Type*} (gB : ι → ℝ) (i : ι) :
    dualBinaryOpt gB i = if gB i < 0 then 1 else 0 := rfl

/-- `dualBinaryOpt gB` is always a binary vector. -/
lemma isBinaryVec_dualBinaryOpt {ι : Type*} (gB : ι → ℝ) :
    IsBinaryVec (dualBinaryOpt gB) := fun i ↦ by
  rw [dualBinaryOpt_apply]
  split_ifs <;> simp

/-- `dualBinaryOpt gB` minimizes the linear form `gB ⬝ᵥ b` over all binary vectors `b`. -/
theorem dotProduct_dualBinaryOpt_le {ι : Type*} [Fintype ι] (gB b : ι → ℝ)
    (hb : IsBinaryVec b) :
    gB ⬝ᵥ dualBinaryOpt gB ≤ gB ⬝ᵥ b := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [dualBinaryOpt_apply]
  rcases hb i with h0 | h1
  · split_ifs with hlt <;> simp [h0]; linarith
  · split_ifs with hlt <;> simp [h1]; linarith

/-- When `gB ≤ 0` coordinatewise, `gB ⬝ᵥ dualBinaryOpt gB` simplifies to `gB ⬝ᵥ 1`. -/
theorem dotProduct_dualBinaryOpt_eq_dotProduct_one_of_nonpos {ι : Type*} [Fintype ι]
    {gB : ι → ℝ} (hg : ∀ i, gB i ≤ 0) :
    gB ⬝ᵥ dualBinaryOpt gB = gB ⬝ᵥ 1 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBinaryOpt_apply, Pi.one_apply, mul_one]
  split_ifs with hlt
  · ring
  · have hi0 : gB i = 0 := le_antisymm (hg i) (le_of_not_gt hlt)
    simp [hi0]

variable {ι κa κb : Type*} [Fintype ι] [Fintype κa] [Fintype κb]

/-- Unconstrained continuous Lagrangian minimizer
$\hat{\mathbf{x}} = -\frac{1}{2} Q^{-1} (q + A^\top \lambda_a - \lambda_l + \lambda_u)$. -/
noncomputable def dualXHat [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) : ι → ℝ :=
  -((1 / 2 : ℝ) • (Q⁻¹ *ᵥ dualGradX q A lamA lamL lamU))

/-- Definitional expansion of `dualXHat`. -/
lemma dualXHat_def [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) :
    dualXHat Q q A lamA lamL lamU =
      -((1 / 2 : ℝ) • (Q⁻¹ *ᵥ dualGradX q A lamA lamL lamU)) := rfl

/-- Coordinate evaluation of `dualXHat`. -/
@[simp, grind =]
lemma dualXHat_apply [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) (i : ι) :
    dualXHat Q q A lamA lamL lamU i =
      -((1 / 2 : ℝ) * (Q⁻¹ *ᵥ dualGradX q A lamA lamL lamU) i) := rfl

/-- Value of the $\mathbf{x}$-dependent quadratic-plus-linear Lagrangian slice at `dualXHat` when
`Q` is positive definite. -/
theorem quad_linear_dualXHat_eq [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (lamA : κa → ℝ) (lamL lamU : ι → ℝ) :
    let xHat := dualXHat Q q A lamA lamL lamU;
    xHat ⬝ᵥ (Q *ᵥ xHat) + dualGradX q A lamA lamL lamU ⬝ᵥ xHat = -(xHat ⬝ᵥ (Q *ᵥ xHat)) :=
  quad_linear_minVec_eq hQ (dualGradX q A lamA lamL lamU)

/-- Inverse quadratic-form representation of the minimum $\mathbf{x}$-slice value
$- \hat{\mathbf{x}}^\top Q \hat{\mathbf{x}} = -\frac{1}{4} g_x^\top Q^{-1} g_x$. -/
theorem quad_linear_dualXHat_eq_neg_inv [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (q : ι → ℝ) (A : Matrix κa ι ℝ) (lamA : κa → ℝ) (lamL lamU : ι → ℝ) :
    let xHat := dualXHat Q q A lamA lamL lamU;
    let gX := dualGradX q A lamA lamL lamU;
    -(xHat ⬝ᵥ (Q *ᵥ xHat)) = -(1 / 4 : ℝ) * (gX ⬝ᵥ (Q⁻¹ *ᵥ gX)) :=
  quad_linear_minVec_eq_neg_inv hQ (dualGradX q A lamA lamL lamU)

/-- Global unconstrained optimality of `dualXHat` for the $\mathbf{x}$-dependent Lagrangian slice
when `Q` is positive definite. -/
theorem isMinOn_quad_linear_dualXHat [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (lamA : κa → ℝ) (lamL lamU x : ι → ℝ) :
    let xHat := dualXHat Q q A lamA lamL lamU;
    -(xHat ⬝ᵥ (Q *ᵥ xHat)) ≤ x ⬝ᵥ (Q *ᵥ x) + dualGradX q A lamA lamL lamU ⬝ᵥ x :=
  isMinOn_quad_linear_minVec hQ (dualGradX q A lamA lamL lamU) x

/-- Dual feasibility predicate for `(Dual)`: `lamL ≥ 0`, `lamU ≥ 0`, and
`dualGradB B L U lamB lamL lamU ≤ 0` coordinatewise. -/
def IsDualFeasible (B : Matrix κb ι ℝ) (L U : Matrix ι ι ℝ)
    (lamB : κb → ℝ) (lamL lamU : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ lamL i) ∧ (∀ i, 0 ≤ lamU i) ∧ ∀ i, dualGradB B L U lamB lamL lamU i ≤ 0

/-- Definitional expansion of `IsDualFeasible`. -/
lemma isDualFeasible_def (B : Matrix κb ι ℝ) (L U : Matrix ι ι ℝ)
    (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    IsDualFeasible B L U lamB lamL lamU =
      ((∀ i, 0 ≤ lamL i) ∧ (∀ i, 0 ≤ lamU i) ∧ ∀ i, dualGradB B L U lamB lamL lamU i ≤ 0) :=
  rfl

/-- Logical equivalence characterization of `IsDualFeasible`. -/
@[simp, grind =]
lemma isDualFeasible_iff {B : Matrix κb ι ℝ} {L U : Matrix ι ι ℝ}
    {lamB : κb → ℝ} {lamL lamU : ι → ℝ} :
    IsDualFeasible B L U lamB lamL lamU ↔
      (∀ i, 0 ≤ lamL i) ∧ (∀ i, 0 ≤ lamU i) ∧ ∀ i, dualGradB B L U lamB lamL lamU i ≤ 0 :=
  Iff.rfl

/-- Nonnegativity of `lamL` from `IsDualFeasible`. -/
lemma IsDualFeasible.lamL_nonneg {B : Matrix κb ι ℝ} {L U : Matrix ι ι ℝ}
    {lamB : κb → ℝ} {lamL lamU : ι → ℝ} (h : IsDualFeasible B L U lamB lamL lamU) (i : ι) :
    0 ≤ lamL i := h.1 i

/-- Nonnegativity of `lamU` from `IsDualFeasible`. -/
lemma IsDualFeasible.lamU_nonneg {B : Matrix κb ι ℝ} {L U : Matrix ι ι ℝ}
    {lamB : κb → ℝ} {lamL lamU : ι → ℝ} (h : IsDualFeasible B L U lamB lamL lamU) (i : ι) :
    0 ≤ lamU i := h.2.1 i

/-- Nonpositivity of `dualGradB` from `IsDualFeasible`. -/
lemma IsDualFeasible.dualGradB_nonpos {B : Matrix κb ι ℝ} {L U : Matrix ι ι ℝ}
    {lamB : κb → ℝ} {lamL lamU : ι → ℝ} (h : IsDualFeasible B L U lamB lamL lamU) (i : ι) :
    dualGradB B L U lamB lamL lamU i ≤ 0 := h.2.2 i

/-- Closed-form dual objective of `(Dual)` when `Q` is positive definite. -/
noncomputable def dualObj [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) : ℝ :=
  -(dualXHat Q q A lamA lamL lamU ⬝ᵥ (Q *ᵥ dualXHat Q q A lamA lamL lamU)) +
    dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb

/-- Definitional expansion of `dualObj`. -/
lemma dualObj_def [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    dualObj Q q A ca L U B cb lamA lamB lamL lamU =
      -(dualXHat Q q A lamA lamL lamU ⬝ᵥ (Q *ᵥ dualXHat Q q A lamA lamL lamU)) +
        dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb := rfl

/-- Evaluation lemma for `dualObj`. -/
@[simp, grind =]
lemma dualObj_apply [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    dualObj Q q A ca L U B cb lamA lamB lamL lamU =
      -(dualXHat Q q A lamA lamL lamU ⬝ᵥ (Q *ᵥ dualXHat Q q A lamA lamL lamU)) +
        dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb := rfl

/-- Optimal dual objective value of `(Dual)`, defined as the supremum of `dualObj` over dual
feasible multipliers.

Note: `sSup` on `ℝ` defaults to `0` when the dual feasible set is empty or unbounded above;
weak-duality theorems guard against these defaults by assuming dual and primal feasibility. -/
noncomputable def dualOptimalVal [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    ℝ :=
  sSup {v | ∃ lamA lamB lamL lamU, IsDualFeasible B L U lamB lamL lamU ∧
    v = dualObj Q q A ca L U B cb lamA lamB lamL lamU}

/-- Definitional expansion of `dualOptimalVal`. -/
lemma dualOptimalVal_def [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    dualOptimalVal Q q A ca L U B cb =
      sSup {v | ∃ lamA lamB lamL lamU, IsDualFeasible B L U lamB lamL lamU ∧
        v = dualObj Q q A ca L U B cb lamA lamB lamL lamU} := rfl

/-- Evaluation lemma for `dualOptimalVal`. -/
@[simp, grind =]
lemma dualOptimalVal_apply [DecidableEq ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    dualOptimalVal Q q A ca L U B cb =
      sSup {v | ∃ lamA lamB lamL lamU, IsDualFeasible B L U lamB lamL lamU ∧
        v = dualObj Q q A ca L U B cb lamA lamB lamL lamU} := rfl

/-- Dual objective lower bound on `primLagrangian` for any dual feasible multipliers, any
`x : ι → ℝ`, and any binary vector `b`. -/
theorem dualObj_le_primLagrangian [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {lamA : κa → ℝ} {lamB : κb → ℝ} {lamL lamU : ι → ℝ}
    (hdual : IsDualFeasible B L U lamB lamL lamU) (x : ι → ℝ) {b : ι → ℝ}
    (hb : IsBinaryVec b) :
    dualObj Q q A ca L U B cb lamA lamB lamL lamU ≤
      primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b := by
  rw [dualObj_def, primLagrangian_eq_grouped]
  have hx := isMinOn_quad_linear_dualXHat hQ q A lamA lamL lamU x
  have hb_le : dualGradB B L U lamB lamL lamU ⬝ᵥ 1 ≤
      dualGradB B L U lamB lamL lamU ⬝ᵥ b := by
    rw [← dotProduct_dualBinaryOpt_eq_dotProduct_one_of_nonpos hdual.dualGradB_nonpos]
    exact dotProduct_dualBinaryOpt_le (dualGradB B L U lamB lamL lamU) b hb
  linarith

/-- Weak duality for `(Dual)`: for any dual feasible multipliers and any primal feasible
`(x, b)`, `dualObj ≤ primObj Q q x`. -/
theorem dualObj_le_primObj [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {q : ι → ℝ}
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {lamA : κa → ℝ} {lamB : κb → ℝ} {lamL lamU : ι → ℝ}
    (hdual : IsDualFeasible B L U lamB lamL lamU) {x b : ι → ℝ}
    (hprim : IsPrimFeasible A ca L U B cb x b) :
    dualObj Q q A ca L U B cb lamA lamB lamL lamU ≤ primObj Q q x :=
  (dualObj_le_primLagrangian hQ q hdual x hprim.binary).trans
    (primLagrangian_le_primObj hprim hdual.lamL_nonneg hdual.lamU_nonneg)

/-- Whenever `(Prim)` is feasible and `Q` is positive definite, the set of dual feasible objective
values is bounded above. -/
theorem bddAbove_dualObj_of_feasible [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    (hne : (primFeasibleSet A ca L U B cb).Nonempty) :
    BddAbove {v | ∃ lamA lamB lamL lamU, IsDualFeasible B L U lamB lamL lamU ∧
      v = dualObj Q q A ca L U B cb lamA lamB lamL lamU} := by
  obtain ⟨⟨x₀, b₀⟩, hprim₀⟩ := hne
  refine ⟨primObj Q q x₀, ?_⟩
  rintro v ⟨lamA, lamB, lamL, lamU, hdual, rfl⟩
  exact dualObj_le_primObj hQ hdual hprim₀

/-- Every dual feasible multiplier tuple achieves objective at most `dualOptimalVal` when `(Prim)`
is feasible. -/
theorem dualObj_le_dualOptimalVal [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {q : ι → ℝ}
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    (hne : (primFeasibleSet A ca L U B cb).Nonempty)
    {lamA : κa → ℝ} {lamB : κb → ℝ} {lamL lamU : ι → ℝ}
    (hdual : IsDualFeasible B L U lamB lamL lamU) :
    dualObj Q q A ca L U B cb lamA lamB lamL lamU ≤ dualOptimalVal Q q A ca L U B cb :=
  le_csSup (bddAbove_dualObj_of_feasible hQ q hne) ⟨lamA, lamB, lamL, lamU, hdual, rfl⟩

/-- `dualOptimalVal` bounds every primal feasible objective value from below when dual feasible
multipliers exist. -/
theorem dualOptimalVal_le_primObj [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {q : ι → ℝ}
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    (hne_dual : ∃ (_lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ),
      IsDualFeasible B L U lamB lamL lamU)
    {x b : ι → ℝ} (hprim : IsPrimFeasible A ca L U B cb x b) :
    dualOptimalVal Q q A ca L U B cb ≤ primObj Q q x := by
  obtain ⟨lamA₀, lamB₀, lamL₀, lamU₀, hdual₀⟩ := hne_dual
  refine csSup_le ⟨dualObj Q q A ca L U B cb lamA₀ lamB₀ lamL₀ lamU₀,
    lamA₀, lamB₀, lamL₀, lamU₀, hdual₀, rfl⟩ ?_
  rintro v ⟨lamA, lamB, lamL, lamU, hdual, rfl⟩
  exact dualObj_le_primObj hQ hdual hprim

/-- Weak duality inequality `dualOptimalVal ≤ primOptimalVal` when `Q` is positive definite and
both the dual and primal feasible sets are nonempty. -/
theorem dualOptimalVal_le_primOptimalVal [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (q : ι → ℝ) {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ}
    {cb : κb → ℝ}
    (hne_dual : ∃ (_lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ),
      IsDualFeasible B L U lamB lamL lamU)
    (hne_prim : (primFeasibleSet A ca L U B cb).Nonempty) :
    dualOptimalVal Q q A ca L U B cb ≤ primOptimalVal Q q A ca L U B cb := by
  obtain ⟨⟨x₀, b₀⟩, hprim₀⟩ := hne_prim
  refine le_csInf ⟨primObj Q q x₀, x₀, b₀, hprim₀, rfl⟩ ?_
  rintro v ⟨x, b, hprim, rfl⟩
  exact dualOptimalVal_le_primObj hQ hne_dual hprim

end DualModel

/-! ### Diagonalized Dual Model Lower Bound (`Φ` Relaxation) -/

section DiagonalDualLowerBound

variable {ι κa κb : Type*} [Fintype ι] [Fintype κa] [Fintype κb] [DecidableEq ι]

/-- Dual objective obtained by replacing $Q$ with its positive-definite diagonal lower bound
$\Phi = \mathrm{diagInvL1Matrix}(Q)$. -/
noncomputable def diagDualObj (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) : ℝ :=
  dualObj (diagInvL1Matrix Q) q A ca L U B cb lamA lamB lamL lamU

/-- Definitional expansion of `diagDualObj`. -/
lemma diagDualObj_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    diagDualObj Q q A ca L U B cb lamA lamB lamL lamU =
      dualObj (diagInvL1Matrix Q) q A ca L U B cb lamA lamB lamL lamU := rfl

/-- Evaluation lemma for `diagDualObj`. -/
@[simp, grind =]
lemma diagDualObj_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    diagDualObj Q q A ca L U B cb lamA lamB lamL lamU =
      dualObj (diagInvL1Matrix Q) q A ca L U B cb lamA lamB lamL lamU := rfl

/-- Optimal dual value of the diagonalized $\Phi$-relaxation. -/
noncomputable def diagDualOptimalVal (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) : ℝ :=
  dualOptimalVal (diagInvL1Matrix Q) q A ca L U B cb

/-- Definitional expansion of `diagDualOptimalVal`. -/
lemma diagDualOptimalVal_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    diagDualOptimalVal Q q A ca L U B cb =
      dualOptimalVal (diagInvL1Matrix Q) q A ca L U B cb := rfl

/-- Evaluation lemma for `diagDualOptimalVal`. -/
@[simp, grind =]
lemma diagDualOptimalVal_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    diagDualOptimalVal Q q A ca L U B cb =
      dualOptimalVal (diagInvL1Matrix Q) q A ca L U B cb := rfl

/-- Pointwise lower-bound inequality `diagDualObj ≤ dualObj` for all multipliers whenever `Q` is
positive definite. -/
theorem diagDualObj_le_dualObj {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    diagDualObj Q q A ca L U B cb lamA lamB lamL lamU ≤
      dualObj Q q A ca L U B cb lamA lamB lamL lamU := by
  rw [diagDualObj_def, dualObj_def, dualObj_def,
    quad_linear_dualXHat_eq_neg_inv (posDef_diagInvL1Matrix hQ),
    quad_linear_dualXHat_eq_neg_inv hQ]
  have hinv := dotProduct_mulVec_inv_le_diagInvL1Matrix_inv hQ (dualGradX q A lamA lamL lamU)
  linarith

/-- Pointwise sandwich lower bound `diagDualObj ≤ primObj` for any dual feasible multipliers and
primal feasible `(x, b)`. -/
theorem diagDualObj_le_primObj {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {q : ι → ℝ}
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {lamA : κa → ℝ} {lamB : κb → ℝ} {lamL lamU : ι → ℝ}
    (hdual : IsDualFeasible B L U lamB lamL lamU) {x b : ι → ℝ}
    (hprim : IsPrimFeasible A ca L U B cb x b) :
    diagDualObj Q q A ca L U B cb lamA lamB lamL lamU ≤ primObj Q q x :=
  (diagDualObj_le_dualObj hQ q A ca L U B cb lamA lamB lamL lamU).trans
    (dualObj_le_primObj hQ hdual hprim)

/-- Diagonal dual optimal value lower bound `diagDualOptimalVal ≤ dualOptimalVal`. -/
theorem diagDualOptimalVal_le_dualOptimalVal {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    (hne_dual : ∃ (_lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ),
      IsDualFeasible B L U lamB lamL lamU)
    (hne_prim : (primFeasibleSet A ca L U B cb).Nonempty) :
    diagDualOptimalVal Q q A ca L U B cb ≤ dualOptimalVal Q q A ca L U B cb := by
  obtain ⟨lamA₀, lamB₀, lamL₀, lamU₀, hdual₀⟩ := hne_dual
  rw [diagDualOptimalVal_def, dualOptimalVal_def]
  refine csSup_le ⟨dualObj (diagInvL1Matrix Q) q A ca L U B cb lamA₀ lamB₀ lamL₀ lamU₀,
    lamA₀, lamB₀, lamL₀, lamU₀, hdual₀, rfl⟩ ?_
  rintro v ⟨lamA, lamB, lamL, lamU, hdual, rfl⟩
  exact (diagDualObj_le_dualObj hQ q A ca L U B cb lamA lamB lamL lamU).trans
    (dualObj_le_dualOptimalVal hQ hne_prim hdual)

/-- Full relaxation sandwich `diagDualOptimalVal ≤ primOptimalVal`. -/
theorem diagDualOptimalVal_le_primOptimalVal {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    (hne_dual : ∃ (_lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ),
      IsDualFeasible B L U lamB lamL lamU)
    (hne_prim : (primFeasibleSet A ca L U B cb).Nonempty) :
    diagDualOptimalVal Q q A ca L U B cb ≤ primOptimalVal Q q A ca L U B cb :=
  (diagDualOptimalVal_le_dualOptimalVal hQ q hne_dual hne_prim).trans
    (dualOptimalVal_le_primOptimalVal hQ q hne_dual hne_prim)

end DiagonalDualLowerBound

/-! ### Augmented Model `(Augm)`, Shifted-Hessian Bound, and Surrogate Analysis -/

section AugmentedModel

/-- Shifted linear gradient $g_x - 2 \lambda_g A^\top \mathbf{c}_a$ in the exact quadratic
expansion of `diagAugmLagrangian`. -/
def augmLinGrad {ι κa : Type*} [Fintype κa] (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) : ι → ℝ :=
  dualGradX q A lamA lamL lamU - (2 * lamG) • (Aᵀ *ᵥ ca)

/-- Definitional expansion of `augmLinGrad`. -/
lemma augmLinGrad_def {ι κa : Type*} [Fintype κa] (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) :
    augmLinGrad q A ca lamA lamL lamU lamG =
      dualGradX q A lamA lamL lamU - (2 * lamG) • (Aᵀ *ᵥ ca) := rfl

/-- Coordinate evaluation of `augmLinGrad`. -/
@[simp, grind =]
lemma augmLinGrad_apply {ι κa : Type*} [Fintype κa] (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (i : ι) :
    augmLinGrad q A ca lamA lamL lamU lamG i =
      dualGradX q A lamA lamL lamU i - (2 * lamG) * (Aᵀ *ᵥ ca) i := rfl

variable {ι κa κb : Type*} [Fintype ι] [Fintype κa] [Fintype κb]

/-- Augmented Lagrangian function adding the quadratic equality penalty
$\lambda_g \|A\mathbf{x} - \mathbf{c}_a\|_2^2$ to `primLagrangian`. -/
def augmLagrangian (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (x b : ι → ℝ) : ℝ :=
  primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b +
    lamG * ∑ i : κa, ((A *ᵥ x - ca) i) ^ 2

/-- Definitional expansion of `augmLagrangian`. -/
lemma augmLagrangian_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (x b : ι → ℝ) :
    augmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b =
      primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b +
        lamG * ∑ i : κa, ((A *ᵥ x - ca) i) ^ 2 := rfl

/-- Evaluation lemma for `augmLagrangian`. -/
@[simp, grind =]
lemma augmLagrangian_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (x b : ι → ℝ) :
    augmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b =
      primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b +
        lamG * ∑ i : κa, ((A *ᵥ x - ca) i) ^ 2 := rfl

/-- At `lamG = 0`, `augmLagrangian` reduces to `primLagrangian`. -/
lemma augmLagrangian_zero_lamG (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU x b : ι → ℝ) :
    augmLagrangian Q q A ca L U B cb lamA lamB lamL lamU 0 x b =
      primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b := by
  rw [augmLagrangian_def]
  simp

/-- On primal feasible points, the augmented penalty vanishes and `augmLagrangian` equals
`primLagrangian`. -/
theorem augmLagrangian_eq_primLagrangian_of_feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) {x b : ι → ℝ}
    (hprim : IsPrimFeasible A ca L U B cb x b) :
    augmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b =
      primLagrangian Q q A ca L U B cb lamA lamB lamL lamU x b := by
  rw [augmLagrangian_def]
  simp [hprim.mulVec_x_eq]

/-- Weak duality for `augmLagrangian`: on any primal feasible `(x, b)` with `lamL ≥ 0` and
`lamU ≥ 0`, `augmLagrangian ≤ primObj Q q x`. -/
theorem augmLagrangian_le_primObj {Q : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {lamA : κa → ℝ} {lamB : κb → ℝ} {lamL lamU : ι → ℝ} (lamG : ℝ) {x b : ι → ℝ}
    (hprim : IsPrimFeasible A ca L U B cb x b)
    (hL : ∀ i, 0 ≤ lamL i) (hU : ∀ i, 0 ≤ lamU i) :
    augmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b ≤ primObj Q q x := by
  rw [augmLagrangian_eq_primLagrangian_of_feasible lamA lamB lamL lamU lamG hprim]
  exact primLagrangian_le_primObj hprim hL hU

section DiagonalAugmented

variable [DecidableEq ι]

/-- Diagonalized augmented Lagrangian obtained by replacing $Q$ with
$\Phi = \mathrm{diagInvL1Matrix}(Q)$ in `augmLagrangian`. -/
noncomputable def diagAugmLagrangian (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (x b : ι → ℝ) : ℝ :=
  augmLagrangian (diagInvL1Matrix Q) q A ca L U B cb lamA lamB lamL lamU lamG x b

/-- Definitional expansion of `diagAugmLagrangian`. -/
lemma diagAugmLagrangian_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (x b : ι → ℝ) :
    diagAugmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b =
      augmLagrangian (diagInvL1Matrix Q) q A ca L U B cb lamA lamB lamL lamU lamG x b := rfl

/-- Evaluation lemma for `diagAugmLagrangian`. -/
@[simp, grind =]
lemma diagAugmLagrangian_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (x b : ι → ℝ) :
    diagAugmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b =
      augmLagrangian (diagInvL1Matrix Q) q A ca L U B cb lamA lamB lamL lamU lamG x b := rfl

/-- Pointwise relaxation inequality `diagAugmLagrangian ≤ augmLagrangian` for all `(x, b)` when `Q`
is positive definite. -/
theorem diagAugmLagrangian_le_augmLagrangian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (x b : ι → ℝ) :
    diagAugmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b ≤
      augmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b := by
  rw [diagAugmLagrangian_def, augmLagrangian_def, augmLagrangian_def,
    primLagrangian_eq_grouped, primLagrangian_eq_grouped]
  have hquad := dotProduct_mulVec_diagInvL1Matrix_le hQ x
  linarith

/-- Shifted Hessian $\Phi + \lambda_g A^\top A$ governing the exact continuous $\mathbf{x}$-slice
of `diagAugmLagrangian`. -/
noncomputable def augmHessian (Q : Matrix ι ι ℝ) (A : Matrix κa ι ℝ) (lamG : ℝ) :
    Matrix ι ι ℝ :=
  diagInvL1Matrix Q + lamG • (Aᵀ * A)

/-- Definitional expansion of `augmHessian`. -/
lemma augmHessian_def (Q : Matrix ι ι ℝ) (A : Matrix κa ι ℝ) (lamG : ℝ) :
    augmHessian Q A lamG = diagInvL1Matrix Q + lamG • (Aᵀ * A) := rfl

/-- Entrywise evaluation of `augmHessian`. -/
@[simp, grind =]
lemma augmHessian_apply (Q : Matrix ι ι ℝ) (A : Matrix κa ι ℝ) (lamG : ℝ) (i j : ι) :
    augmHessian Q A lamG i j = diagInvL1Matrix Q i j + lamG * (Aᵀ * A) i j := rfl

/-- Exact quadratic grouping of `diagAugmLagrangian` in terms of `augmHessian` and
`augmLinGrad`. -/
theorem diagAugmLagrangian_eq_grouped (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (x b : ι → ℝ) :
    diagAugmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b =
      x ⬝ᵥ (augmHessian Q A lamG *ᵥ x) + augmLinGrad q A ca lamA lamL lamU lamG ⬝ᵥ x +
        dualGradB B L U lamB lamL lamU ⬝ᵥ b - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb +
        lamG * (ca ⬝ᵥ ca) := by
  rw [diagAugmLagrangian_def, augmLagrangian_def, primLagrangian_eq_grouped,
    augmHessian_def, augmLinGrad_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mulVec_mulVec, dotProduct_comm x (Aᵀ *ᵥ (A *ᵥ x)),
    transpose_mulVec_dotProduct A (A *ᵥ x) x, transpose_mulVec_dotProduct A ca x]
  have hsq : ∑ i : κa, ((A *ᵥ x - ca) i) ^ 2 = (A *ᵥ x - ca) ⬝ᵥ (A *ᵥ x - ca) := by
    simp only [dotProduct, sq]
  rw [hsq, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (A *ᵥ x) ca]
  ring

/-- The shifted Hessian `augmHessian Q A lamG` is positive definite whenever `Q` is positive
definite and `0 ≤ lamG`. -/
theorem augmHessian_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (A : Matrix κa ι ℝ)
    {lamG : ℝ} (hlamG : 0 ≤ lamG) :
    (augmHessian Q A lamG).PosDef := by
  have hPhi := posDef_diagInvL1Matrix hQ
  have hHerm : (augmHessian Q A lamG).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, augmHessian_def]
    refine (diagInvL1Matrix_isSymm Q).add ?_
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hPhi_pos : 0 < x ⬝ᵥ (diagInvL1Matrix Q *ᵥ x) := by
    simpa only [star_trivial] using hPhi.dotProduct_mulVec_pos hx
  have hAtA : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i : κa, ((A *ᵥ x) i) ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_comm x (Aᵀ *ᵥ (A *ᵥ x)), transpose_mulVec_dotProduct]
    simp only [dotProduct, sq]
  have hpen_nn : 0 ≤ lamG * ∑ i : κa, ((A *ᵥ x) i) ^ 2 :=
    mul_nonneg hlamG (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [star_trivial, augmHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hAtA]
  linarith

/-- Exact continuous minimizer of `diagAugmLagrangian` with respect to $\mathbf{x}$. -/
noncomputable def diagAugmXHat (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) : ι → ℝ :=
  -((1 / 2 : ℝ) • ((augmHessian Q A lamG)⁻¹ *ᵥ augmLinGrad q A ca lamA lamL lamU lamG))

/-- Definitional expansion of `diagAugmXHat`. -/
lemma diagAugmXHat_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) :
    diagAugmXHat Q q A ca lamA lamL lamU lamG =
      -((1 / 2 : ℝ) •
        ((augmHessian Q A lamG)⁻¹ *ᵥ augmLinGrad q A ca lamA lamL lamU lamG)) := rfl

/-- Coordinate evaluation of `diagAugmXHat`. -/
@[simp, grind =]
lemma diagAugmXHat_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (lamA : κa → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) (i : ι) :
    diagAugmXHat Q q A ca lamA lamL lamU lamG i =
      -((1 / 2 : ℝ) *
        ((augmHessian Q A lamG)⁻¹ *ᵥ augmLinGrad q A ca lamA lamL lamU lamG) i) := rfl

/-- Exact shifted-Hessian dual objective obtained by minimizing `diagAugmLagrangian` over
$\mathbf{x} \in \mathbb{R}^\iota$ and $\mathbf{b} \in \{0, 1\}^\iota$. -/
noncomputable def diagAugmDualObj (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) : ℝ :=
  -(diagAugmXHat Q q A ca lamA lamL lamU lamG ⬝ᵥ
      (augmHessian Q A lamG *ᵥ diagAugmXHat Q q A ca lamA lamL lamU lamG)) +
    dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb + lamG * (ca ⬝ᵥ ca)

/-- Definitional expansion of `diagAugmDualObj`. -/
lemma diagAugmDualObj_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) :
    diagAugmDualObj Q q A ca L U B cb lamA lamB lamL lamU lamG =
      -(diagAugmXHat Q q A ca lamA lamL lamU lamG ⬝ᵥ
          (augmHessian Q A lamG *ᵥ diagAugmXHat Q q A ca lamA lamL lamU lamG)) +
        dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb +
        lamG * (ca ⬝ᵥ ca) := rfl

/-- Evaluation lemma for `diagAugmDualObj`. -/
@[simp, grind =]
lemma diagAugmDualObj_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) :
    diagAugmDualObj Q q A ca L U B cb lamA lamB lamL lamU lamG =
      -(diagAugmXHat Q q A ca lamA lamL lamU lamG ⬝ᵥ
          (augmHessian Q A lamG *ᵥ diagAugmXHat Q q A ca lamA lamL lamU lamG)) +
        dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb +
        lamG * (ca ⬝ᵥ ca) := rfl

/-- Exact dual lower bound `diagAugmDualObj ≤ diagAugmLagrangian` for all dual feasible
multipliers, `0 ≤ lamG`, `x : ι → ℝ`, and binary vectors `b`. -/
theorem diagAugmDualObj_le_diagAugmLagrangian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {lamA : κa → ℝ} {lamB : κb → ℝ} {lamL lamU : ι → ℝ}
    (hdual : IsDualFeasible B L U lamB lamL lamU) {lamG : ℝ} (hlamG : 0 ≤ lamG)
    (x : ι → ℝ) {b : ι → ℝ} (hb : IsBinaryVec b) :
    diagAugmDualObj Q q A ca L U B cb lamA lamB lamL lamU lamG ≤
      diagAugmLagrangian Q q A ca L U B cb lamA lamB lamL lamU lamG x b := by
  rw [diagAugmDualObj_def, diagAugmXHat_def, diagAugmLagrangian_eq_grouped]
  have hx := isMinOn_quad_linear_minVec (augmHessian_posDef hQ A hlamG)
    (augmLinGrad q A ca lamA lamL lamU lamG) x
  have hb_le : dualGradB B L U lamB lamL lamU ⬝ᵥ 1 ≤
      dualGradB B L U lamB lamL lamU ⬝ᵥ b := by
    rw [← dotProduct_dualBinaryOpt_eq_dotProduct_one_of_nonpos hdual.dualGradB_nonpos]
    exact dotProduct_dualBinaryOpt_le (dualGradB B L U lamB lamL lamU) b hb
  linarith

/-- Exact weak duality for the shifted-Hessian augmented dual objective:
`diagAugmDualObj ≤ primObj Q q x` whenever `Q` is positive definite, `0 ≤ lamG`,
`(lamA, lamB, lamL, lamU)` is dual feasible, and `(x, b)` is primal feasible. -/
theorem diagAugmDualObj_le_primObj {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {q : ι → ℝ}
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {lamA : κa → ℝ} {lamB : κb → ℝ} {lamL lamU : ι → ℝ}
    (hdual : IsDualFeasible B L U lamB lamL lamU) {lamG : ℝ} (hlamG : 0 ≤ lamG)
    {x b : ι → ℝ} (hprim : IsPrimFeasible A ca L U B cb x b) :
    diagAugmDualObj Q q A ca L U B cb lamA lamB lamL lamU lamG ≤ primObj Q q x :=
  (diagAugmDualObj_le_diagAugmLagrangian hQ q hdual hlamG x hprim.binary).trans
    ((diagAugmLagrangian_le_augmLagrangian hQ q A ca L U B cb lamA lamB lamL lamU lamG x b).trans
      (augmLagrangian_le_primObj lamG hprim hdual.lamL_nonneg hdual.lamU_nonneg))

/-- Closed-form heuristic augmented surrogate objective evaluating the quadratic penalty at
`dualXHat Q q A lamA lamL lamU`. -/
noncomputable def augmHeuristicObj (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) : ℝ :=
  -(dualXHat Q q A lamA lamL lamU ⬝ᵥ
      (diagInvL1Matrix Q *ᵥ dualXHat Q q A lamA lamL lamU)) +
    dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb +
    lamG * ∑ i : κa, ((A *ᵥ dualXHat Q q A lamA lamL lamU - ca) i) ^ 2

/-- Definitional expansion of `augmHeuristicObj`. -/
lemma augmHeuristicObj_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) :
    augmHeuristicObj Q q A ca L U B cb lamA lamB lamL lamU lamG =
      -(dualXHat Q q A lamA lamL lamU ⬝ᵥ
          (diagInvL1Matrix Q *ᵥ dualXHat Q q A lamA lamL lamU)) +
        dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb +
        lamG * ∑ i : κa, ((A *ᵥ dualXHat Q q A lamA lamL lamU - ca) i) ^ 2 := rfl

/-- Evaluation lemma for `augmHeuristicObj`. -/
@[simp, grind =]
lemma augmHeuristicObj_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) (lamG : ℝ) :
    augmHeuristicObj Q q A ca L U B cb lamA lamB lamL lamU lamG =
      -(dualXHat Q q A lamA lamL lamU ⬝ᵥ
          (diagInvL1Matrix Q *ᵥ dualXHat Q q A lamA lamL lamU)) +
        dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb +
        lamG * ∑ i : κa, ((A *ᵥ dualXHat Q q A lamA lamL lamU - ca) i) ^ 2 := rfl

/-- At `lamG = 0`, the penalty term in `augmHeuristicObj` drops out. -/
lemma augmHeuristicObj_zero_lamG (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    augmHeuristicObj Q q A ca L U B cb lamA lamB lamL lamU 0 =
      -(dualXHat Q q A lamA lamL lamU ⬝ᵥ
          (diagInvL1Matrix Q *ᵥ dualXHat Q q A lamA lamL lamU)) +
        dualGradB B L U lamB lamL lamU ⬝ᵥ 1 - lamA ⬝ᵥ ca - lamB ⬝ᵥ cb := by
  rw [augmHeuristicObj_def]
  simp

/-- Whenever `diagInvL1Matrix Q = Q` (in particular for positive diagonal `Q`),
`augmHeuristicObj` at `lamG = 0` coincides identically with `diagDualObj`. -/
theorem augmHeuristicObj_zero_lamG_eq_diagDualObj {Q : Matrix ι ι ℝ}
    (hdiag : diagInvL1Matrix Q = Q) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (lamA : κa → ℝ) (lamB : κb → ℝ) (lamL lamU : ι → ℝ) :
    augmHeuristicObj Q q A ca L U B cb lamA lamB lamL lamU 0 =
      diagDualObj Q q A ca L U B cb lamA lamB lamL lamU := by
  rw [augmHeuristicObj_zero_lamG, diagDualObj_def, dualObj_def, hdiag]

end DiagonalAugmented

/-- Concrete `Fin 1` counterexample showing that for `lamG > 0` and `A *ᵥ dualXHat ≠ ca`, the
closed-form surrogate `augmHeuristicObj` can strictly exceed `primOptimalVal`. -/
theorem exists_augmHeuristicObj_gt_primOptimalVal :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (q : Fin 1 → ℝ)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (ca : Fin 1 → ℝ)
      (L U : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ) (cb : Fin 1 → ℝ)
      (lamA lamB lamL lamU : Fin 1 → ℝ) (lamG : ℝ),
      Q.PosDef ∧
      (primFeasibleSet A ca L U B cb).Nonempty ∧
      IsDualFeasible B L U lamB lamL lamU ∧
      0 < lamG ∧
      primOptimalVal Q q A ca L U B cb <
        augmHeuristicObj Q q A ca L U B cb lamA lamB lamL lamU lamG := by
  refine ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0, (1 : Matrix (Fin 1) (Fin 1) ℝ), 1,
    0, (1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ), 1,
    0, 0, 0, 0, 2, ?_, ?_, ?_, by norm_num, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simpa [star_trivial, dotProduct, one_mulVec] using mul_self_pos.mpr hx0
  · refine ⟨⟨1, 1⟩, ?_⟩
    rw [mem_primFeasibleSet_iff, isPrimFeasible_iff]
    refine ⟨by simp, fun i ↦ by fin_cases i; simp, by simp, isBinaryVec_const_one⟩
  · rw [isDualFeasible_iff]
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun i ↦ ?_⟩
    fin_cases i
    simp [dualGradB_apply]
  · have hprim_opt : primOptimalVal (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ≤ 1 := by
      have hfeas : IsPrimFeasible (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 :=
        ⟨by simp, fun i ↦ by fin_cases i; simp, by simp, isBinaryVec_const_one⟩
      have hle := primOptimalVal_le_of_feasible (Q := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (q := 0) hfeas
      have hobj : primObj (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Fin 1 → ℝ) = 1 := by
        simp [primObj_apply, dotProduct]
      linarith
    have hxHat : dualXHat (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 = 0 := by
      ext i
      fin_cases i
      simp [dualXHat_apply, dualGradX_apply]
    have hheur : augmHeuristicObj (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 0 0 2 = 2 := by
      rw [augmHeuristicObj_def, hxHat]
      simp [dualGradB_apply, dotProduct]
    linarith

end AugmentedModel

end Papers.arxiv_2602_00429
