module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Baggiani, Martin Herdegen, Leandro
   Sanchez-Betancourt, "Competition between DEXs through Dynamic Fees", arXiv:2603.09669 (v1),
   https://arxiv.org/abs/2603.09669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2603_09669.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Dynamic Fee Competition Between Decentralized Exchanges: HJB Equations and Nash Equilibrium

Hamiltonian Legendre--Fenchel optimization, coupled and decoupled HJB PDE reductions, explicit
Cole--Hopf matrix-exponential solutions for both liquidity pools, log-ratio optimal feedback fees,
and Theorem 2.2 (`duopoly_nash_equilibrium_theorem`) for Section 2 of Baggiani, Herdegen, and
Sanchez-Betancourt (`arXiv:2603.09669v1`).

## Main declarations

- `controlledBuyObj_eq_expTiltObj`, `controlledSellObj_eq_expTiltObj`, `optBuyFee`,
  `optSellFee`, `duopoly_buySup_eq`, `duopoly_sellSup_eq`, `duopoly_buyObj_le`,
  `duopoly_sellObj_le`, `duopoly_buyOpt_iff`, `duopoly_sellOpt_iff`
- `duopolyCoupledHJBResidualA`, `duopolyCoupledHJBResidualB`, `duopoly_coupledHJB_reduced_eqA`,
  `duopoly_coupledHJB_reduced_eqB`, `duopolyApproxHJBResidualA`, `duopolyApproxHJBResidualB`,
  `duopoly_approxHJB_reduced_eqA`, `duopoly_approxHJB_reduced_eqB`
- `approxGenUpA`, `approxGenDnA`, `approxGenUpB`, `approxGenDnB`, `duopolyApproxWeightA`,
  `duopolyApproxWeightB`, `duopolyApproxValueA`, `duopolyApproxValueB`, `duopolyOptBuyFeeA`,
  `duopolyOptSellFeeA`, `duopolyOptBuyFeeB`, `duopolyOptSellFeeB`
- `duopoly_approxHJB_solutionA`, `duopoly_approxHJB_solutionB`,
  `duopoly_nash_equilibrium_theorem`, `cpmm_duopoly_nash_equilibrium`

## Source correspondence

- `main_New.tex` (`arXiv:2603.09669v1`), Section 2 (lines 294--484, Theorem 2.2) and Section 3
  (lines 496--503).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2603_09669

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid
  IsDuopolyMarket.poolA_ok IsDuopolyMarket.poolB_ok

/-! ### 1. Hamiltonian Objectives, Suprema, and Optimal Feedback Fees -/

section HamiltonianOptimization

/-- Exact equivalence between the buy Hamiltonian objective and `Real.expTiltObj`. -/
theorem controlledBuyObj_eq_expTiltObj (P Q : DexPool) (s : ℝ) {i : P.NodeIdx} (hi : 0 < i.val)
    (j : Q.NodeIdx) (dv m : ℝ) :
    controlledBuyIntensity P Q s 0 m i j * (dv + m * P.buyRateAt i * P.buyDeltaAt i) =
      Real.expTiltObj (P.lamBuy * Real.exp ((P.kappaOracle * s + P.kappaComp * Q.buyRateAt j -
        P.aggKappa * P.buyRateAt i) * P.buyDeltaAt i))
        P.aggKappa (P.buyRateAt i * P.buyDeltaAt i) dv m := by
  rw [controlledBuyIntensity_apply, ite_eq_left hi, Real.expTiltObj_apply,
    DexPool.feeBuyRateAt_apply, DexPool.aggKappa_apply]
  have hexp : (P.kappaOracle * ((s - 0) - (1 + m) * P.buyRateAt i) +
      P.kappaComp * (Q.buyRateAt j - (1 + m) * P.buyRateAt i)) * P.buyDeltaAt i =
      (P.kappaOracle * s + P.kappaComp * Q.buyRateAt j -
        (P.kappaOracle + P.kappaComp) * P.buyRateAt i) * P.buyDeltaAt i +
      (-(P.kappaOracle + P.kappaComp) * (P.buyRateAt i * P.buyDeltaAt i) * m) := by ring
  rw [hexp, Real.exp_add]; ring

/-- Exact equivalence between the sell Hamiltonian objective and `Real.expTiltObj`. -/
theorem controlledSellObj_eq_expTiltObj (P Q : DexPool) (s : ℝ)
    {i : P.NodeIdx} (hi : i.val < 2 * P.reserveGrid.halfLen) (j : Q.NodeIdx) (dv p : ℝ) :
    controlledSellIntensity P Q s 0 p i j * (dv + p * P.sellRateAt i * P.sellDeltaAt i) =
      Real.expTiltObj (P.lamSell * Real.exp ((P.aggKappa * P.sellRateAt i - P.kappaOracle * s -
        P.kappaComp * Q.sellRateAt j) * P.sellDeltaAt i))
        P.aggKappa (P.sellRateAt i * P.sellDeltaAt i) dv p := by
  rw [controlledSellIntensity_apply, ite_eq_left hi, Real.expTiltObj_apply,
    DexPool.feeSellRateAt_apply, DexPool.aggKappa_apply]
  have hexp : (P.kappaOracle * ((1 - p) * P.sellRateAt i - (s + 0)) +
      P.kappaComp * ((1 - p) * P.sellRateAt i - Q.sellRateAt j)) * P.sellDeltaAt i =
      ((P.kappaOracle + P.kappaComp) * P.sellRateAt i - P.kappaOracle * s -
        P.kappaComp * Q.sellRateAt j) * P.sellDeltaAt i +
      (-(P.kappaOracle + P.kappaComp) * (P.sellRateAt i * P.sellDeltaAt i) * p) := by ring
  rw [hexp, Real.exp_add]; ring

/-- Optimal feedback buy fee
`(1 - P.aggKappa * dv) / (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i)`. -/
@[expose] def optBuyFee (P : DexPool) (i : P.NodeIdx) (dv : ℝ) : ℝ :=
  (1 - P.aggKappa * dv) / (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i)
theorem optBuyFee_def : optBuyFee = fun (P : DexPool) (i : P.NodeIdx) (dv : ℝ) ↦
    (1 - P.aggKappa * dv) / (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i) := rfl
@[simp, grind =] theorem optBuyFee_apply (P : DexPool) (i : P.NodeIdx) (dv : ℝ) :
    optBuyFee P i dv = (1 - P.aggKappa * dv) / (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i) :=
  rfl

/-- Optimal feedback sell fee
`(1 - P.aggKappa * dv) / (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i)`. -/
@[expose] def optSellFee (P : DexPool) (i : P.NodeIdx) (dv : ℝ) : ℝ :=
  (1 - P.aggKappa * dv) / (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i)
theorem optSellFee_def : optSellFee = fun (P : DexPool) (i : P.NodeIdx) (dv : ℝ) ↦
    (1 - P.aggKappa * dv) / (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i) := rfl
@[simp, grind =] theorem optSellFee_apply (P : DexPool) (i : P.NodeIdx) (dv : ℝ) :
    optSellFee P i dv =
      (1 - P.aggKappa * dv) / (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i) := rfl

/-- Exact evaluation of the buy Hamiltonian supremum over `m : ℝ` at an active buy node. -/
theorem duopoly_buySup_eq (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    {i : P.NodeIdx} (hi : 0 < i.val) (j : Q.NodeIdx) (dv : ℝ) :
    (⨆ m : ℝ, controlledBuyIntensity P Q s 0 m i j *
      (dv + m * P.buyRateAt i * P.buyDeltaAt i)) =
      (P.lamBuy / P.aggKappa) * Real.exp ((P.kappaOracle * s + P.kappaComp * Q.buyRateAt j -
        P.aggKappa * P.buyRateAt i) * P.buyDeltaAt i + P.aggKappa * dv - 1) := by
  simp_rw [controlledBuyObj_eq_expTiltObj P Q s hi j dv]
  rw [Real.iSup_expTiltObj (mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le)
    P.aggKappa_pos (mul_pos (P.buyRateAt_pos hi) (P.buyDeltaAt_pos hi)).ne' dv,
    mul_div_right_comm, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Exact evaluation of the sell Hamiltonian supremum over `p : ℝ` at an active sell node. -/
theorem duopoly_sellSup_eq (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    {i : P.NodeIdx} (hi : i.val < 2 * P.reserveGrid.halfLen) (j : Q.NodeIdx) (dv : ℝ) :
    (⨆ p : ℝ, controlledSellIntensity P Q s 0 p i j *
      (dv + p * P.sellRateAt i * P.sellDeltaAt i)) =
      (P.lamSell / P.aggKappa) * Real.exp ((P.aggKappa * P.sellRateAt i - P.kappaOracle * s -
        P.kappaComp * Q.sellRateAt j) * P.sellDeltaAt i + P.aggKappa * dv - 1) := by
  simp_rw [controlledSellObj_eq_expTiltObj P Q s hi j dv]
  rw [Real.iSup_expTiltObj (mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le)
    P.aggKappa_pos (mul_pos (P.sellRateAt_pos hi) (P.sellDeltaAt_pos hi)).ne' dv,
    mul_div_right_comm, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Global upper bound for the buy Hamiltonian objective over all `m : ℝ` when `0 < i.val`. -/
theorem duopoly_buyObj_le (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    {i : P.NodeIdx} (hi : 0 < i.val) (j : Q.NodeIdx) (dv m : ℝ) :
    controlledBuyIntensity P Q s 0 m i j * (dv + m * P.buyRateAt i * P.buyDeltaAt i) ≤
      ⨆ m' : ℝ, controlledBuyIntensity P Q s 0 m' i j *
        (dv + m' * P.buyRateAt i * P.buyDeltaAt i) := by
  simp_rw [controlledBuyObj_eq_expTiltObj P Q s hi j dv]
  have hC : 0 ≤ P.lamBuy * Real.exp ((P.kappaOracle * s + P.kappaComp * Q.buyRateAt j -
      P.aggKappa * P.buyRateAt i) * P.buyDeltaAt i) :=
    mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le
  rw [Real.iSup_expTiltObj hC P.aggKappa_pos
    (mul_pos (P.buyRateAt_pos hi) (P.buyDeltaAt_pos hi)).ne' dv]
  exact Real.expTiltObj_le hC P.aggKappa_pos (P.buyRateAt i * P.buyDeltaAt i) dv m

/-- Global upper bound for the sell Hamiltonian objective over all `p : ℝ`. -/
theorem duopoly_sellObj_le (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    {i : P.NodeIdx} (hi : i.val < 2 * P.reserveGrid.halfLen) (j : Q.NodeIdx) (dv p : ℝ) :
    controlledSellIntensity P Q s 0 p i j * (dv + p * P.sellRateAt i * P.sellDeltaAt i) ≤
      ⨆ p' : ℝ, controlledSellIntensity P Q s 0 p' i j *
        (dv + p' * P.sellRateAt i * P.sellDeltaAt i) := by
  simp_rw [controlledSellObj_eq_expTiltObj P Q s hi j dv]
  have hC : 0 ≤ P.lamSell * Real.exp ((P.aggKappa * P.sellRateAt i - P.kappaOracle * s -
      P.kappaComp * Q.sellRateAt j) * P.sellDeltaAt i) :=
    mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le
  rw [Real.iSup_expTiltObj hC P.aggKappa_pos
    (mul_pos (P.sellRateAt_pos hi) (P.sellDeltaAt_pos hi)).ne' dv]
  exact Real.expTiltObj_le hC P.aggKappa_pos (P.sellRateAt i * P.sellDeltaAt i) dv p

/-- Unique maximizer characterization for the buy Hamiltonian when `0 < i.val`. -/
theorem duopoly_buyOpt_iff (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    {i : P.NodeIdx} (hi : 0 < i.val) (j : Q.NodeIdx) (dv m : ℝ) :
    controlledBuyIntensity P Q s 0 m i j * (dv + m * P.buyRateAt i * P.buyDeltaAt i) =
      (⨆ m' : ℝ, controlledBuyIntensity P Q s 0 m' i j *
        (dv + m' * P.buyRateAt i * P.buyDeltaAt i)) ↔ m = optBuyFee P i dv := by
  simp_rw [controlledBuyObj_eq_expTiltObj P Q s hi j dv]
  have hC : 0 < P.lamBuy * Real.exp ((P.kappaOracle * s + P.kappaComp * Q.buyRateAt j -
      P.aggKappa * P.buyRateAt i) * P.buyDeltaAt i) :=
    mul_pos IsCompetitivePool.lamBuy_pos (Real.exp_pos _)
  have hscale := (mul_pos (P.buyRateAt_pos hi) (P.buyDeltaAt_pos hi)).ne'
  rw [Real.iSup_expTiltObj hC.le P.aggKappa_pos hscale dv,
    Real.expTiltObj_eq_iff hC P.aggKappa_pos hscale dv m, Real.expTiltOpt_apply, optBuyFee_apply,
    mul_assoc]

/-- Unique maximizer characterization for the sell Hamiltonian. -/
theorem duopoly_sellOpt_iff (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    {i : P.NodeIdx} (hi : i.val < 2 * P.reserveGrid.halfLen) (j : Q.NodeIdx) (dv p : ℝ) :
    controlledSellIntensity P Q s 0 p i j * (dv + p * P.sellRateAt i * P.sellDeltaAt i) =
      (⨆ p' : ℝ, controlledSellIntensity P Q s 0 p' i j *
        (dv + p' * P.sellRateAt i * P.sellDeltaAt i)) ↔ p = optSellFee P i dv := by
  simp_rw [controlledSellObj_eq_expTiltObj P Q s hi j dv]
  have hC : 0 < P.lamSell * Real.exp ((P.aggKappa * P.sellRateAt i - P.kappaOracle * s -
      P.kappaComp * Q.sellRateAt j) * P.sellDeltaAt i) :=
    mul_pos IsCompetitivePool.lamSell_pos (Real.exp_pos _)
  have hscale := (mul_pos (P.sellRateAt_pos hi) (P.sellDeltaAt_pos hi)).ne'
  rw [Real.iSup_expTiltObj hC.le P.aggKappa_pos hscale dv,
    Real.expTiltObj_eq_iff hC P.aggKappa_pos hscale dv p, Real.expTiltOpt_apply, optSellFee_apply,
    mul_assoc]

end HamiltonianOptimization

/-! ### 2. Coupled and Approximated Decoupled HJB PDE Reductions -/

section HJBReductions

private lemma controlledBuyIntensity_opt_eq (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    {i : P.NodeIdx} (hi : 0 < i.val) (j : Q.NodeIdx) (dv : ℝ) :
    controlledBuyIntensity P Q s 0 (optBuyFee P i dv) i j =
      P.lamBuy * Real.exp ((P.kappaOracle * s + P.kappaComp * Q.buyRateAt j) * P.buyDeltaAt i - 1) *
        Real.exp (-P.aggKappa * P.buyRateAt i * P.buyDeltaAt i) * Real.exp (P.aggKappa * dv) := by
  rw [controlledBuyIntensity_apply, ite_eq_left hi, DexPool.feeBuyRateAt_apply, optBuyFee_apply]
  have hk := P.aggKappa_pos.ne'; have hr := (P.buyRateAt_pos hi).ne'
  have hd := (P.buyDeltaAt_pos hi).ne'
  have hexp : (P.kappaOracle * ((s - 0) - (1 + (1 - P.aggKappa * dv) /
      (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i)) * P.buyRateAt i) +
      P.kappaComp * (Q.buyRateAt j - (1 + (1 - P.aggKappa * dv) /
      (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i)) * P.buyRateAt i)) * P.buyDeltaAt i =
      ((P.kappaOracle * s + P.kappaComp * Q.buyRateAt j) * P.buyDeltaAt i - 1) +
        (-P.aggKappa * P.buyRateAt i * P.buyDeltaAt i) + (P.aggKappa * dv) := by
    rw [DexPool.aggKappa_apply] at hk ⊢; field_simp; ring
  rw [hexp, Real.exp_add, Real.exp_add]; ring

private lemma controlledSellIntensity_opt_eq (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    {i : P.NodeIdx} (hi : i.val < 2 * P.reserveGrid.halfLen) (j : Q.NodeIdx) (dv : ℝ) :
    controlledSellIntensity P Q s 0 (optSellFee P i dv) i j =
      P.lamSell * Real.exp (-(P.kappaOracle * s + P.kappaComp * Q.sellRateAt j) *
        P.sellDeltaAt i - 1) *
        Real.exp (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i) * Real.exp (P.aggKappa * dv) := by
  rw [controlledSellIntensity_apply, ite_eq_left hi, DexPool.feeSellRateAt_apply, optSellFee_apply]
  have hk := P.aggKappa_pos.ne'; have hr := (P.sellRateAt_pos hi).ne'
  have hd := (P.sellDeltaAt_pos hi).ne'
  have hexp : (P.kappaOracle * ((1 - (1 - P.aggKappa * dv) /
      (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i)) * P.sellRateAt i - (s + 0)) +
      P.kappaComp * ((1 - (1 - P.aggKappa * dv) /
      (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i)) * P.sellRateAt i - Q.sellRateAt j)) *
      P.sellDeltaAt i =
      (-(P.kappaOracle * s + P.kappaComp * Q.sellRateAt j) * P.sellDeltaAt i - 1) +
        (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i) + (P.aggKappa * dv) := by
    rw [DexPool.aggKappa_apply] at hk ⊢; field_simp; ring
  rw [hexp, Real.exp_add, Real.exp_add]; ring

/-- Coupled duopoly HJB residual for player `A`. -/
@[expose] def duopolyCoupledHJBResidualA (M : DuopolyMarket) (dv_dt d2v_ds2 : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s mB pB : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  dv_dt + (M.oracleVol ^ 2 / 2) * d2v_ds2 +
  (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity M.poolA M.poolB s 0 m i j *
    (v (M.poolA.buyNextIdx i) j - v i j + m * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i)
  else 0) + (if 0 < j.val then controlledBuyIntensity M.poolB M.poolA s 0 mB j i *
    (v i (M.poolB.buyNextIdx j) - v i j) else 0) +
  (if i.val < 2 * M.poolA.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity M.poolA
    M.poolB s 0 p i j * (v (M.poolA.sellNextIdx i) j - v i j + p * M.poolA.sellRateAt i *
    M.poolA.sellDeltaAt i) else 0) +
  (if j.val < 2 * M.poolB.reserveGrid.halfLen then controlledSellIntensity M.poolB M.poolA s 0
    pB j i * (v i (M.poolB.sellNextIdx j) - v i j) else 0)
theorem duopolyCoupledHJBResidualA_def : duopolyCoupledHJBResidualA = fun (M : DuopolyMarket)
    (dv_dt d2v_ds2 : ℝ) (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s mB pB : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ dv_dt + (M.oracleVol ^ 2 / 2) * d2v_ds2 +
    (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity M.poolA M.poolB s 0 m i j *
      (v (M.poolA.buyNextIdx i) j - v i j + m * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i)
    else 0) + (if 0 < j.val then controlledBuyIntensity M.poolB M.poolA s 0 mB j i *
      (v i (M.poolB.buyNextIdx j) - v i j) else 0) +
    (if i.val < 2 * M.poolA.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity M.poolA
      M.poolB s 0 p i j * (v (M.poolA.sellNextIdx i) j - v i j + p * M.poolA.sellRateAt i *
      M.poolA.sellDeltaAt i) else 0) +
    (if j.val < 2 * M.poolB.reserveGrid.halfLen then controlledSellIntensity M.poolB M.poolA s 0
      pB j i * (v i (M.poolB.sellNextIdx j) - v i j) else 0) := rfl
@[simp, grind =] theorem duopolyCoupledHJBResidualA_apply (M : DuopolyMarket) (dv_dt d2v_ds2 : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s mB pB : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyCoupledHJBResidualA M dv_dt d2v_ds2 v s mB pB i j =
      dv_dt + (M.oracleVol ^ 2 / 2) * d2v_ds2 +
      (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity M.poolA M.poolB s 0 m i j *
        (v (M.poolA.buyNextIdx i) j - v i j + m * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i)
      else 0) + (if 0 < j.val then controlledBuyIntensity M.poolB M.poolA s 0 mB j i *
        (v i (M.poolB.buyNextIdx j) - v i j) else 0) +
      (if i.val < 2 * M.poolA.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity M.poolA
        M.poolB s 0 p i j * (v (M.poolA.sellNextIdx i) j - v i j + p * M.poolA.sellRateAt i *
        M.poolA.sellDeltaAt i) else 0) +
      (if j.val < 2 * M.poolB.reserveGrid.halfLen then controlledSellIntensity M.poolB M.poolA s 0
        pB j i * (v i (M.poolB.sellNextIdx j) - v i j) else 0) := rfl

/-- Coupled duopoly HJB residual for player `B`. -/
@[expose] def duopolyCoupledHJBResidualB (M : DuopolyMarket) (dv_dt d2v_ds2 : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s mA pA : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  dv_dt + (M.oracleVol ^ 2 / 2) * d2v_ds2 +
  (if 0 < j.val then ⨆ m : ℝ, controlledBuyIntensity M.poolB M.poolA s 0 m j i *
    (v i (M.poolB.buyNextIdx j) - v i j + m * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j)
  else 0) + (if 0 < i.val then controlledBuyIntensity M.poolA M.poolB s 0 mA i j *
    (v (M.poolA.buyNextIdx i) j - v i j) else 0) +
  (if j.val < 2 * M.poolB.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity M.poolB
    M.poolA s 0 p j i * (v i (M.poolB.sellNextIdx j) - v i j + p * M.poolB.sellRateAt j *
    M.poolB.sellDeltaAt j) else 0) +
  (if i.val < 2 * M.poolA.reserveGrid.halfLen then controlledSellIntensity M.poolA M.poolB s 0
    pA i j * (v (M.poolA.sellNextIdx i) j - v i j) else 0)
theorem duopolyCoupledHJBResidualB_def : duopolyCoupledHJBResidualB = fun (M : DuopolyMarket)
    (dv_dt d2v_ds2 : ℝ) (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s mA pA : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ dv_dt + (M.oracleVol ^ 2 / 2) * d2v_ds2 +
    (if 0 < j.val then ⨆ m : ℝ, controlledBuyIntensity M.poolB M.poolA s 0 m j i *
      (v i (M.poolB.buyNextIdx j) - v i j + m * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j)
    else 0) + (if 0 < i.val then controlledBuyIntensity M.poolA M.poolB s 0 mA i j *
      (v (M.poolA.buyNextIdx i) j - v i j) else 0) +
    (if j.val < 2 * M.poolB.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity M.poolB
      M.poolA s 0 p j i * (v i (M.poolB.sellNextIdx j) - v i j + p * M.poolB.sellRateAt j *
      M.poolB.sellDeltaAt j) else 0) +
    (if i.val < 2 * M.poolA.reserveGrid.halfLen then controlledSellIntensity M.poolA M.poolB s 0
      pA i j * (v (M.poolA.sellNextIdx i) j - v i j) else 0) := rfl
@[simp, grind =] theorem duopolyCoupledHJBResidualB_apply (M : DuopolyMarket) (dv_dt d2v_ds2 : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s mA pA : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyCoupledHJBResidualB M dv_dt d2v_ds2 v s mA pA i j =
      dv_dt + (M.oracleVol ^ 2 / 2) * d2v_ds2 +
      (if 0 < j.val then ⨆ m : ℝ, controlledBuyIntensity M.poolB M.poolA s 0 m j i *
        (v i (M.poolB.buyNextIdx j) - v i j + m * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j)
      else 0) + (if 0 < i.val then controlledBuyIntensity M.poolA M.poolB s 0 mA i j *
        (v (M.poolA.buyNextIdx i) j - v i j) else 0) +
      (if j.val < 2 * M.poolB.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity M.poolB
        M.poolA s 0 p j i * (v i (M.poolB.sellNextIdx j) - v i j + p * M.poolB.sellRateAt j *
        M.poolB.sellDeltaAt j) else 0) +
      (if i.val < 2 * M.poolA.reserveGrid.halfLen then controlledSellIntensity M.poolA M.poolB s 0
        pA i j * (v (M.poolA.sellNextIdx i) j - v i j) else 0) := rfl

/-- Reduction of player `A`'s coupled duopoly HJB residual upon substituting both players'
optimal feedback controls. -/
theorem duopoly_coupledHJB_reduced_eqA (M : DuopolyMarket) [IsDuopolyMarket M]
    (dv_dt d2v_ds2 : ℝ) (vA vB : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ)
    (s : ℝ) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    let mB := optBuyFee M.poolB j (vB i (M.poolB.buyNextIdx j) - vB i j)
    let pB := optSellFee M.poolB j (vB i (M.poolB.sellNextIdx j) - vB i j)
    duopolyCoupledHJBResidualA M dv_dt d2v_ds2 vA s mB pB i j =
      dv_dt + (M.oracleVol ^ 2 / 2) * d2v_ds2 +
      (if 0 < i.val then (M.poolA.lamBuy / M.poolA.aggKappa) *
        Real.exp ((M.poolA.kappaOracle * s + M.poolA.kappaComp * M.poolB.buyRateAt j -
          M.poolA.aggKappa * M.poolA.buyRateAt i) * M.poolA.buyDeltaAt i +
          M.poolA.aggKappa * (vA (M.poolA.buyNextIdx i) j - vA i j) - 1) else 0) +
      (if 0 < j.val then M.poolB.lamBuy *
        Real.exp ((M.poolB.kappaOracle * s + M.poolB.kappaComp * M.poolA.buyRateAt i) *
          M.poolB.buyDeltaAt j - 1) *
        Real.exp (-M.poolB.aggKappa * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j) *
        Real.exp (M.poolB.aggKappa * (vB i (M.poolB.buyNextIdx j) - vB i j)) *
        (vA i (M.poolB.buyNextIdx j) - vA i j) else 0) +
      (if i.val < 2 * M.poolA.reserveGrid.halfLen then (M.poolA.lamSell / M.poolA.aggKappa) *
        Real.exp ((M.poolA.aggKappa * M.poolA.sellRateAt i - M.poolA.kappaOracle * s -
          M.poolA.kappaComp * M.poolB.sellRateAt j) * M.poolA.sellDeltaAt i +
          M.poolA.aggKappa * (vA (M.poolA.sellNextIdx i) j - vA i j) - 1) else 0) +
      (if j.val < 2 * M.poolB.reserveGrid.halfLen then M.poolB.lamSell *
        Real.exp (-(M.poolB.kappaOracle * s + M.poolB.kappaComp * M.poolA.sellRateAt i) *
          M.poolB.sellDeltaAt j - 1) *
        Real.exp (M.poolB.aggKappa * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) *
        Real.exp (M.poolB.aggKappa * (vB i (M.poolB.sellNextIdx j) - vB i j)) *
        (vA i (M.poolB.sellNextIdx j) - vA i j) else 0) := by
  intro mB pB; rw [duopolyCoupledHJBResidualA_apply]; congr 1
  · congr 1
    · congr 1
      · congr 1
        · split_ifs with hi; · exact duopoly_buySup_eq M.poolA M.poolB s hi j _
          · rfl
      · split_ifs with hj; · rw [controlledBuyIntensity_opt_eq M.poolB M.poolA s hj i]
        · rfl
    · split_ifs with hi; · exact duopoly_sellSup_eq M.poolA M.poolB s hi j _
      · rfl
  · split_ifs with hj; · rw [controlledSellIntensity_opt_eq M.poolB M.poolA s hj i]
    · rfl

/-- Reduction of player `B`'s coupled duopoly HJB residual upon substituting both players'
optimal feedback controls. -/
theorem duopoly_coupledHJB_reduced_eqB (M : DuopolyMarket) [IsDuopolyMarket M]
    (dv_dt d2v_ds2 : ℝ) (vA vB : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ)
    (s : ℝ) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    let mA := optBuyFee M.poolA i (vA (M.poolA.buyNextIdx i) j - vA i j)
    let pA := optSellFee M.poolA i (vA (M.poolA.sellNextIdx i) j - vA i j)
    duopolyCoupledHJBResidualB M dv_dt d2v_ds2 vB s mA pA i j =
      dv_dt + (M.oracleVol ^ 2 / 2) * d2v_ds2 +
      (if 0 < j.val then (M.poolB.lamBuy / M.poolB.aggKappa) *
        Real.exp ((M.poolB.kappaOracle * s + M.poolB.kappaComp * M.poolA.buyRateAt i -
          M.poolB.aggKappa * M.poolB.buyRateAt j) * M.poolB.buyDeltaAt j +
          M.poolB.aggKappa * (vB i (M.poolB.buyNextIdx j) - vB i j) - 1) else 0) +
      (if 0 < i.val then M.poolA.lamBuy *
        Real.exp ((M.poolA.kappaOracle * s + M.poolA.kappaComp * M.poolB.buyRateAt j) *
          M.poolA.buyDeltaAt i - 1) *
        Real.exp (-M.poolA.aggKappa * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i) *
        Real.exp (M.poolA.aggKappa * (vA (M.poolA.buyNextIdx i) j - vA i j)) *
        (vB (M.poolA.buyNextIdx i) j - vB i j) else 0) +
      (if j.val < 2 * M.poolB.reserveGrid.halfLen then (M.poolB.lamSell / M.poolB.aggKappa) *
        Real.exp ((M.poolB.aggKappa * M.poolB.sellRateAt j - M.poolB.kappaOracle * s -
          M.poolB.kappaComp * M.poolA.sellRateAt i) * M.poolB.sellDeltaAt j +
          M.poolB.aggKappa * (vB i (M.poolB.sellNextIdx j) - vB i j) - 1) else 0) +
      (if i.val < 2 * M.poolA.reserveGrid.halfLen then M.poolA.lamSell *
        Real.exp (-(M.poolA.kappaOracle * s + M.poolA.kappaComp * M.poolB.sellRateAt j) *
          M.poolA.sellDeltaAt i - 1) *
        Real.exp (M.poolA.aggKappa * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) *
        Real.exp (M.poolA.aggKappa * (vA (M.poolA.sellNextIdx i) j - vA i j)) *
        (vB (M.poolA.sellNextIdx i) j - vB i j) else 0) := by
  intro mA pA; rw [duopolyCoupledHJBResidualB_apply]; congr 1
  · congr 1
    · congr 1
      · congr 1
        · split_ifs with hj; · exact duopoly_buySup_eq M.poolB M.poolA s hj i _
          · rfl
      · split_ifs with hi; · rw [controlledBuyIntensity_opt_eq M.poolA M.poolB s hi j]
        · rfl
    · split_ifs with hj; · exact duopoly_sellSup_eq M.poolB M.poolA s hj i _
      · rfl
  · split_ifs with hi; · rw [controlledSellIntensity_opt_eq M.poolA M.poolB s hi j]
    · rfl

/-- Approximated decoupled duopoly HJB residual for player `A`. -/
@[expose] def duopolyApproxHJBResidualA (M : DuopolyMarket) (dv_dt : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  dv_dt +
  (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity M.poolA M.poolB s 0 m i j *
    (v (M.poolA.buyNextIdx i) j - v i j + m * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i)
  else 0) + (if i.val < 2 * M.poolA.reserveGrid.halfLen then ⨆ p : ℝ,
    controlledSellIntensity M.poolA M.poolB s 0 p i j * (v (M.poolA.sellNextIdx i) j - v i j +
      p * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) else 0)
theorem duopolyApproxHJBResidualA_def : duopolyApproxHJBResidualA = fun (M : DuopolyMarket)
    (dv_dt : ℝ) (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ dv_dt +
    (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity M.poolA M.poolB s 0 m i j *
      (v (M.poolA.buyNextIdx i) j - v i j + m * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i)
    else 0) + (if i.val < 2 * M.poolA.reserveGrid.halfLen then ⨆ p : ℝ,
      controlledSellIntensity M.poolA M.poolB s 0 p i j * (v (M.poolA.sellNextIdx i) j - v i j +
        p * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) else 0) := rfl
@[simp, grind =] theorem duopolyApproxHJBResidualA_apply (M : DuopolyMarket) (dv_dt : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyApproxHJBResidualA M dv_dt v s i j = dv_dt +
      (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity M.poolA M.poolB s 0 m i j *
        (v (M.poolA.buyNextIdx i) j - v i j + m * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i)
      else 0) + (if i.val < 2 * M.poolA.reserveGrid.halfLen then ⨆ p : ℝ,
        controlledSellIntensity M.poolA M.poolB s 0 p i j * (v (M.poolA.sellNextIdx i) j - v i j +
          p * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) else 0) := rfl

/-- Approximated decoupled duopoly HJB residual for player `B`. -/
@[expose] def duopolyApproxHJBResidualB (M : DuopolyMarket) (dv_dt : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  dv_dt +
  (if 0 < j.val then ⨆ m : ℝ, controlledBuyIntensity M.poolB M.poolA s 0 m j i *
    (v i (M.poolB.buyNextIdx j) - v i j + m * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j)
  else 0) + (if j.val < 2 * M.poolB.reserveGrid.halfLen then ⨆ p : ℝ,
    controlledSellIntensity M.poolB M.poolA s 0 p j i * (v i (M.poolB.sellNextIdx j) - v i j +
      p * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) else 0)
theorem duopolyApproxHJBResidualB_def : duopolyApproxHJBResidualB = fun (M : DuopolyMarket)
    (dv_dt : ℝ) (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ dv_dt +
    (if 0 < j.val then ⨆ m : ℝ, controlledBuyIntensity M.poolB M.poolA s 0 m j i *
      (v i (M.poolB.buyNextIdx j) - v i j + m * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j)
    else 0) + (if j.val < 2 * M.poolB.reserveGrid.halfLen then ⨆ p : ℝ,
      controlledSellIntensity M.poolB M.poolA s 0 p j i * (v i (M.poolB.sellNextIdx j) - v i j +
        p * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) else 0) := rfl
@[simp, grind =] theorem duopolyApproxHJBResidualB_apply (M : DuopolyMarket) (dv_dt : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyApproxHJBResidualB M dv_dt v s i j = dv_dt +
      (if 0 < j.val then ⨆ m : ℝ, controlledBuyIntensity M.poolB M.poolA s 0 m j i *
        (v i (M.poolB.buyNextIdx j) - v i j + m * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j)
      else 0) + (if j.val < 2 * M.poolB.reserveGrid.halfLen then ⨆ p : ℝ,
        controlledSellIntensity M.poolB M.poolA s 0 p j i * (v i (M.poolB.sellNextIdx j) - v i j +
          p * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) else 0) := rfl

/-- Reduction of the approximated decoupled duopoly HJB residual `duopolyApproxHJBResidualA`. -/
theorem duopoly_approxHJB_reduced_eqA (M : DuopolyMarket) [IsDuopolyMarket M]
    (dv_dt : ℝ) (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ)
    (s : ℝ) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyApproxHJBResidualA M dv_dt v s i j = dv_dt +
      (if 0 < i.val then (M.poolA.lamBuy / M.poolA.aggKappa) *
        Real.exp ((M.poolA.kappaOracle * s + M.poolA.kappaComp * M.poolB.buyRateAt j -
          M.poolA.aggKappa * M.poolA.buyRateAt i) * M.poolA.buyDeltaAt i +
          M.poolA.aggKappa * (v (M.poolA.buyNextIdx i) j - v i j) - 1) else 0) +
      (if i.val < 2 * M.poolA.reserveGrid.halfLen then (M.poolA.lamSell / M.poolA.aggKappa) *
        Real.exp ((M.poolA.aggKappa * M.poolA.sellRateAt i - M.poolA.kappaOracle * s -
          M.poolA.kappaComp * M.poolB.sellRateAt j) * M.poolA.sellDeltaAt i +
          M.poolA.aggKappa * (v (M.poolA.sellNextIdx i) j - v i j) - 1) else 0) := by
  rw [duopolyApproxHJBResidualA_apply]; congr 1
  · congr 1; split_ifs with hi; · exact duopoly_buySup_eq M.poolA M.poolB s hi j _
    · rfl
  · split_ifs with hi; · exact duopoly_sellSup_eq M.poolA M.poolB s hi j _
    · rfl

/-- Reduction of the approximated decoupled duopoly HJB residual `duopolyApproxHJBResidualB`. -/
theorem duopoly_approxHJB_reduced_eqB (M : DuopolyMarket) [IsDuopolyMarket M]
    (dv_dt : ℝ) (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ)
    (s : ℝ) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyApproxHJBResidualB M dv_dt v s i j = dv_dt +
      (if 0 < j.val then (M.poolB.lamBuy / M.poolB.aggKappa) *
        Real.exp ((M.poolB.kappaOracle * s + M.poolB.kappaComp * M.poolA.buyRateAt i -
          M.poolB.aggKappa * M.poolB.buyRateAt j) * M.poolB.buyDeltaAt j +
          M.poolB.aggKappa * (v i (M.poolB.buyNextIdx j) - v i j) - 1) else 0) +
      (if j.val < 2 * M.poolB.reserveGrid.halfLen then (M.poolB.lamSell / M.poolB.aggKappa) *
        Real.exp ((M.poolB.aggKappa * M.poolB.sellRateAt j - M.poolB.kappaOracle * s -
          M.poolB.kappaComp * M.poolA.sellRateAt i) * M.poolB.sellDeltaAt j +
          M.poolB.aggKappa * (v i (M.poolB.sellNextIdx j) - v i j) - 1) else 0) := by
  rw [duopolyApproxHJBResidualB_apply]; congr 1
  · congr 1; split_ifs with hj; · exact duopoly_buySup_eq M.poolB M.poolA s hj i _
    · rfl
  · split_ifs with hj; · exact duopoly_sellSup_eq M.poolB M.poolA s hj i _
    · rfl

/-- When `d2v_ds2 = 0` and competitor-inventory differences vanish, player `A`'s coupled HJB
residual collapses to `duopolyApproxHJBResidualA`. -/
theorem duopoly_coupledHJB_eq_approxHJB_of_invariantA (M : DuopolyMarket) (dv_dt : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s mB pB : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (hbuy : v i (M.poolB.buyNextIdx j) = v i j)
    (hsell : v i (M.poolB.sellNextIdx j) = v i j) :
    duopolyCoupledHJBResidualA M dv_dt 0 v s mB pB i j =
      duopolyApproxHJBResidualA M dv_dt v s i j := by
  rw [duopolyCoupledHJBResidualA_apply, duopolyApproxHJBResidualA_apply, hbuy, hsell]; simp

/-- When `d2v_ds2 = 0` and competitor-inventory differences vanish, player `B`'s coupled HJB
residual collapses to `duopolyApproxHJBResidualB`. -/
theorem duopoly_coupledHJB_eq_approxHJB_of_invariantB (M : DuopolyMarket) (dv_dt : ℝ)
    (v : M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ) (s mA pA : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (hbuy : v (M.poolA.buyNextIdx i) j = v i j)
    (hsell : v (M.poolA.sellNextIdx i) j = v i j) :
    duopolyCoupledHJBResidualB M dv_dt 0 v s mA pA i j =
      duopolyApproxHJBResidualB M dv_dt v s i j := by
  rw [duopolyCoupledHJBResidualB_apply, duopolyApproxHJBResidualB_apply, hbuy, hsell]; simp

end HJBReductions

/-! ### 3. Cole--Hopf Generators, Weights, Value Functions, and Optimal Feedback Fees -/

section ColeHopfDefinitions

/-- Superdiagonal rate vector for the decoupled Cole--Hopf generator of player `A`. -/
@[expose] def approxGenUpA (M : DuopolyMarket) (s : ℝ) (j : M.poolB.NodeIdx) :
    Fin (2 * M.poolA.reserveGrid.halfLen) → ℝ := fun r ↦
  M.poolA.lamSell * Real.exp ((M.poolA.aggKappa * M.poolA.sellRateAt r.castSucc -
    M.poolA.kappaOracle * s - M.poolA.kappaComp * M.poolB.sellRateAt j) *
    M.poolA.sellDeltaAt r.castSucc - 1)
theorem approxGenUpA_def : approxGenUpA = fun (M : DuopolyMarket) (s : ℝ) (j : M.poolB.NodeIdx)
    (r : Fin (2 * M.poolA.reserveGrid.halfLen)) ↦ M.poolA.lamSell * Real.exp ((M.poolA.aggKappa *
      M.poolA.sellRateAt r.castSucc - M.poolA.kappaOracle * s -
      M.poolA.kappaComp * M.poolB.sellRateAt j) * M.poolA.sellDeltaAt r.castSucc - 1) := rfl
@[simp, grind =] theorem approxGenUpA_apply (M : DuopolyMarket) (s : ℝ) (j : M.poolB.NodeIdx)
    (r : Fin (2 * M.poolA.reserveGrid.halfLen)) :
    approxGenUpA M s j r = M.poolA.lamSell * Real.exp ((M.poolA.aggKappa *
      M.poolA.sellRateAt r.castSucc - M.poolA.kappaOracle * s -
      M.poolA.kappaComp * M.poolB.sellRateAt j) * M.poolA.sellDeltaAt r.castSucc - 1) := rfl

/-- Subdiagonal rate vector for the decoupled Cole--Hopf generator of player `A`. -/
@[expose] def approxGenDnA (M : DuopolyMarket) (s : ℝ) (j : M.poolB.NodeIdx) :
    Fin (2 * M.poolA.reserveGrid.halfLen) → ℝ := fun r ↦
  M.poolA.lamBuy * Real.exp ((M.poolA.kappaOracle * s + M.poolA.kappaComp * M.poolB.buyRateAt j -
    M.poolA.aggKappa * M.poolA.buyRateAt r.succ) * M.poolA.buyDeltaAt r.succ - 1)
theorem approxGenDnA_def : approxGenDnA = fun (M : DuopolyMarket) (s : ℝ) (j : M.poolB.NodeIdx)
    (r : Fin (2 * M.poolA.reserveGrid.halfLen)) ↦ M.poolA.lamBuy * Real.exp ((M.poolA.kappaOracle *
      s + M.poolA.kappaComp * M.poolB.buyRateAt j - M.poolA.aggKappa * M.poolA.buyRateAt r.succ) *
      M.poolA.buyDeltaAt r.succ - 1) := rfl
@[simp, grind =] theorem approxGenDnA_apply (M : DuopolyMarket) (s : ℝ) (j : M.poolB.NodeIdx)
    (r : Fin (2 * M.poolA.reserveGrid.halfLen)) :
    approxGenDnA M s j r = M.poolA.lamBuy * Real.exp ((M.poolA.kappaOracle * s +
      M.poolA.kappaComp * M.poolB.buyRateAt j - M.poolA.aggKappa * M.poolA.buyRateAt r.succ) *
      M.poolA.buyDeltaAt r.succ - 1) := rfl

/-- Superdiagonal rate vector for the decoupled Cole--Hopf generator of player `B`. -/
@[expose] def approxGenUpB (M : DuopolyMarket) (s : ℝ) (i : M.poolA.NodeIdx) :
    Fin (2 * M.poolB.reserveGrid.halfLen) → ℝ := fun r ↦
  M.poolB.lamSell * Real.exp ((M.poolB.aggKappa * M.poolB.sellRateAt r.castSucc -
    M.poolB.kappaOracle * s - M.poolB.kappaComp * M.poolA.sellRateAt i) *
    M.poolB.sellDeltaAt r.castSucc - 1)
theorem approxGenUpB_def : approxGenUpB = fun (M : DuopolyMarket) (s : ℝ) (i : M.poolA.NodeIdx)
    (r : Fin (2 * M.poolB.reserveGrid.halfLen)) ↦ M.poolB.lamSell * Real.exp ((M.poolB.aggKappa *
      M.poolB.sellRateAt r.castSucc - M.poolB.kappaOracle * s -
      M.poolB.kappaComp * M.poolA.sellRateAt i) * M.poolB.sellDeltaAt r.castSucc - 1) := rfl
@[simp, grind =] theorem approxGenUpB_apply (M : DuopolyMarket) (s : ℝ) (i : M.poolA.NodeIdx)
    (r : Fin (2 * M.poolB.reserveGrid.halfLen)) :
    approxGenUpB M s i r = M.poolB.lamSell * Real.exp ((M.poolB.aggKappa *
      M.poolB.sellRateAt r.castSucc - M.poolB.kappaOracle * s -
      M.poolB.kappaComp * M.poolA.sellRateAt i) * M.poolB.sellDeltaAt r.castSucc - 1) := rfl

/-- Subdiagonal rate vector for the decoupled Cole--Hopf generator of player `B`. -/
@[expose] def approxGenDnB (M : DuopolyMarket) (s : ℝ) (i : M.poolA.NodeIdx) :
    Fin (2 * M.poolB.reserveGrid.halfLen) → ℝ := fun r ↦
  M.poolB.lamBuy * Real.exp ((M.poolB.kappaOracle * s + M.poolB.kappaComp * M.poolA.buyRateAt i -
    M.poolB.aggKappa * M.poolB.buyRateAt r.succ) * M.poolB.buyDeltaAt r.succ - 1)
theorem approxGenDnB_def : approxGenDnB = fun (M : DuopolyMarket) (s : ℝ) (i : M.poolA.NodeIdx)
    (r : Fin (2 * M.poolB.reserveGrid.halfLen)) ↦ M.poolB.lamBuy * Real.exp ((M.poolB.kappaOracle *
      s + M.poolB.kappaComp * M.poolA.buyRateAt i - M.poolB.aggKappa * M.poolB.buyRateAt r.succ) *
      M.poolB.buyDeltaAt r.succ - 1) := rfl
@[simp, grind =] theorem approxGenDnB_apply (M : DuopolyMarket) (s : ℝ) (i : M.poolA.NodeIdx)
    (r : Fin (2 * M.poolB.reserveGrid.halfLen)) :
    approxGenDnB M s i r = M.poolB.lamBuy * Real.exp ((M.poolB.kappaOracle * s +
      M.poolB.kappaComp * M.poolA.buyRateAt i - M.poolB.aggKappa * M.poolB.buyRateAt r.succ) *
      M.poolB.buyDeltaAt r.succ - 1) := rfl

/-- Strict positivity of `approxGenUpA` in any competitive duopoly market. -/
theorem approxGenUpA_pos (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    (j : M.poolB.NodeIdx) (r : Fin (2 * M.poolA.reserveGrid.halfLen)) :
    0 < approxGenUpA M s j r := by
  rw [approxGenUpA_apply]; exact mul_pos IsCompetitivePool.lamSell_pos (Real.exp_pos _)
/-- Strict positivity of `approxGenDnA` in any competitive duopoly market. -/
theorem approxGenDnA_pos (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    (j : M.poolB.NodeIdx) (r : Fin (2 * M.poolA.reserveGrid.halfLen)) :
    0 < approxGenDnA M s j r := by
  rw [approxGenDnA_apply]; exact mul_pos IsCompetitivePool.lamBuy_pos (Real.exp_pos _)
/-- Strict positivity of `approxGenUpB` in any competitive duopoly market. -/
theorem approxGenUpB_pos (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    (i : M.poolA.NodeIdx) (r : Fin (2 * M.poolB.reserveGrid.halfLen)) :
    0 < approxGenUpB M s i r := by
  rw [approxGenUpB_apply]; exact mul_pos IsCompetitivePool.lamSell_pos (Real.exp_pos _)
/-- Strict positivity of `approxGenDnB` in any competitive duopoly market. -/
theorem approxGenDnB_pos (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    (i : M.poolA.NodeIdx) (r : Fin (2 * M.poolB.reserveGrid.halfLen)) :
    0 < approxGenDnB M s i r := by
  rw [approxGenDnB_apply]; exact mul_pos IsCompetitivePool.lamBuy_pos (Real.exp_pos _)

/-- Cole--Hopf matrix-exponential weight `w^a(t, y^{a,i}, y^{b,j})` for player `A`. -/
@[expose] def duopolyApproxWeightA (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  (NormedSpace.exp ((M.horizon - t) •
    Matrix.tridiagGenerator (approxGenUpA M s j) (approxGenDnA M s j)) *ᵥ (fun _ ↦ 1)) i
theorem duopolyApproxWeightA_def : duopolyApproxWeightA = fun (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ (NormedSpace.exp ((M.horizon - t) •
      Matrix.tridiagGenerator (approxGenUpA M s j) (approxGenDnA M s j)) *ᵥ (fun _ ↦ 1)) i := rfl
@[simp, grind =] theorem duopolyApproxWeightA_apply (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyApproxWeightA M s t i j = (NormedSpace.exp ((M.horizon - t) •
      Matrix.tridiagGenerator (approxGenUpA M s j) (approxGenDnA M s j)) *ᵥ (fun _ ↦ 1)) i := rfl

/-- Cole--Hopf matrix-exponential weight `w^b(t, y^{a,i}, y^{b,j})` for player `B`. -/
@[expose] def duopolyApproxWeightB (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  (NormedSpace.exp ((M.horizon - t) •
    Matrix.tridiagGenerator (approxGenUpB M s i) (approxGenDnB M s i)) *ᵥ (fun _ ↦ 1)) j
theorem duopolyApproxWeightB_def : duopolyApproxWeightB = fun (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ (NormedSpace.exp ((M.horizon - t) •
      Matrix.tridiagGenerator (approxGenUpB M s i) (approxGenDnB M s i)) *ᵥ (fun _ ↦ 1)) j := rfl
@[simp, grind =] theorem duopolyApproxWeightB_apply (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyApproxWeightB M s t i j = (NormedSpace.exp ((M.horizon - t) •
      Matrix.tridiagGenerator (approxGenUpB M s i) (approxGenDnB M s i)) *ᵥ (fun _ ↦ 1)) j := rfl

/-- Terminal boundary condition `w^a(T, y^{a,i}, y^{b,j}) = 1` at `t = M.horizon`. -/
theorem duopolyApproxWeightA_horizon (M : DuopolyMarket) (s : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : duopolyApproxWeightA M s M.horizon i j = 1 := by
  rw [duopolyApproxWeightA_apply, Matrix.exp_sub_self_smul_mulVec]

/-- Terminal boundary condition `w^b(T, y^{a,i}, y^{b,j}) = 1` at `t = M.horizon`. -/
theorem duopolyApproxWeightB_horizon (M : DuopolyMarket) (s : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : duopolyApproxWeightB M s M.horizon i j = 1 := by
  rw [duopolyApproxWeightB_apply, Matrix.exp_sub_self_smul_mulVec]

/-- Strict positivity of `duopolyApproxWeightA` for all `t ≤ M.horizon`. -/
theorem duopolyApproxWeightA_pos (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    {t : ℝ} (ht : t ≤ M.horizon) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    0 < duopolyApproxWeightA M s t i j := by
  rw [duopolyApproxWeightA_apply]
  exact Matrix.pos_exp_smul_mulVec_ones_of_nonneg (Matrix.tridiagGenerator_nonneg
    (fun r ↦ (approxGenUpA_pos M s j r).le) (fun r ↦ (approxGenDnA_pos M s j r).le))
    (sub_nonneg.mpr ht) i

/-- Strict positivity of `duopolyApproxWeightB` for all `t ≤ M.horizon`. -/
theorem duopolyApproxWeightB_pos (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    {t : ℝ} (ht : t ≤ M.horizon) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    0 < duopolyApproxWeightB M s t i j := by
  rw [duopolyApproxWeightB_apply]
  exact Matrix.pos_exp_smul_mulVec_ones_of_nonneg (Matrix.tridiagGenerator_nonneg
    (fun r ↦ (approxGenUpB_pos M s i r).le) (fun r ↦ (approxGenDnB_pos M s i r).le))
    (sub_nonneg.mpr ht) j

private lemma one_lt_exp_smul_tridiagGenerator_mulVec_ones {m : ℕ} (hm : 0 < m)
    {α β : Fin m → ℝ} (hα : ∀ r, 0 < α r) (hβ : ∀ r, 0 < β r)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin (m + 1)) :
    1 < (NormedSpace.exp (τ • Matrix.tridiagGenerator α β) *ᵥ (fun _ ↦ 1)) i := by
  let G := Matrix.tridiagGenerator α β
  have hG_nn : ∀ r s', 0 ≤ G r s' :=
    Matrix.tridiagGenerator_nonneg (fun r ↦ (hα r).le) (fun r ↦ (hβ r).le)
  have hsum_pos : 0 < ∑ k : Fin (m + 1), G i k := by
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hipos
    · let r : Fin m := ⟨i.val, by omega⟩
      have hentry : G i r.succ = α r := (congrArg (fun a ↦ G a r.succ)
        (Fin.ext (Fin.val_castSucc r))).symm.trans (Matrix.tridiagGenerator_castSucc_succ α β r)
      exact lt_of_lt_of_le (hα r)
        (hentry ▸ Finset.single_le_sum (fun k _ ↦ hG_nn i k) (Finset.mem_univ r.succ))
    · let r : Fin m := ⟨i.val - 1, by omega⟩
      have hentry : G i r.castSucc = β r := (congrArg (fun a ↦ G a r.castSucc)
        (Fin.ext (Nat.sub_add_cancel hipos))).symm.trans
          (Matrix.tridiagGenerator_succ_castSucc α β r)
      exact lt_of_lt_of_le (hβ r)
        (hentry ▸ Finset.single_le_sum (fun k _ ↦ hG_nn i k) (Finset.mem_univ r.castSucc))
  have hcol_gt (k : Fin (m + 1)) :
      (if i = k then (1 : ℝ) else 0) + τ * G i k ≤ (NormedSpace.exp (τ • G)) i k := by
    have hsum_k := Matrix.exp_series_hasSum_exp_apply (τ • G) i k
    have hsub_le : (∑ n ∈ Finset.range 2, (Nat.factorial n : ℚ)⁻¹ • ((τ • G) ^ n) i k) ≤
        (NormedSpace.exp (τ • G)) i k := by
      rw [← hsum_k.tsum_eq]
      exact hsum_k.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ smul_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg (α := ℚ) n.factorial))
        (Matrix.pow_nonneg_of_nonneg (A := τ • G)
          (fun r s' ↦ mul_nonneg hτ.le (hG_nn r s')) n i k)
    have hfin2 : (∑ n ∈ Finset.range 2, (Nat.factorial n : ℚ)⁻¹ • ((τ • G) ^ n) i k) =
        (if i = k then (1 : ℝ) else 0) + τ * G i k := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Matrix.one_apply,
        Nat.factorial_one, pow_one, Matrix.smul_apply, smul_eq_mul, one_smul]
    rwa [hfin2] at hsub_le
  change 1 < ∑ k : Fin (m + 1), (NormedSpace.exp (τ • G)) i k * 1; simp only [mul_one]
  have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 1)))) fun k _ ↦ hcol_gt k
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
    ← Finset.mul_sum] at hsum_le
  linarith [mul_pos hτ hsum_pos]

/-- Strict inequality `1 < duopolyApproxWeightA M s t i j` for all `t < M.horizon`. -/
theorem one_lt_duopolyApproxWeightA (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    {t : ℝ} (ht : t < M.horizon) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    1 < duopolyApproxWeightA M s t i j := by
  rw [duopolyApproxWeightA_apply]
  exact one_lt_exp_smul_tridiagGenerator_mulVec_ones (Nat.mul_pos (by norm_num)
    IsCompetitivePool.halfLen_pos) (approxGenUpA_pos M s j) (approxGenDnA_pos M s j)
    (sub_pos.mpr ht) i

/-- Strict inequality `1 < duopolyApproxWeightB M s t i j` for all `t < M.horizon`. -/
theorem one_lt_duopolyApproxWeightB (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    {t : ℝ} (ht : t < M.horizon) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    1 < duopolyApproxWeightB M s t i j := by
  rw [duopolyApproxWeightB_apply]
  exact one_lt_exp_smul_tridiagGenerator_mulVec_ones (Nat.mul_pos (by norm_num)
    IsCompetitivePool.halfLen_pos) (approxGenUpB_pos M s i) (approxGenDnB_pos M s i)
    (sub_pos.mpr ht) j

/-- Explicit Cole--Hopf value function `v^a(t, y^{a,i}, y^{b,j}, cashA)` for player `A`. -/
@[expose] def duopolyApproxValueA (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashA : ℝ) : ℝ :=
  Real.coleHopfLogValue M.poolA.aggKappa (duopolyApproxWeightA M s t i j) cashA
theorem duopolyApproxValueA_def : duopolyApproxValueA = fun (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashA : ℝ) ↦
    Real.coleHopfLogValue M.poolA.aggKappa (duopolyApproxWeightA M s t i j) cashA := rfl
@[simp, grind =] theorem duopolyApproxValueA_apply (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashA : ℝ) :
    duopolyApproxValueA M s t i j cashA =
      Real.coleHopfLogValue M.poolA.aggKappa (duopolyApproxWeightA M s t i j) cashA := rfl

/-- Explicit Cole--Hopf value function `v^b(t, y^{a,i}, y^{b,j}, cashB)` for player `B`. -/
@[expose] def duopolyApproxValueB (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashB : ℝ) : ℝ :=
  Real.coleHopfLogValue M.poolB.aggKappa (duopolyApproxWeightB M s t i j) cashB
theorem duopolyApproxValueB_def : duopolyApproxValueB = fun (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashB : ℝ) ↦
    Real.coleHopfLogValue M.poolB.aggKappa (duopolyApproxWeightB M s t i j) cashB := rfl
@[simp, grind =] theorem duopolyApproxValueB_apply (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashB : ℝ) :
    duopolyApproxValueB M s t i j cashB =
      Real.coleHopfLogValue M.poolB.aggKappa (duopolyApproxWeightB M s t i j) cashB := rfl

/-- Additive cash decomposition `v^a(t, i, j, cashA) = cashA + v^a(t, i, j, 0)`. -/
theorem duopolyApproxValueA_cash_add (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashA : ℝ) :
    duopolyApproxValueA M s t i j cashA = cashA + duopolyApproxValueA M s t i j 0 := by
  rw [duopolyApproxValueA_apply, duopolyApproxValueA_apply,
    Real.coleHopfLogValue_apply, Real.coleHopfLogValue_apply, zero_add]

/-- Additive cash decomposition `v^b(t, i, j, cashB) = cashB + v^b(t, i, j, 0)`. -/
theorem duopolyApproxValueB_cash_add (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashB : ℝ) :
    duopolyApproxValueB M s t i j cashB = cashB + duopolyApproxValueB M s t i j 0 := by
  rw [duopolyApproxValueB_apply, duopolyApproxValueB_apply,
    Real.coleHopfLogValue_apply, Real.coleHopfLogValue_apply, zero_add]

/-- Independence of `duopolyApproxValueA` differences from cash level `cashA`. -/
theorem duopolyApproxValueA_sub_cash (M : DuopolyMarket) (s t : ℝ)
    (i₁ i₂ : M.poolA.NodeIdx) (j₁ j₂ : M.poolB.NodeIdx) (cashA : ℝ) :
    duopolyApproxValueA M s t i₁ j₁ cashA - duopolyApproxValueA M s t i₂ j₂ cashA =
      duopolyApproxValueA M s t i₁ j₁ 0 - duopolyApproxValueA M s t i₂ j₂ 0 := by
  rw [duopolyApproxValueA_cash_add M s t i₁ j₁ cashA,
    duopolyApproxValueA_cash_add M s t i₂ j₂ cashA]; ring

/-- Independence of `duopolyApproxValueB` differences from cash level `cashB`. -/
theorem duopolyApproxValueB_sub_cash (M : DuopolyMarket) (s t : ℝ)
    (i₁ i₂ : M.poolA.NodeIdx) (j₁ j₂ : M.poolB.NodeIdx) (cashB : ℝ) :
    duopolyApproxValueB M s t i₁ j₁ cashB - duopolyApproxValueB M s t i₂ j₂ cashB =
      duopolyApproxValueB M s t i₁ j₁ 0 - duopolyApproxValueB M s t i₂ j₂ 0 := by
  rw [duopolyApproxValueB_cash_add M s t i₁ j₁ cashB,
    duopolyApproxValueB_cash_add M s t i₂ j₂ cashB]; ring

/-- Cash-shifted difference identity for player `A`'s Cole--Hopf value function. -/
theorem duopolyApproxValueA_cash_shift_sub (M : DuopolyMarket) (s t : ℝ)
    (i₁ i₂ : M.poolA.NodeIdx) (j₁ j₂ : M.poolB.NodeIdx) (cashA δ : ℝ) :
    duopolyApproxValueA M s t i₁ j₁ (cashA + δ) - duopolyApproxValueA M s t i₂ j₂ cashA =
      duopolyApproxValueA M s t i₁ j₁ cashA - duopolyApproxValueA M s t i₂ j₂ cashA + δ := by
  rw [duopolyApproxValueA_cash_add M s t i₁ j₁ (cashA + δ),
    duopolyApproxValueA_cash_add M s t i₁ j₁ cashA,
    duopolyApproxValueA_cash_add M s t i₂ j₂ cashA]; ring

/-- Cash-shifted difference identity for player `B`'s Cole--Hopf value function. -/
theorem duopolyApproxValueB_cash_shift_sub (M : DuopolyMarket) (s t : ℝ)
    (i₁ i₂ : M.poolA.NodeIdx) (j₁ j₂ : M.poolB.NodeIdx) (cashB δ : ℝ) :
    duopolyApproxValueB M s t i₁ j₁ (cashB + δ) - duopolyApproxValueB M s t i₂ j₂ cashB =
      duopolyApproxValueB M s t i₁ j₁ cashB - duopolyApproxValueB M s t i₂ j₂ cashB + δ := by
  rw [duopolyApproxValueB_cash_add M s t i₁ j₁ (cashB + δ),
    duopolyApproxValueB_cash_add M s t i₁ j₁ cashB,
    duopolyApproxValueB_cash_add M s t i₂ j₂ cashB]; ring

/-- Explicit log-ratio optimal feedback buy fee `m^{a,*}(t, y^{a,i}, y^{b,j})` for player `A`,
independent of cash holdings `cashA`. -/
@[expose] def duopolyOptBuyFeeA (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  (1 + Real.log (duopolyApproxWeightA M s t i j /
    duopolyApproxWeightA M s t (M.poolA.buyNextIdx i) j)) /
    (M.poolA.aggKappa * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i)
theorem duopolyOptBuyFeeA_def : duopolyOptBuyFeeA = fun (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ (1 + Real.log (duopolyApproxWeightA M s t i j /
      duopolyApproxWeightA M s t (M.poolA.buyNextIdx i) j)) /
      (M.poolA.aggKappa * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i) := rfl
@[simp, grind =] theorem duopolyOptBuyFeeA_apply (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyOptBuyFeeA M s t i j = (1 + Real.log (duopolyApproxWeightA M s t i j /
      duopolyApproxWeightA M s t (M.poolA.buyNextIdx i) j)) /
      (M.poolA.aggKappa * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i) := rfl

/-- Explicit log-ratio optimal feedback sell fee `p^{a,*}(t, y^{a,i}, y^{b,j})` for player `A`,
independent of cash holdings `cashA`. -/
@[expose] def duopolyOptSellFeeA (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  (1 + Real.log (duopolyApproxWeightA M s t i j /
    duopolyApproxWeightA M s t (M.poolA.sellNextIdx i) j)) /
    (M.poolA.aggKappa * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i)
theorem duopolyOptSellFeeA_def : duopolyOptSellFeeA = fun (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ (1 + Real.log (duopolyApproxWeightA M s t i j /
      duopolyApproxWeightA M s t (M.poolA.sellNextIdx i) j)) /
      (M.poolA.aggKappa * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) := rfl
@[simp, grind =] theorem duopolyOptSellFeeA_apply (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyOptSellFeeA M s t i j = (1 + Real.log (duopolyApproxWeightA M s t i j /
      duopolyApproxWeightA M s t (M.poolA.sellNextIdx i) j)) /
      (M.poolA.aggKappa * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) := rfl

/-- Explicit log-ratio optimal feedback buy fee `m^{b,*}(t, y^{a,i}, y^{b,j})` for player `B`,
independent of cash holdings `cashB`. -/
@[expose] def duopolyOptBuyFeeB (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  (1 + Real.log (duopolyApproxWeightB M s t i j /
    duopolyApproxWeightB M s t i (M.poolB.buyNextIdx j))) /
    (M.poolB.aggKappa * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j)
theorem duopolyOptBuyFeeB_def : duopolyOptBuyFeeB = fun (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ (1 + Real.log (duopolyApproxWeightB M s t i j /
      duopolyApproxWeightB M s t i (M.poolB.buyNextIdx j))) /
      (M.poolB.aggKappa * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j) := rfl
@[simp, grind =] theorem duopolyOptBuyFeeB_apply (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyOptBuyFeeB M s t i j = (1 + Real.log (duopolyApproxWeightB M s t i j /
      duopolyApproxWeightB M s t i (M.poolB.buyNextIdx j))) /
      (M.poolB.aggKappa * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j) := rfl

/-- Explicit log-ratio optimal feedback sell fee `p^{b,*}(t, y^{a,i}, y^{b,j})` for player `B`,
independent of cash holdings `cashB`. -/
@[expose] def duopolyOptSellFeeB (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) : ℝ :=
  (1 + Real.log (duopolyApproxWeightB M s t i j /
    duopolyApproxWeightB M s t i (M.poolB.sellNextIdx j))) /
    (M.poolB.aggKappa * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j)
theorem duopolyOptSellFeeB_def : duopolyOptSellFeeB = fun (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) ↦ (1 + Real.log (duopolyApproxWeightB M s t i j /
      duopolyApproxWeightB M s t i (M.poolB.sellNextIdx j))) /
      (M.poolB.aggKappa * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) := rfl
@[simp, grind =] theorem duopolyOptSellFeeB_apply (M : DuopolyMarket) (s t : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) :
    duopolyOptSellFeeB M s t i j = (1 + Real.log (duopolyApproxWeightB M s t i j /
      duopolyApproxWeightB M s t i (M.poolB.sellNextIdx j))) /
      (M.poolB.aggKappa * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) := rfl

private lemma one_add_log_div_eq_one_sub_mul {k w₁ w₀ c : ℝ}
    (hk : k ≠ 0) (hw₁ : 0 < w₁) (hw₀ : 0 < w₀) :
    1 + Real.log (w₀ / w₁) =
      1 - k * (Real.coleHopfLogValue k w₁ c - Real.coleHopfLogValue k w₀ c) := by
  rw [Real.coleHopfLogValue_sub_eq hw₁ hw₀ c, ← inv_div w₀ w₁, Real.log_inv]
  have hmul : k * ((1 / k) * -Real.log (w₀ / w₁)) = -Real.log (w₀ / w₁) := by field_simp
  rw [hmul, sub_neg_eq_add]

/-- Equality of `duopolyOptBuyFeeA` with `optBuyFee` at the Cole--Hopf value difference. -/
theorem duopolyOptBuyFeeA_eq_optBuyFee (M : DuopolyMarket) [IsDuopolyMarket M]
    (s : ℝ) {t : ℝ} (ht : t ≤ M.horizon) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx)
    (cashA : ℝ) : duopolyOptBuyFeeA M s t i j = optBuyFee M.poolA i
      (duopolyApproxValueA M s t (M.poolA.buyNextIdx i) j cashA -
        duopolyApproxValueA M s t i j cashA) := by
  rw [duopolyOptBuyFeeA_apply, optBuyFee_apply, duopolyApproxValueA_apply,
    duopolyApproxValueA_apply, one_add_log_div_eq_one_sub_mul M.poolA.aggKappa_pos.ne'
      (duopolyApproxWeightA_pos M s ht (M.poolA.buyNextIdx i) j)
      (duopolyApproxWeightA_pos M s ht i j)]

/-- Equality of `duopolyOptSellFeeA` with `optSellFee` at the Cole--Hopf value difference. -/
theorem duopolyOptSellFeeA_eq_optSellFee (M : DuopolyMarket) [IsDuopolyMarket M]
    (s : ℝ) {t : ℝ} (ht : t ≤ M.horizon) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx)
    (cashA : ℝ) : duopolyOptSellFeeA M s t i j = optSellFee M.poolA i
      (duopolyApproxValueA M s t (M.poolA.sellNextIdx i) j cashA -
        duopolyApproxValueA M s t i j cashA) := by
  rw [duopolyOptSellFeeA_apply, optSellFee_apply, duopolyApproxValueA_apply,
    duopolyApproxValueA_apply, one_add_log_div_eq_one_sub_mul M.poolA.aggKappa_pos.ne'
      (duopolyApproxWeightA_pos M s ht (M.poolA.sellNextIdx i) j)
      (duopolyApproxWeightA_pos M s ht i j)]

/-- Equality of `duopolyOptBuyFeeB` with `optBuyFee` at the Cole--Hopf value difference. -/
theorem duopolyOptBuyFeeB_eq_optBuyFee (M : DuopolyMarket) [IsDuopolyMarket M]
    (s : ℝ) {t : ℝ} (ht : t ≤ M.horizon) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx)
    (cashB : ℝ) : duopolyOptBuyFeeB M s t i j = optBuyFee M.poolB j
      (duopolyApproxValueB M s t i (M.poolB.buyNextIdx j) cashB -
        duopolyApproxValueB M s t i j cashB) := by
  rw [duopolyOptBuyFeeB_apply, optBuyFee_apply, duopolyApproxValueB_apply,
    duopolyApproxValueB_apply, one_add_log_div_eq_one_sub_mul M.poolB.aggKappa_pos.ne'
      (duopolyApproxWeightB_pos M s ht i (M.poolB.buyNextIdx j))
      (duopolyApproxWeightB_pos M s ht i j)]

/-- Equality of `duopolyOptSellFeeB` with `optSellFee` at the Cole--Hopf value difference. -/
theorem duopolyOptSellFeeB_eq_optSellFee (M : DuopolyMarket) [IsDuopolyMarket M]
    (s : ℝ) {t : ℝ} (ht : t ≤ M.horizon) (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx)
    (cashB : ℝ) : duopolyOptSellFeeB M s t i j = optSellFee M.poolB j
      (duopolyApproxValueB M s t i (M.poolB.sellNextIdx j) cashB -
        duopolyApproxValueB M s t i j cashB) := by
  rw [duopolyOptSellFeeB_apply, optSellFee_apply, duopolyApproxValueB_apply,
    duopolyApproxValueB_apply, one_add_log_div_eq_one_sub_mul M.poolB.aggKappa_pos.ne'
      (duopolyApproxWeightB_pos M s ht i (M.poolB.sellNextIdx j))
      (duopolyApproxWeightB_pos M s ht i j)]

end ColeHopfDefinitions

/-! ### 4. Cole--Hopf HJB Solutions and Nash Equilibrium Theorem -/

section NashEquilibriumTheorem

private lemma pool_coleHopf_hjb_core (P Q : DexPool) [IsCompetitivePool P]
    (T s : ℝ) (q : Q.NodeIdx) (c : ℝ) (α β : Fin (2 * P.reserveGrid.halfLen) → ℝ)
    (hα : ∀ r, α r = P.lamSell * Real.exp ((P.aggKappa * P.sellRateAt r.castSucc -
      P.kappaOracle * s - P.kappaComp * Q.sellRateAt q) * P.sellDeltaAt r.castSucc - 1))
    (hβ : ∀ r, β r = P.lamBuy * Real.exp ((P.kappaOracle * s + P.kappaComp * Q.buyRateAt q -
      P.aggKappa * P.buyRateAt r.succ) * P.buyDeltaAt r.succ - 1)) :
    let w : ℝ → P.NodeIdx → ℝ := fun u i ↦
      (NormedSpace.exp ((T - u) • Matrix.tridiagGenerator α β) *ᵥ (fun _ ↦ 1)) i
    let v : ℝ → P.NodeIdx → ℝ → ℝ := fun u i c' ↦ Real.coleHopfLogValue P.aggKappa (w u i) c'
    (∀ i : P.NodeIdx, v T i c = c) ∧
    (∀ t ≤ T, ∀ i : P.NodeIdx,
      ∃ dV_dt : ℝ, HasDerivAt (fun u ↦ v u i c) dV_dt t ∧ dV_dt +
        (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity P Q s 0 m i q *
          (v t (P.buyNextIdx i) c - v t i c + m * P.buyRateAt i * P.buyDeltaAt i) else 0) +
        (if i.val < 2 * P.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity P Q s 0 p i q *
          (v t (P.sellNextIdx i) c - v t i c + p * P.sellRateAt i * P.sellDeltaAt i)
        else 0) = 0) := by
  intro w v
  let scaleUp : Fin (2 * P.reserveGrid.halfLen) → ℝ :=
    fun r ↦ P.sellRateAt r.castSucc * P.sellDeltaAt r.castSucc
  let scaleDn : Fin (2 * P.reserveGrid.halfLen) → ℝ :=
    fun r ↦ P.buyRateAt r.succ * P.buyDeltaAt r.succ
  have hα_nn : ∀ r, 0 ≤ α r := fun r ↦ by
    rw [hα r]; exact mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le
  have hβ_nn : ∀ r, 0 ≤ β r := fun r ↦ by
    rw [hβ r]; exact mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le
  have hscaleUp : ∀ r, scaleUp r ≠ 0 := fun r ↦ (mul_pos
    (P.sellRateAt_pos (Fin.val_castSucc r ▸ r.isLt))
    (P.sellDeltaAt_pos (Fin.val_castSucc r ▸ r.isLt))).ne'
  have hscaleDn : ∀ r, scaleDn r ≠ 0 := fun r ↦ (mul_pos
    (P.buyRateAt_pos (Nat.succ_pos r.val)) (P.buyDeltaAt_pos (Nat.succ_pos r.val))).ne'
  refine ⟨fun i ↦ (Matrix.coleHopf_tridiag_hjb α β hα_nn hβ_nn P.aggKappa_pos
      scaleUp scaleDn hscaleUp hscaleDn T T le_rfl c i).1, fun t htT i ↦ ?_⟩
  have hch := Matrix.coleHopf_tridiag_hjb α β hα_nn hβ_nn P.aggKappa_pos
    scaleUp scaleDn hscaleUp hscaleDn T t htT c i
  refine ⟨_, hch.2.1, ?_⟩
  have hbuy_term :
      (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity P Q s 0 m i q *
        (v t (P.buyNextIdx i) c - v t i c + m * P.buyRateAt i * P.buyDeltaAt i) else 0) =
      (if hdn : 0 < i.val then ⨆ f : ℝ, Real.expTiltObj (β ⟨i.val - 1, by omega⟩ * Real.exp 1)
        P.aggKappa (scaleDn ⟨i.val - 1, by omega⟩) (v t ⟨i.val - 1, by omega⟩ c - v t i c) f
      else 0) := by
    by_cases hdn : 0 < i.val
    · rw [ite_eq_left hdn, dite_eq_left hdn]
      let r : Fin (2 * P.reserveGrid.halfLen) := ⟨i.val - 1, by omega⟩
      have hr_succ : r.succ = i := Fin.ext (Nat.sub_add_cancel hdn)
      rw [show P.buyNextIdx i = ⟨i.val - 1, by omega⟩ by rw [DexPool.buyNextIdx_apply]]
      refine iSup_congr fun m ↦ ?_; rw [controlledBuyObj_eq_expTiltObj P Q s hdn q]; congr 1
      · rw [hβ r, hr_succ, mul_assoc, ← Real.exp_add]; congr 2; ring
      · dsimp only [scaleDn]; rw [hr_succ]
    · rw [ite_eq_right hdn, dite_eq_right hdn]
  have hsell_term :
      (if i.val < 2 * P.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity P Q s 0 p i q *
        (v t (P.sellNextIdx i) c - v t i c + p * P.sellRateAt i * P.sellDeltaAt i) else 0) =
      (if hup : i.val < 2 * P.reserveGrid.halfLen then
        ⨆ f : ℝ, Real.expTiltObj (α ⟨i.val, hup⟩ * Real.exp 1) P.aggKappa
          (scaleUp ⟨i.val, hup⟩) (v t ⟨i.val + 1, by omega⟩ c - v t i c) f else 0) := by
    by_cases hup : i.val < 2 * P.reserveGrid.halfLen
    · rw [ite_eq_left hup, dite_eq_left hup]
      let r : Fin (2 * P.reserveGrid.halfLen) := ⟨i.val, hup⟩
      have hr_cs : r.castSucc = i := Fin.ext (Fin.val_castSucc r)
      rw [show P.sellNextIdx i = ⟨i.val + 1, by omega⟩ by
        rw [DexPool.sellNextIdx_apply, dite_eq_left hup]]
      refine iSup_congr fun p ↦ ?_; rw [controlledSellObj_eq_expTiltObj P Q s hup q]; congr 1
      rw [hα r, hr_cs, mul_assoc, ← Real.exp_add]; congr 2; ring
    · rw [ite_eq_right hup, dite_eq_right hup]
  rw [hbuy_term, hsell_term]; linarith [hch.2.2.1]

/-- Explicit Cole--Hopf solution theorem for the approximated decoupled duopoly HJB equation
of player `A` with arbitrary cash holding `cashA`. -/
theorem duopoly_approxHJB_solutionA (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    (j : M.poolB.NodeIdx) (cashA : ℝ) :
    (∀ i : M.poolA.NodeIdx, duopolyApproxValueA M s M.horizon i j cashA = cashA) ∧
    (∀ t ≤ M.horizon, ∀ i : M.poolA.NodeIdx,
      ∃ dV_dt : ℝ, HasDerivAt (fun u ↦ duopolyApproxValueA M s u i j cashA) dV_dt t ∧
        duopolyApproxHJBResidualA M dV_dt
          (fun i' j' ↦ duopolyApproxValueA M s t i' j' cashA) s i j = 0) ∧
    (∀ t < M.horizon, ∀ i : M.poolA.NodeIdx, 0 < duopolyApproxValueA M s t i j 0) := by
  have hcore := pool_coleHopf_hjb_core M.poolA M.poolB M.horizon s j cashA
    (approxGenUpA M s j) (approxGenDnA M s j) (approxGenUpA_apply M s j) (approxGenDnA_apply M s j)
  refine ⟨hcore.1, fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
  · obtain ⟨dV_dt, hderiv, hres⟩ := hcore.2 t ht i
    exact ⟨dV_dt, hderiv, by rw [duopolyApproxHJBResidualA_apply]; exact hres⟩
  · rw [duopolyApproxValueA_apply, Real.coleHopfLogValue_apply, zero_add]
    exact mul_pos (one_div_pos.mpr M.poolA.aggKappa_pos)
      (Real.log_pos (one_lt_duopolyApproxWeightA M s ht i j))

/-- Explicit Cole--Hopf solution theorem for the approximated decoupled duopoly HJB equation
of player `B` with arbitrary cash holding `cashB`. -/
theorem duopoly_approxHJB_solutionB (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    (i : M.poolA.NodeIdx) (cashB : ℝ) :
    (∀ j : M.poolB.NodeIdx, duopolyApproxValueB M s M.horizon i j cashB = cashB) ∧
    (∀ t ≤ M.horizon, ∀ j : M.poolB.NodeIdx,
      ∃ dV_dt : ℝ, HasDerivAt (fun u ↦ duopolyApproxValueB M s u i j cashB) dV_dt t ∧
        duopolyApproxHJBResidualB M dV_dt
          (fun i' j' ↦ duopolyApproxValueB M s t i' j' cashB) s i j = 0) ∧
    (∀ t < M.horizon, ∀ j : M.poolB.NodeIdx, 0 < duopolyApproxValueB M s t i j 0) := by
  have hcore := pool_coleHopf_hjb_core M.poolB M.poolA M.horizon s i cashB
    (approxGenUpB M s i) (approxGenDnB M s i) (approxGenUpB_apply M s i) (approxGenDnB_apply M s i)
  refine ⟨hcore.1, fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
  · obtain ⟨dV_dt, hderiv, hres⟩ := hcore.2 t ht j
    exact ⟨dV_dt, hderiv, by rw [duopolyApproxHJBResidualB_apply]; exact hres⟩
  · rw [duopolyApproxValueB_apply, Real.coleHopfLogValue_apply, zero_add]
    exact mul_pos (one_div_pos.mpr M.poolB.aggKappa_pos)
      (Real.log_pos (one_lt_duopolyApproxWeightB M s ht i j))

/-- Explicit Cole--Hopf Nash equilibrium theorem for approximated two-player DEX fee
competition: simultaneously for both players `A` and `B`, establishes terminal values, solutions to
both the residual and cash-shifted approximated HJB PDEs, strict positivity for `t < M.horizon`,
and unique feedback fee supremum attainment at `duopolyOptBuyFee{A,B}` and
`duopolyOptSellFee{A,B}` independent of `cashA` and `cashB`. -/
theorem duopoly_nash_equilibrium_theorem (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ) :
    (∀ (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashA : ℝ),
      duopolyApproxValueA M s M.horizon i j cashA = cashA) ∧
    (∀ (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashB : ℝ),
      duopolyApproxValueB M s M.horizon i j cashB = cashB) ∧
    (∀ t ≤ M.horizon, ∀ (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashA : ℝ),
      ∃ dVa_dt : ℝ, HasDerivAt (fun u ↦ duopolyApproxValueA M s u i j cashA) dVa_dt t ∧
        duopolyApproxHJBResidualA M dVa_dt
          (fun i' j' ↦ duopolyApproxValueA M s t i' j' cashA) s i j = 0 ∧
        dVa_dt + (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity M.poolA M.poolB s 0 m i j *
          (duopolyApproxValueA M s t (M.poolA.buyNextIdx i) j
            (cashA + m * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i) -
            duopolyApproxValueA M s t i j cashA) else 0) +
          (if i.val < 2 * M.poolA.reserveGrid.halfLen then ⨆ p : ℝ,
            controlledSellIntensity M.poolA M.poolB s 0 p i j *
              (duopolyApproxValueA M s t (M.poolA.sellNextIdx i) j
                (cashA + p * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) -
                duopolyApproxValueA M s t i j cashA) else 0) = 0) ∧
    (∀ t ≤ M.horizon, ∀ (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashB : ℝ),
      ∃ dVb_dt : ℝ, HasDerivAt (fun u ↦ duopolyApproxValueB M s u i j cashB) dVb_dt t ∧
        duopolyApproxHJBResidualB M dVb_dt
          (fun i' j' ↦ duopolyApproxValueB M s t i' j' cashB) s i j = 0 ∧
        dVb_dt + (if 0 < j.val then ⨆ m : ℝ, controlledBuyIntensity M.poolB M.poolA s 0 m j i *
          (duopolyApproxValueB M s t i (M.poolB.buyNextIdx j)
            (cashB + m * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j) -
            duopolyApproxValueB M s t i j cashB) else 0) +
          (if j.val < 2 * M.poolB.reserveGrid.halfLen then ⨆ p : ℝ,
            controlledSellIntensity M.poolB M.poolA s 0 p j i *
              (duopolyApproxValueB M s t i (M.poolB.sellNextIdx j)
                (cashB + p * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) -
                duopolyApproxValueB M s t i j cashB) else 0) = 0) ∧
    (∀ t < M.horizon, ∀ (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx),
      0 < duopolyApproxValueA M s t i j 0) ∧
    (∀ t < M.horizon, ∀ (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx),
      0 < duopolyApproxValueB M s t i j 0) ∧
    (∀ t ≤ M.horizon, ∀ (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashA : ℝ),
      duopolyOptBuyFeeA M s t i j = optBuyFee M.poolA i
        (duopolyApproxValueA M s t (M.poolA.buyNextIdx i) j cashA -
          duopolyApproxValueA M s t i j cashA) ∧
      duopolyOptSellFeeA M s t i j = optSellFee M.poolA i
        (duopolyApproxValueA M s t (M.poolA.sellNextIdx i) j cashA -
          duopolyApproxValueA M s t i j cashA) ∧
      (0 < i.val → controlledBuyIntensity M.poolA M.poolB s 0 (duopolyOptBuyFeeA M s t i j) i j *
        (duopolyApproxValueA M s t (M.poolA.buyNextIdx i) j
          (cashA + duopolyOptBuyFeeA M s t i j * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i) -
          duopolyApproxValueA M s t i j cashA) =
        ⨆ m : ℝ, controlledBuyIntensity M.poolA M.poolB s 0 m i j *
          (duopolyApproxValueA M s t (M.poolA.buyNextIdx i) j
            (cashA + m * M.poolA.buyRateAt i * M.poolA.buyDeltaAt i) -
            duopolyApproxValueA M s t i j cashA)) ∧
      (i.val < 2 * M.poolA.reserveGrid.halfLen →
        controlledSellIntensity M.poolA M.poolB s 0 (duopolyOptSellFeeA M s t i j) i j *
          (duopolyApproxValueA M s t (M.poolA.sellNextIdx i) j
            (cashA + duopolyOptSellFeeA M s t i j * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) -
            duopolyApproxValueA M s t i j cashA) =
          ⨆ p : ℝ, controlledSellIntensity M.poolA M.poolB s 0 p i j *
            (duopolyApproxValueA M s t (M.poolA.sellNextIdx i) j
              (cashA + p * M.poolA.sellRateAt i * M.poolA.sellDeltaAt i) -
              duopolyApproxValueA M s t i j cashA))) ∧
    (∀ t ≤ M.horizon, ∀ (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cashB : ℝ),
      duopolyOptBuyFeeB M s t i j = optBuyFee M.poolB j
        (duopolyApproxValueB M s t i (M.poolB.buyNextIdx j) cashB -
          duopolyApproxValueB M s t i j cashB) ∧
      duopolyOptSellFeeB M s t i j = optSellFee M.poolB j
        (duopolyApproxValueB M s t i (M.poolB.sellNextIdx j) cashB -
          duopolyApproxValueB M s t i j cashB) ∧
      (0 < j.val → controlledBuyIntensity M.poolB M.poolA s 0 (duopolyOptBuyFeeB M s t i j) j i *
        (duopolyApproxValueB M s t i (M.poolB.buyNextIdx j)
          (cashB + duopolyOptBuyFeeB M s t i j * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j) -
          duopolyApproxValueB M s t i j cashB) =
        ⨆ m : ℝ, controlledBuyIntensity M.poolB M.poolA s 0 m j i *
          (duopolyApproxValueB M s t i (M.poolB.buyNextIdx j)
            (cashB + m * M.poolB.buyRateAt j * M.poolB.buyDeltaAt j) -
            duopolyApproxValueB M s t i j cashB)) ∧
      (j.val < 2 * M.poolB.reserveGrid.halfLen →
        controlledSellIntensity M.poolB M.poolA s 0 (duopolyOptSellFeeB M s t i j) j i *
          (duopolyApproxValueB M s t i (M.poolB.sellNextIdx j)
            (cashB + duopolyOptSellFeeB M s t i j * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) -
            duopolyApproxValueB M s t i j cashB) =
          ⨆ p : ℝ, controlledSellIntensity M.poolB M.poolA s 0 p j i *
            (duopolyApproxValueB M s t i (M.poolB.sellNextIdx j)
              (cashB + p * M.poolB.sellRateAt j * M.poolB.sellDeltaAt j) -
              duopolyApproxValueB M s t i j cashB))) := by
  refine ⟨fun i j cashA ↦ (duopoly_approxHJB_solutionA M s j cashA).1 i,
    fun i j cashB ↦ (duopoly_approxHJB_solutionB M s i cashB).1 j,
    fun t ht i j cashA ↦ ?_, fun t ht i j cashB ↦ ?_,
    fun t ht i j ↦ (duopoly_approxHJB_solutionA M s j 0).2.2 t ht i,
    fun t ht i j ↦ (duopoly_approxHJB_solutionB M s i 0).2.2 t ht j,
    fun t ht i j cashA ↦ ?_, fun t ht i j cashB ↦ ?_⟩
  · obtain ⟨dVa_dt, hderiv, hres⟩ := (duopoly_approxHJB_solutionA M s j cashA).2.1 t ht i
    refine ⟨dVa_dt, hderiv, hres, ?_⟩
    have hres' := hres; rw [duopolyApproxHJBResidualA_apply] at hres'
    simp_rw [duopolyApproxValueA_cash_shift_sub]; exact hres'
  · obtain ⟨dVb_dt, hderiv, hres⟩ := (duopoly_approxHJB_solutionB M s i cashB).2.1 t ht j
    refine ⟨dVb_dt, hderiv, hres, ?_⟩
    have hres' := hres; rw [duopolyApproxHJBResidualB_apply] at hres'
    simp_rw [duopolyApproxValueB_cash_shift_sub]; exact hres'
  · have hbuy_eq := duopolyOptBuyFeeA_eq_optBuyFee M s ht i j cashA
    have hsell_eq := duopolyOptSellFeeA_eq_optSellFee M s ht i j cashA
    refine ⟨hbuy_eq, hsell_eq, fun hi ↦ ?_, fun hi ↦ ?_⟩
    · simp_rw [duopolyApproxValueA_cash_shift_sub]
      exact (duopoly_buyOpt_iff M.poolA M.poolB s hi j _ _).mpr hbuy_eq
    · simp_rw [duopolyApproxValueA_cash_shift_sub]
      exact (duopoly_sellOpt_iff M.poolA M.poolB s hi j _ _).mpr hsell_eq
  · have hbuy_eq := duopolyOptBuyFeeB_eq_optBuyFee M s ht i j cashB
    have hsell_eq := duopolyOptSellFeeB_eq_optSellFee M s ht i j cashB
    refine ⟨hbuy_eq, hsell_eq, fun hj ↦ ?_, fun hj ↦ ?_⟩
    · simp_rw [duopolyApproxValueB_cash_shift_sub]
      exact (duopoly_buyOpt_iff M.poolB M.poolA s hj i _ _).mpr hbuy_eq
    · simp_rw [duopolyApproxValueB_cash_shift_sub]
      exact (duopoly_sellOpt_iff M.poolB M.poolA s hj i _ _).mpr hsell_eq

/-- Non-vacuity instantiation on a calibrated symmetric constant-product duopoly (`p = 5000`,
`z₀ = 100`, `δ = 0.1`, `N = 20`, `lamBuy = lamSell = 50`, `kappaOracle = kappaComp = 2`,
`T = 1`, `S₀ = 100`): verifies `IsDuopolyMarket` and applies `duopoly_nash_equilibrium_theorem` at
`t = 0.5`. -/
theorem cpmm_duopoly_nash_equilibrium (σ : ℝ) :
    let pool := cpmmPool 5000 100 (1 / 10) 20 50 50 2 2
    let M := cpmmDuopolyMarket 1 pool pool 100 σ
    IsDuopolyMarket M ∧
    0 < duopolyApproxValueA M 100 (1 / 2) pool.centerIdx pool.centerIdx 0 ∧
    0 < duopolyApproxValueB M 100 (1 / 2) pool.centerIdx pool.centerIdx 0 ∧
    (∀ cashA : ℝ, duopolyOptBuyFeeA M 100 (1 / 2) pool.centerIdx pool.centerIdx =
      optBuyFee M.poolA pool.centerIdx
        (duopolyApproxValueA M 100 (1 / 2) (pool.buyNextIdx pool.centerIdx) pool.centerIdx cashA -
          duopolyApproxValueA M 100 (1 / 2) pool.centerIdx pool.centerIdx cashA)) := by
  intro pool M
  have hpool : IsCompetitivePool pool :=
    isCompetitivePool_cpmmPool (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM : IsDuopolyMarket M := isDuopolyMarket_cpmmDuopolyMarket (by norm_num) 100 σ
  have hhor : M.horizon = 1 := by dsimp only [M]; rw [cpmmDuopolyMarket_apply]
  have hthm := duopoly_nash_equilibrium_theorem M 100
  refine ⟨hM, hthm.2.2.2.2.1 (1 / 2) (by linarith) pool.centerIdx pool.centerIdx,
    hthm.2.2.2.2.2.1 (1 / 2) (by linarith) pool.centerIdx pool.centerIdx,
    fun cashA ↦ (hthm.2.2.2.2.2.2.1 (1 / 2) (by linarith)
      pool.centerIdx pool.centerIdx cashA).1⟩

end NashEquilibriumTheorem

end Papers.arxiv_2603_09669

end
