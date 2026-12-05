module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.KrylovRecurrences
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact CG Curvature-Loss Obstruction and Polynomial Variation on Disjoint Intervals

This module formalizes the exact two-dimensional curvature-loss obstruction for nonfused
left-to-right Hestenes–Stiefel conjugate gradient, the resulting worst-case significand bit lower
bound at a fixed iteration budget, and the Lagrange interpolation lower bound for unit-normalized
polynomials on disjoint spectral intervals:

1. **Exact `2 × 2` SPD curvature-loss example**: for precision `p ≥ 2` and `u = 2 ^ (-p)`,
   constructs `A_u = !![1 + 2 * u, -1; -1, 1 - u]` and `b_u = ![1 - u, 1]`, proves that every
   entry is an exact normal binary float, `A_u` is SPD with `1 / u < κ_2(A_u) ≤ 81 / (8 * u)`,
   the left-to-right nonfused matrix-vector product `fl(A_u b_u)` rounds identically to `0`, the
   first CG curvature denominator vanishes while the numerator is strictly positive, and
   `η(x_0) = 1` at `x_0 = 0`.
2. **Worst-case condition-number bit lower bound**: deduces that any precision `p ≥ 2` guaranteeing
   a breakdown-free left-to-right CG iterate with relative backward error `η(x) ≤ ε < 1` across
   all representable `2 × 2` SPD systems of condition number at most `K ≥ 1` must satisfy
   `(81 / 8) * 2 ^ p > K`, i.e., `p > log_2 K - log_2(81 / 8)`, together with a non-vacuity
   witness proving the universal hypothesis holds at `(p, K, ε) = (6, 1, 1 / 2)`.
3. **Uniform smallness on disjoint spectral intervals**: proves the Lagrange interpolation lower
   bound and exact product identity for polynomials `q` of degree at most `n` with `q(0) = 1` on
   `E = ⋃ j, [λ_j - δ, λ_j + δ]`, plus `Λ(δ) → 2` and the first-order asymptotic slope as `δ → 0⁺`.

## Main declarations

- `Papers.«arxiv-2609.08066».cgCurvatureMatrix`,
  `Papers.«arxiv-2609.08066».cgCurvatureRhs`,
  `Papers.«arxiv-2609.08066».cg_curvature_loss_posDef_and_cond`,
  `Papers.«arxiv-2609.08066».cg_curvature_loss_zero_denom`,
  `Papers.«arxiv-2609.08066».cg_curvature_loss_inNormalRange`.
- `Papers.«arxiv-2609.08066».HscgNoBreakdown`,
  `Papers.«arxiv-2609.08066».cg_curvature_bit_lower_bound`,
  `Papers.«arxiv-2609.08066».cg_curvature_bit_lower_hypothesis_nonvacuous`.
- `Papers.«arxiv-2609.08066».spectralClusterRadiusBound`,
  `Papers.«arxiv-2609.08066».spectralClusterSet`,
  `Papers.«arxiv-2609.08066».lagrangeZeroSpecNodes`,
  `Papers.«arxiv-2609.08066».intervalLebesgueFactor`,
  `Papers.«arxiv-2609.08066».uniform_smallness_disjoint_intervals`,
  `Papers.«arxiv-2609.08066».tendsto_intervalLebesgueFactor_two`,
  `Papers.«arxiv-2609.08066».tendsto_first_order_interval_lower_bound`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Proposition `\label{prop:cg-curvature-loss}` and `\label{eq:cg-curvature-kappa}`:
    `cgCurvatureMatrix`, `cgCurvatureRhs`, `cg_curvature_loss_posDef_and_cond`,
    `cg_curvature_loss_zero_denom`, `cg_curvature_loss_inNormalRange`.
  - Corollary `\label{cor:cg-curvature-bit-lower}` and `\label{eq:cg-curvature-bit-lower}`:
    `HscgNoBreakdown`, `cg_curvature_bit_lower_bound`,
    `cg_curvature_bit_lower_hypothesis_nonvacuous`.
  - Section `\label{sec:two-regimes}`, Lemma `\label{lem:intervals}`, and
    `\label{eq:interval-lower-bound}`: `spectralClusterRadiusBound`, `spectralClusterSet`,
    `lagrangeZeroSpecNodes`, `intervalLebesgueFactor`, `uniform_smallness_disjoint_intervals`,
    `tendsto_intervalLebesgueFactor_two`, `tendsto_first_order_interval_lower_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial

/-! ### Exact `2 × 2` SPD curvature-loss example and condition-number bit lower bound -/

section CgCurvatureLoss

/-- The `2 × 2` symmetric positive definite matrix `!![1 + 2 * u, -1; -1, 1 - u]` with
`u = unitRoundoff p = 2 ^ (-p)`. -/
noncomputable def cgCurvatureMatrix (p : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := unitRoundoff p
  !![1 + 2 * u, -1; -1, 1 - u]

theorem cgCurvatureMatrix_def (p : ℕ) :
    cgCurvatureMatrix p = !![1 + 2 * unitRoundoff p, -1; -1, 1 - unitRoundoff p] := by rfl

@[simp, grind =] theorem cgCurvatureMatrix_zero_zero (p : ℕ) :
    cgCurvatureMatrix p 0 0 = 1 + 2 * unitRoundoff p := by rfl

@[simp, grind =] theorem cgCurvatureMatrix_zero_one (p : ℕ) :
    cgCurvatureMatrix p 0 1 = -1 := by rfl

@[simp, grind =] theorem cgCurvatureMatrix_one_zero (p : ℕ) :
    cgCurvatureMatrix p 1 0 = -1 := by rfl

@[simp, grind =] theorem cgCurvatureMatrix_one_one (p : ℕ) :
    cgCurvatureMatrix p 1 1 = 1 - unitRoundoff p := by rfl

/-- Right-hand side `b_u = ![1 - u, 1]` paired with `cgCurvatureMatrix p`. -/
noncomputable def cgCurvatureRhs (p : ℕ) : Fin 2 → ℝ :=
  ![1 - unitRoundoff p, 1]

theorem cgCurvatureRhs_def (p : ℕ) :
    cgCurvatureRhs p = ![1 - unitRoundoff p, 1] := by rfl

@[simp, grind =] theorem cgCurvatureRhs_zero (p : ℕ) :
    cgCurvatureRhs p 0 = 1 - unitRoundoff p := by rfl

@[simp, grind =] theorem cgCurvatureRhs_one (p : ℕ) :
    cgCurvatureRhs p 1 = 1 := by rfl

private lemma unitRoundoff_le_quarter {p : ℕ} (hp : 2 ≤ p) : unitRoundoff p ≤ 1 / 4 := by
  rw [unitRoundoff_def]
  calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    _ = 1 / 4 := by norm_num

private lemma isBinaryFloat_one_sub_unitRoundoff {p : ℕ} (hp : 2 ≤ p) :
    IsBinaryFloat p (1 - unitRoundoff p) := by
  have h2p : 2 ^ (p - 1) + 2 ^ (p - 1) = 2 ^ p := by
    have hp1 : p = (p - 1) + 1 := by omega
    nth_rw 3 [hp1]; rw [pow_succ]; ring
  have hge2 : 2 ≤ 2 ^ (p - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1le : 1 ≤ 2 ^ p := by omega
  rw [isBinaryFloat_iff]
  right
  refine ⟨-1, ((2 ^ p - 1 : ℕ) : ℤ), ?_, ?_, ?_⟩
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [unitRoundoff_def, show (-1 : ℤ) + 1 - (p : ℤ) = -(p : ℤ) by ring]
    rw [Int.cast_natCast, Nat.cast_sub h1le]
    push_cast
    rw [sub_mul, one_mul, ← zpow_natCast (2 : ℝ) p,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]

private lemma isBinaryFloat_one_sub_two_unitRoundoff {p : ℕ} (hp : 2 ≤ p) :
    IsBinaryFloat p (1 - 2 * unitRoundoff p) := by
  have h2p : 2 ^ (p - 1) + 2 ^ (p - 1) = 2 ^ p := by
    have hp1 : p = (p - 1) + 1 := by omega
    nth_rw 3 [hp1]; rw [pow_succ]; ring
  have hge2 : 2 ≤ 2 ^ (p - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2le : 2 ≤ 2 ^ p := by omega
  rw [isBinaryFloat_iff]
  right
  refine ⟨-1, ((2 ^ p - 2 : ℕ) : ℤ), ?_, ?_, ?_⟩
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [unitRoundoff_def, show (-1 : ℤ) + 1 - (p : ℤ) = -(p : ℤ) by ring]
    rw [Int.cast_natCast, Nat.cast_sub h2le]
    push_cast
    rw [sub_mul, ← zpow_natCast (2 : ℝ) p,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]

/-- For `2 ≤ p`, `cgCurvatureMatrix p` is symmetric positive definite, its entries and those of
`cgCurvatureRhs p` are exact precision-`p` binary floats, and its `2`-norm condition number
satisfies `1 / u < Matrix.l2CondNumber (cgCurvatureMatrix p) ≤ 81 / (8 * u)` where
`u = unitRoundoff p`. -/
theorem cg_curvature_loss_posDef_and_cond {p : ℕ} (hp : 2 ≤ p) :
    let u := unitRoundoff p
    let A_u := cgCurvatureMatrix p
    let b_u := cgCurvatureRhs p
    (∀ i j : Fin 2, IsBinaryFloat p (A_u i j)) ∧
      (∀ i : Fin 2, IsBinaryFloat p (b_u i)) ∧
      A_u.PosDef ∧
      1 / u < Matrix.l2CondNumber A_u ∧
      Matrix.l2CondNumber A_u ≤ 81 / (8 * u) := by
  dsimp only
  have hp1 : 1 ≤ p := by omega
  have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
  have hu_le : unitRoundoff p ≤ 1 / 4 := unitRoundoff_le_quarter hp
  set u := unitRoundoff p
  set A_u := cgCurvatureMatrix p
  set b_u := cgCurvatureRhs p
  have hA_float : ∀ i j : Fin 2, IsBinaryFloat p (A_u i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [A_u, u, machineEps_eq_two_mul_unitRoundoff] using
        isBinaryFloat_one_add_machineEps hp1
    · simpa [A_u] using (isBinaryFloat_one hp1).neg
    · simpa [A_u] using (isBinaryFloat_one hp1).neg
    · simpa [A_u, u] using isBinaryFloat_one_sub_unitRoundoff hp
  have hb_float : ∀ i : Fin 2, IsBinaryFloat p (b_u i) := by
    intro i
    fin_cases i
    · simpa [b_u, u] using isBinaryFloat_one_sub_unitRoundoff hp
    · simpa [b_u] using isBinaryFloat_one hp1
  have hA_symm : A_u.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A_u]
  have hA_herm : A_u.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA_symm
  have htr : A_u.trace = 2 + u := by
    rw [Matrix.trace_fin_two]
    simp only [A_u, cgCurvatureMatrix_zero_zero, cgCurvatureMatrix_one_one, u]
    ring
  have hdet : A_u.det = u * (1 - 2 * u) := by
    rw [Matrix.det_fin_two]
    simp only [A_u, cgCurvatureMatrix_zero_zero, cgCurvatureMatrix_zero_one,
      cgCurvatureMatrix_one_zero, cgCurvatureMatrix_one_one, u]
    ring
  have hdet_pos : 0 < u * (1 - 2 * u) := mul_pos hu_pos (by linarith)
  have hA_pos : A_u.PosDef := by
    rw [hA_herm.posDef_fin_two_iff_trace_pos_and_det_pos, htr, hdet]
    exact ⟨by linarith, hdet_pos⟩
  set lamMax := hA_pos.isHermitian.maxEigenvalue
  set lamMin := hA_pos.isHermitian.minEigenvalue
  have hlamMin_pos : 0 < lamMin := hA_pos.minEigenvalue_pos
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le hlamMin_pos hA_pos.isHermitian.minEigenvalue_le_maxEigenvalue
  have hprod_eig : lamMax * lamMin = u * (1 - 2 * u) := by
    simpa [RCLike.re_to_real, hdet] using hA_pos.isHermitian.mul_eigenvalues_fin_two
  have hcond_formula : Matrix.l2CondNumber A_u = lamMax ^ 2 / (u * (1 - 2 * u)) := by
    have hcond_eq : Matrix.l2CondNumber A_u = lamMax / lamMin :=
      l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA_pos
    have hmin_eq : lamMin = u * (1 - 2 * u) / lamMax := by
      rw [eq_div_iff hlamMax_pos.ne', mul_comm, hprod_eig]
    rw [hcond_eq, hmin_eq, div_div_eq_mul_div, sq]
  have hlamMax_ge : 1 + 2 * u ≤ lamMax := by
    have hray := hA_pos.isHermitian.dotProduct_le_maxEigenvalue_mul ![1, 0]
    have hlhs : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A_u *ᵥ ![1, 0] = 1 + 2 * u := by
      simp [A_u, Matrix.mulVec, dotProduct, u]
    have hrhs : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct]
    rw [hlhs, hrhs, mul_one] at hray
    exact hray
  have hlamMax_le : lamMax ≤ 9 / 4 := by
    have hle_tr : lamMax ≤ A_u.trace :=
      Matrix.maxEigenvalue_le_trace_of_isSymm hA_symm (by rw [htr]; linarith)
        (by rw [hdet]; exact hdet_pos.le)
    rw [htr] at hle_tr
    linarith
  have hcond_gt : 1 / u < Matrix.l2CondNumber A_u := by
    rw [hcond_formula, div_lt_div_iff₀ hu_pos hdet_pos]
    have hsq_gt : 1 < lamMax ^ 2 := by nlinarith
    nlinarith
  have hcond_le : Matrix.l2CondNumber A_u ≤ 81 / (8 * u) := by
    rw [hcond_formula, div_le_div_iff₀ hdet_pos (by positivity)]
    have hsq_le : lamMax ^ 2 ≤ 81 / 16 := by nlinarith
    have h12u : 1 / 2 ≤ 1 - 2 * u := by linarith
    nlinarith
  exact ⟨hA_float, hb_float, hA_pos, hcond_gt, hcond_le⟩

/-- In precision `p ≥ 2` with left-to-right nonfused rounding `rnBinade p`, starting from `x_0 = 0`
gives `r_0 = b_u`, `fl(A_u b_u) = 0`, zero first CG denominator `fl(b_uᵀ fl(A_u b_u)) = 0` (in both
argument orders) with positive numerator `fl(b_uᵀ b_u) = 2 - machineEps p > 0`, and unit initial
normwise relative backward error `relBackwardError A_u b_u 0 = 1`. -/
theorem cg_curvature_loss_zero_denom {p : ℕ} (hp : 2 ≤ p) :
    let fl := rnBinade p
    let A_u := cgCurvatureMatrix p
    let b_u := cgCurvatureRhs p
    hscgInitRes fl (Equiv.refl (Fin 2)) A_u b_u 0 = b_u ∧
      flMulVecOp fl A_u b_u = 0 ∧
      flDotOp fl b_u (flMulVecOp fl A_u b_u) = 0 ∧
      flDotOp fl (flMulVecOp fl A_u b_u) b_u = 0 ∧
      flDotOp fl b_u b_u = 2 - machineEps p ∧
      0 < flDotOp fl b_u b_u ∧
      relBackwardError A_u (WithLp.toLp 2 b_u) 0 = 1 := by
  dsimp only
  obtain ⟨_, hb_float, _, _, _⟩ := cg_curvature_loss_posDef_and_cond hp
  set u := unitRoundoff p
  set A_u := cgCurvatureMatrix p
  set b_u := cgCurvatureRhs p
  have hp1 : 1 ≤ p := by omega
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 4 := unitRoundoff_le_quarter hp
  have hinit : hscgInitRes (rnBinade p) (Equiv.refl (Fin 2)) A_u b_u 0 = b_u := by
    rw [hscgInitRes_def, flMulVecPermOp_refl]
    ext i
    have hmul0 : flMulVecOp (rnBinade p) A_u 0 i = 0 := by
      rw [flMulVecOp_apply, flDotOp_fin_two]; simp [rnBinade_zero]
    rw [flSubVecOp_apply, hmul0, sub_zero]
    exact rnBinade_eq_self_of_isBinaryFloat hp1 (hb_float i)
  have hprod00 : rnBinade p ((1 + 2 * u) * (1 - u)) = 1 := by
    rw [show (1 + 2 * u) * (1 - u) = 1 + (u - 2 * u ^ 2) by ring]
    exact rnBinade_one_add_eq_one_of_le hp (by nlinarith) (by nlinarith)
  have hmul_zero : flMulVecOp (rnBinade p) A_u b_u = 0 := by
    ext i
    rw [flMulVecOp_apply, Pi.zero_apply, flDotOp_fin_two]
    fin_cases i
    · dsimp only
      simp only [Fin.zero_eta, A_u, b_u, cgCurvatureMatrix_zero_zero, cgCurvatureMatrix_zero_one,
        cgCurvatureRhs_zero, cgCurvatureRhs_one]
      have h01 : rnBinade p ((-1 : ℝ) * 1) = -1 := by
        rw [neg_one_mul, rnBinade_neg, rnBinade_one hp1]
      rw [hprod00, h01, add_neg_cancel, rnBinade_zero]
    · dsimp only
      simp only [Fin.mk_one, A_u, b_u, cgCurvatureMatrix_one_zero, cgCurvatureMatrix_one_one,
        cgCurvatureRhs_zero, cgCurvatureRhs_one]
      have h1mu : rnBinade p (1 - u) = 1 - u :=
        rnBinade_eq_self_of_isBinaryFloat hp1 (isBinaryFloat_one_sub_unitRoundoff hp)
      have h10 : rnBinade p ((-1 : ℝ) * (1 - u)) = -(1 - u) := by
        rw [neg_one_mul, rnBinade_neg, h1mu]
      have h11 : rnBinade p ((1 - u) * 1) = 1 - u := by rw [mul_one, h1mu]
      rw [h10, h11, neg_add_cancel, rnBinade_zero]
  have hden1 : flDotOp (rnBinade p) b_u (flMulVecOp (rnBinade p) A_u b_u) = 0 := by
    rw [hmul_zero, flDotOp_fin_two]; simp [rnBinade_zero]
  have hden2 : flDotOp (rnBinade p) (flMulVecOp (rnBinade p) A_u b_u) b_u = 0 := by
    rw [hmul_zero, flDotOp_fin_two]; simp [rnBinade_zero]
  have hsq_b0 : rnBinade p ((1 - u) * (1 - u)) = 1 - 2 * u := by
    rw [show (1 - u) * (1 - u) = (1 - 2 * u) + u ^ 2 by ring]
    refine rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp hp1 (-1)
      (isBinaryFloat_one_sub_two_unitRoundoff hp) (by norm_num; linarith) (by norm_num; linarith)
      (sq_nonneg u) ?_
    have hu_sq : u ^ 2 = (2 : ℝ) ^ (-2 * (p : ℤ)) := by
      change (unitRoundoff p) ^ 2 = _
      rw [sq, unitRoundoff_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    rw [hu_sq]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have h2_sub_float : IsBinaryFloat p (2 - machineEps p) := by
    have heq : 2 - machineEps p = (1 - unitRoundoff p) * (2 : ℝ) ^ (1 : ℤ) := by
      rw [machineEps_eq_two_mul_unitRoundoff]; norm_num; ring
    rw [heq, ← rnBinade_eq_self_iff hp1, rnBinade_mul_zpow_two,
      rnBinade_eq_self_of_isBinaryFloat hp1 (isBinaryFloat_one_sub_unitRoundoff hp)]
  have hnum_eq : flDotOp (rnBinade p) b_u b_u = 2 - machineEps p := by
    rw [flDotOp_fin_two]
    simp only [b_u, cgCurvatureRhs_zero, cgCurvatureRhs_one, mul_one]
    rw [hsq_b0, rnBinade_one hp1,
      show 1 - 2 * u + 1 = 2 - machineEps p by rw [machineEps_eq_two_mul_unitRoundoff]; ring]
    exact rnBinade_eq_self_of_isBinaryFloat hp1 h2_sub_float
  have hnum_pos : 0 < flDotOp (rnBinade p) b_u b_u := by
    rw [hnum_eq]; linarith [machineEps_le_one hp1]
  have hb_lp_ne : (WithLp.toLp 2 b_u : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h0) 1
    simp [b_u] at h1
  exact ⟨hinit, hmul_zero, hden1, hden2, hnum_eq, hnum_pos,
    relBackwardError_zero_right A_u hb_lp_ne⟩

/-- Finite normal-range variant of `cg_curvature_loss_zero_denom`: whenever `eMin ≤ -1` and
`0 ≤ eMax`, every entry of `cgCurvatureMatrix p` and `cgCurvatureRhs p` is a normal binary float,
and any rounding map `fl` agreeing with `rnBinade p` on `InNormalRange p eMin eMax` produces the
exact same zero denominator `flMulVecOp fl A_u b_u = 0` and positive numerator. -/
theorem cg_curvature_loss_inNormalRange {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ}
    (heMin : eMin ≤ -1) (heMax : 0 ≤ eMax) {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z) :
    let A_u := cgCurvatureMatrix p
    let b_u := cgCurvatureRhs p
    (∀ i j : Fin 2, IsNormalBinaryFloat p eMin eMax (A_u i j)) ∧
      (∀ i : Fin 2, IsNormalBinaryFloat p eMin eMax (b_u i)) ∧
      hscgInitRes fl (Equiv.refl (Fin 2)) A_u b_u 0 = b_u ∧
      flMulVecOp fl A_u b_u = 0 ∧
      flDotOp fl (flMulVecOp fl A_u b_u) b_u = 0 ∧
      0 < flDotOp fl b_u b_u := by
  dsimp only
  have hmeps : machineEps p = 2 * unitRoundoff p := machineEps_eq_two_mul_unitRoundoff p
  set u := unitRoundoff p
  set A_u := cgCurvatureMatrix p
  set b_u := cgCurvatureRhs p
  have hp1 : 1 ≤ p := by omega
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 4 := unitRoundoff_le_quarter hp
  have hzpow_lo : (2 : ℝ) ^ eMin ≤ 1 / 2 := by
    calc (2 : ℝ) ^ eMin ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) heMin
      _ = 1 / 2 := by norm_num
  have hzpow_hi : (1 : ℝ) ≤ (2 : ℝ) ^ eMax := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ eMax := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) heMax
  have hmax_bound : 2 - machineEps p ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax :=
    le_mul_of_one_le_right (by linarith) hzpow_hi
  have hnorm_in : ∀ z : ℝ, 1 / 2 ≤ |z| → |rnBinade p z| ≤ 2 - machineEps p →
      InNormalRange p eMin eMax z := fun z hlo hhi ↦
    (inNormalRange_iff p eMin eMax z).mpr (Or.inr ⟨hzpow_lo.trans hlo, hhi.trans hmax_bound⟩)
  have h1_norm : IsNormalBinaryFloat p eMin eMax 1 := by
    simpa using isNormalBinaryFloat_zpow_two hp1 (by omega : eMin ≤ 0) heMax
  have h1mu_norm : IsNormalBinaryFloat p eMin eMax (1 - u) :=
    (isNormalBinaryFloat_iff p eMin eMax (1 - u)).mpr
      (Or.inr ⟨isBinaryFloat_one_sub_unitRoundoff hp,
        by rw [abs_of_pos (by linarith)]; linarith,
        by rw [abs_of_pos (by linarith)]; linarith⟩)
  have h1p2u_norm : IsNormalBinaryFloat p eMin eMax (1 + 2 * u) :=
    (isNormalBinaryFloat_iff p eMin eMax (1 + 2 * u)).mpr
      (Or.inr ⟨by simpa [u, hmeps] using isBinaryFloat_one_add_machineEps hp1,
        by rw [abs_of_pos (by linarith)]; linarith,
        by rw [abs_of_pos (by linarith)]; linarith⟩)
  have hA_norm : ∀ i j : Fin 2, IsNormalBinaryFloat p eMin eMax (A_u i j) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact h1p2u_norm
    · exact h1_norm.neg
    · exact h1_norm.neg
    · exact h1mu_norm
  have hb_norm : ∀ i : Fin 2, IsNormalBinaryFloat p eMin eMax (b_u i) := by
    intro i; fin_cases i
    · exact h1mu_norm
    · exact h1_norm
  obtain ⟨_, hmul_rn, _, _, _, hnum_pos_rn, _⟩ := cg_curvature_loss_zero_denom hp
  have hfl0 : fl 0 = 0 := by rw [hfl 0 (inNormalRange_zero p eMin eMax), rnBinade_zero]
  have hinit : hscgInitRes fl (Equiv.refl (Fin 2)) A_u b_u 0 = b_u := by
    rw [hscgInitRes_def, flMulVecPermOp_refl]
    ext i
    have hmul0 : flMulVecOp fl A_u 0 i = 0 := by
      rw [flMulVecOp_apply, flDotOp_fin_two]; simp [hfl0]
    rw [flSubVecOp_apply, hmul0, sub_zero]
    exact fl_eq_self_of_isNormalBinaryFloat hp1 hfl (hb_norm i)
  have hmul_eq : flMulVecOp fl A_u b_u = flMulVecOp (rnBinade p) A_u b_u := by
    ext i
    rw [flMulVecOp_apply, flMulVecOp_apply, flDotOp_fin_two, flDotOp_fin_two]
    fin_cases i
    · dsimp only
      simp only [Fin.zero_eta, A_u, b_u, cgCurvatureMatrix_zero_zero, cgCurvatureMatrix_zero_one,
        cgCurvatureRhs_zero, cgCurvatureRhs_one]
      have hrn00 : rnBinade p ((1 + 2 * u) * (1 - u)) = 1 := by
        rw [show (1 + 2 * u) * (1 - u) = 1 + (u - 2 * u ^ 2) by ring]
        exact rnBinade_one_add_eq_one_of_le hp (by nlinarith) (by nlinarith)
      have hin00 : InNormalRange p eMin eMax ((1 + 2 * u) * (1 - u)) :=
        hnorm_in _ (by rw [abs_of_pos (by nlinarith)]; nlinarith)
          (by rw [hrn00, abs_one]; linarith)
      rw [hfl _ hin00, show (-1 : ℝ) * 1 = -1 by ring,
        hfl (-1) (h1_norm.neg.inNormalRange hp1), hrn00, rnBinade_neg, rnBinade_one hp1,
        add_neg_cancel, hfl0, rnBinade_zero]
    · dsimp only
      simp only [Fin.mk_one, A_u, b_u, cgCurvatureMatrix_one_zero, cgCurvatureMatrix_one_one,
        cgCurvatureRhs_zero, cgCurvatureRhs_one, neg_one_mul, mul_one]
      rw [hfl _ (h1mu_norm.neg.inNormalRange hp1), hfl _ (h1mu_norm.inNormalRange hp1),
        rnBinade_neg, rnBinade_eq_self_of_isBinaryFloat hp1 h1mu_norm.isBinaryFloat,
        neg_add_cancel, hfl0, rnBinade_zero]
  rw [hmul_eq, hmul_rn]
  have hden_eq : flDotOp fl 0 b_u = 0 := by rw [flDotOp_fin_two]; simp [hfl0]
  have hnum_eq : flDotOp fl b_u b_u = flDotOp (rnBinade p) b_u b_u := by
    rw [flDotOp_fin_two, flDotOp_fin_two]
    simp only [b_u, cgCurvatureRhs_zero, cgCurvatureRhs_one, mul_one]
    have hsq_rn : rnBinade p ((1 - u) * (1 - u)) = 1 - 2 * u := by
      rw [show (1 - u) * (1 - u) = (1 - 2 * u) + u ^ 2 by ring]
      refine rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp hp1 (-1)
        (isBinaryFloat_one_sub_two_unitRoundoff hp) (by norm_num; linarith) (by norm_num; linarith)
        (sq_nonneg u) ?_
      have hu_sq : u ^ 2 = (2 : ℝ) ^ (-2 * (p : ℤ)) := by
        change (unitRoundoff p) ^ 2 = _
        rw [sq, unitRoundoff_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      rw [hu_sq]
      exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hin_sq : InNormalRange p eMin eMax ((1 - u) * (1 - u)) :=
      hnorm_in _ (by rw [abs_of_pos (by nlinarith)]; nlinarith)
        (by rw [hsq_rn, abs_of_pos (by linarith)]; linarith)
    rw [hfl _ hin_sq, hfl 1 (h1_norm.inNormalRange hp1), hsq_rn, rnBinade_one hp1]
    have hin_sum : InNormalRange p eMin eMax (1 - 2 * u + 1) := by
      refine hnorm_in _ (by rw [abs_of_pos (by linarith)]; linarith) ?_
      have heq : 1 - 2 * u + 1 = 2 - machineEps p := by rw [hmeps]; ring
      have h2f : IsBinaryFloat p (2 - machineEps p) := by
        rw [show 2 - machineEps p = (1 - u) * (2 : ℝ) ^ (1 : ℤ) by rw [hmeps]; norm_num; ring,
          ← rnBinade_eq_self_iff hp1, rnBinade_mul_zpow_two,
          rnBinade_eq_self_of_isBinaryFloat hp1 h1mu_norm.isBinaryFloat]
      rw [heq, rnBinade_eq_self_of_isBinaryFloat hp1 h2f, abs_of_pos (by linarith)]
    exact hfl _ hin_sum
  exact ⟨hA_norm, hb_norm, hinit, rfl, hden_eq, by rwa [hnum_eq]⟩

/-- Predicate that Hestenes–Stiefel CG in accumulation order `σ` executes `k` steps from `(b, x0)`
without encountering a zero division denominator at any active (`r_j ≠ 0`) step `j < k`. -/
def HscgNoBreakdown (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (k : ℕ) : Prop :=
  ∀ j < k,
    let s := hscgIter fl σ A b x0 j
    s.2.1 ≠ 0 →
      flDotPermOp fl σ (flMulVecPermOp fl σ A s.2.2) s.2.2 ≠ 0 ∧
        flDotPermOp fl σ s.2.1 s.2.1 ≠ 0

theorem hscgNoBreakdown_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (k : ℕ) :
    HscgNoBreakdown fl σ A b x0 k =
      (∀ j < k,
        let s := hscgIter fl σ A b x0 j
        s.2.1 ≠ 0 →
          flDotPermOp fl σ (flMulVecPermOp fl σ A s.2.2) s.2.2 ≠ 0 ∧
            flDotPermOp fl σ s.2.1 s.2.1 ≠ 0) := by rfl

@[simp] theorem hscgNoBreakdown_zero (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    HscgNoBreakdown fl σ A b x0 0 := by
  intro j hj; omega

/-- Worst-case condition-number bit lower bound: if precision `p ≥ 2` guarantees that for every
representable `2 × 2` SPD system `(A, b)` with `Matrix.l2CondNumber A ≤ K` (`K ≥ 1`), the
left-to-right nonfused CG recurrence from `x_0 = 0` produces a breakdown-free iterate achieving
`relBackwardError A b x_k ≤ ε` (`0 < ε < 1`), then `(81 / 8) * 2 ^ p > K` and
`(p : ℝ) > Real.logb 2 K - Real.logb 2 (81 / 8)`. -/
theorem cg_curvature_bit_lower_bound {p : ℕ} (hp : 2 ≤ p) {ε K : ℝ}
    (_hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K)
    (hGuarantee : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      (∀ i j, IsBinaryFloat p (A i j)) → (∀ i, IsBinaryFloat p (b i)) →
      A.PosDef → Matrix.l2CondNumber A ≤ K →
      ∃ k : ℕ, HscgNoBreakdown (rnBinade p) (Equiv.refl (Fin 2)) A b 0 k ∧
        relBackwardError A (WithLp.toLp 2 b)
          (WithLp.toLp 2 (hscgIter (rnBinade p) (Equiv.refl (Fin 2)) A b 0 k).1) ≤ ε) :
    (81 / 8 : ℝ) * (2 : ℝ) ^ p > K ∧ (p : ℝ) > Real.logb 2 K - Real.logb 2 (81 / 8) := by
  have hpow_gt : K < (81 / 8 : ℝ) * (2 : ℝ) ^ p := by
    by_contra hle
    push Not at hle
    obtain ⟨hA_f, hb_f, hA_pos, _, hcond_le⟩ := cg_curvature_loss_posDef_and_cond hp
    have h81_eq : 81 / (8 * unitRoundoff p) = (81 / 8 : ℝ) * (2 : ℝ) ^ p := by
      rw [unitRoundoff_def, zpow_neg, zpow_natCast]
      have h2ne : (2 : ℝ) ^ p ≠ 0 := by positivity
      field_simp [h2ne]
    have hcond_K : Matrix.l2CondNumber (cgCurvatureMatrix p) ≤ K :=
      hcond_le.trans (h81_eq ▸ hle)
    obtain ⟨hinit, _, _, hden0, _, _, hrel0⟩ := cg_curvature_loss_zero_denom hp
    obtain ⟨k, hnobrk, herr⟩ :=
      hGuarantee (cgCurvatureMatrix p) (cgCurvatureRhs p) hA_f hb_f hA_pos hcond_K
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [hscgIter_zero] at herr
      have hzero_lp : (WithLp.toLp 2 (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
      rw [hzero_lp, hrel0] at herr
      linarith
    · have hstep0 := hnobrk 0 hk_pos
      simp only [hscgIter_zero, hinit, flDotPermOp_refl, flMulVecPermOp_refl] at hstep0
      have hb_ne : cgCurvatureRhs p ≠ 0 := fun h ↦ by
        have h1 := congrFun h 1; simp at h1
      exact (hstep0 hb_ne).1 hden0
  refine ⟨hpow_gt, ?_⟩
  have hK_pos : 0 < K := by linarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hK_pos hpow_gt
  rw [Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  linarith

private lemma rnBinade_six_round_bound (z : ℝ) : |rnBinade 6 z - z| ≤ (1 / 64 : ℝ) * |z| := by
  obtain ⟨δ, hδ_le, hδ_eq⟩ := (isFloatRound_iff (unitRoundoff 6) z (rnBinade 6 z)).mp
    (isFloatRound_rnBinade 6 z)
  have hu : unitRoundoff 6 = 1 / 64 := by norm_num [unitRoundoff_def]
  rw [hδ_eq, show z * (1 + δ) - z = δ * z by ring, abs_mul]
  rw [hu] at hδ_le
  exact mul_le_mul_of_nonneg_right hδ_le (abs_nonneg z)

private lemma abs_double_round_mul_sub_le {c x : ℝ} (hc : 0 < c) :
    |rnBinade 6 (rnBinade 6 (c * x) * x) - c * x ^ 2| ≤ (3 / 64 : ℝ) * (c * x ^ 2) := by
  have h1 := rnBinade_six_round_bound (c * x)
  have h2 := rnBinade_six_round_bound (rnBinade 6 (c * x) * x)
  have hmul : |rnBinade 6 (c * x) * x - c * x ^ 2| ≤ (1 / 64 : ℝ) * (c * x ^ 2) := by
    calc |rnBinade 6 (c * x) * x - c * x ^ 2|
        = |rnBinade 6 (c * x) - c * x| * |x| := by rw [← abs_mul]; congr 1; ring
      _ ≤ (1 / 64 : ℝ) * |c * x| * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
      _ = (1 / 64 : ℝ) * (c * x ^ 2) := by
          rw [abs_mul, abs_of_pos hc]; ring_nf; rw [sq_abs]
  have habs_val : |rnBinade 6 (c * x) * x| ≤ (65 / 64 : ℝ) * (c * x ^ 2) := by
    have := abs_le.mp hmul
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have h2_le : |rnBinade 6 (rnBinade 6 (c * x) * x) - rnBinade 6 (c * x) * x| ≤
      (65 / 4096 : ℝ) * (c * x ^ 2) := by
    calc |rnBinade 6 (rnBinade 6 (c * x) * x) - rnBinade 6 (c * x) * x|
        ≤ (1 / 64 : ℝ) * |rnBinade 6 (c * x) * x| := h2
      _ ≤ (1 / 64 : ℝ) * ((65 / 64 : ℝ) * (c * x ^ 2)) := by gcongr
      _ = (65 / 4096 : ℝ) * (c * x ^ 2) := by ring
  have htri : |rnBinade 6 (rnBinade 6 (c * x) * x) - c * x ^ 2| ≤
      |rnBinade 6 (rnBinade 6 (c * x) * x) - rnBinade 6 (c * x) * x| +
        |rnBinade 6 (c * x) * x - c * x ^ 2| := by
    have h := abs_add_le (rnBinade 6 (rnBinade 6 (c * x) * x) - rnBinade 6 (c * x) * x)
      (rnBinade 6 (c * x) * x - c * x ^ 2)
    rwa [sub_add_sub_cancel] at h
  nlinarith [sq_nonneg x]

/-- Non-vacuity witness for `cg_curvature_bit_lower_bound`: at `(p, K, ε) = (6, 1, 1 / 2)`, every
representable `2 × 2` SPD system `(A, b)` with `Matrix.l2CondNumber A ≤ 1` satisfies the universal
breakdown-free CG convergence hypothesis of `cg_curvature_bit_lower_bound`. -/
theorem cg_curvature_bit_lower_hypothesis_nonvacuous :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      (∀ i j, IsBinaryFloat 6 (A i j)) → (∀ i, IsBinaryFloat 6 (b i)) →
      A.PosDef → Matrix.l2CondNumber A ≤ 1 →
      ∃ k : ℕ, HscgNoBreakdown (rnBinade 6) (Equiv.refl (Fin 2)) A b 0 k ∧
        relBackwardError A (WithLp.toLp 2 b)
          (WithLp.toLp 2 (hscgIter (rnBinade 6) (Equiv.refl (Fin 2)) A b 0 k).1) ≤ 1 / 2 := by
  intro A b _ hb_f hA hcond
  let c := hA.isHermitian.minEigenvalue
  have hc_pos : 0 < c := hA.minEigenvalue_pos
  have hmax_eq : hA.isHermitian.maxEigenvalue = c := by
    have hge := hA.isHermitian.minEigenvalue_le_maxEigenvalue
    have hle1 : hA.isHermitian.maxEigenvalue / c ≤ 1 := by
      rwa [← l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA]
    linarith [(div_le_one hc_pos).mp hle1]
  have hA_eq : A = c • 1 := by
    have hnorm0 : ‖A - c • 1‖ = 0 := by
      let bA := hA.isHermitian.eigenvectorBasis
      have hzero_bA : ∀ i : Fin 2, (A - c • 1).toEuclideanLin (bA i) = 0 := fun i ↦ by
        have hi_eq : hA.isHermitian.eigenvalues i = c :=
          le_antisymm ((hA.isHermitian.eigenvalues_le_maxEigenvalue i).trans_eq hmax_eq)
            (hA.isHermitian.minEigenvalue_le_eigenvalues i)
        have hAb : A.toEuclideanLin (bA i) = c • bA i := by
          rw [← hi_eq]
          exact WithLp.ofLp_injective 2 (hA.isHermitian.mulVec_eigenvectorBasis i)
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hAb]
        have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (bA i) = bA i := by
          apply WithLp.ofLp_injective 2
          change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (bA i).ofLp = (bA i).ofLp
          rw [Matrix.one_mulVec]
        rw [hone, sub_self]
      have hall0 : ∀ x : EuclideanSpace ℝ (Fin 2), (A - c • 1).toEuclideanLin x = 0 := fun x ↦ by
        rw [← bA.sum_repr x, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hzero_bA i, smul_zero]
      have hop0 : ‖A - c • 1‖ ≤ 0 := by
        let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
          LinearMap.toContinuousLinearMap (A - c • 1)
        refine T.opNorm_le_bound le_rfl fun x ↦ ?_
        have hx0 : T x = 0 := hall0 x
        simp [hx0]
      exact le_antisymm hop0 (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨0, hscgNoBreakdown_zero _ _ _ _ _, ?_⟩
    simp [relBackwardError_def, Matrix.normwiseBackwardError_def]
  · have hp1 : (1 : ℕ) ≤ 6 := by omega
    have hr0 : hscgInitRes (rnBinade 6) (Equiv.refl (Fin 2)) A b 0 = b := by
      rw [hscgInitRes_def, flMulVecPermOp_refl]
      ext i
      have hm0 : flMulVecOp (rnBinade 6) A 0 i = 0 := by
        rw [flMulVecOp_apply, flDotOp_fin_two]; simp [rnBinade_zero]
      rw [flSubVecOp_apply, hm0, sub_zero]
      exact rnBinade_eq_self_of_isBinaryFloat hp1 (hb_f i)
    have hq_coord : ∀ i : Fin 2, flMulVecOp (rnBinade 6) A b i = rnBinade 6 (c * b i) := by
      intro i
      rw [hA_eq, flMulVecOp_apply, flDotOp_fin_two]
      fin_cases i
      · change rnBinade 6 (rnBinade 6 ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 * b 0) +
            rnBinade 6 ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 * b 1)) = rnBinade 6 (c * b 0)
        simp [rnBinade_zero, rnBinade_idem hp1]
      · change rnBinade 6 (rnBinade 6 ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 * b 0) +
            rnBinade 6 ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 * b 1)) = rnBinade 6 (c * b 1)
        simp [rnBinade_zero, rnBinade_idem hp1]
    set b_sq := b 0 ^ 2 + b 1 ^ 2
    have hb_sq_pos : 0 < b_sq := by
      by_contra hle; push Not at hle
      have hb00 : b 0 = 0 := by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
      have hb10 : b 1 = 0 := by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
      exact hb0 (by ext i; fin_cases i <;> assumption)
    -- Bound `rr = flDotOp (rnBinade 6) b b`
    have hrr_err : |flDotOp (rnBinade 6) b b - b_sq| ≤ (3 / 64 : ℝ) * b_sq := by
      rw [flDotOp_fin_two]
      have h0 : |rnBinade 6 (b 0 * b 0) - b 0 ^ 2| ≤ (1 / 64 : ℝ) * b 0 ^ 2 := by
        simpa [sq, abs_of_nonneg (mul_self_nonneg (b 0))] using rnBinade_six_round_bound (b 0 * b 0)
      have h1 : |rnBinade 6 (b 1 * b 1) - b 1 ^ 2| ≤ (1 / 64 : ℝ) * b 1 ^ 2 := by
        simpa [sq, abs_of_nonneg (mul_self_nonneg (b 1))] using rnBinade_six_round_bound (b 1 * b 1)
      have hsum_err : |rnBinade 6 (b 0 * b 0) + rnBinade 6 (b 1 * b 1) - b_sq| ≤
          (1 / 64 : ℝ) * b_sq := by
        have := abs_le.mp h0; have := abs_le.mp h1
        rw [abs_le]; constructor <;> linarith
      have hsum_abs : |rnBinade 6 (b 0 * b 0) + rnBinade 6 (b 1 * b 1)| ≤ (65 / 64 : ℝ) * b_sq := by
        have := abs_le.mp hsum_err; rw [abs_le]; constructor <;> linarith
      have hs := (rnBinade_six_round_bound _).trans
        (mul_le_mul_of_nonneg_left hsum_abs (by norm_num))
      have := abs_le.mp hsum_err; have := abs_le.mp hs
      rw [abs_le]; constructor <;> linarith
    -- Bound `qp = flDotOp (rnBinade 6) (flMulVecOp (rnBinade 6) A b) b`
    have hqp_err : |flDotOp (rnBinade 6) (flMulVecOp (rnBinade 6) A b) b - c * b_sq| ≤
        (5 / 64 : ℝ) * (c * b_sq) := by
      rw [flDotOp_fin_two, hq_coord 0, hq_coord 1]
      have ht0 := abs_double_round_mul_sub_le (x := b 0) hc_pos
      have ht1 := abs_double_round_mul_sub_le (x := b 1) hc_pos
      have hsum_err : |rnBinade 6 (rnBinade 6 (c * b 0) * b 0) +
          rnBinade 6 (rnBinade 6 (c * b 1) * b 1) - c * b_sq| ≤ (3 / 64 : ℝ) * (c * b_sq) := by
        have := abs_le.mp ht0; have := abs_le.mp ht1
        rw [abs_le]; constructor <;> linarith
      have hsum_abs : |rnBinade 6 (rnBinade 6 (c * b 0) * b 0) +
          rnBinade 6 (rnBinade 6 (c * b 1) * b 1)| ≤ (67 / 64 : ℝ) * (c * b_sq) := by
        have := abs_le.mp hsum_err
        rw [abs_le]; constructor <;> linarith [mul_pos hc_pos hb_sq_pos]
      have hs := (rnBinade_six_round_bound _).trans
        (mul_le_mul_of_nonneg_left hsum_abs (by norm_num))
      have := abs_le.mp hsum_err; have := abs_le.mp hs
      rw [abs_le]; constructor <;> linarith [mul_pos hc_pos hb_sq_pos]
    set rr := flDotOp (rnBinade 6) b b
    set qp := flDotOp (rnBinade 6) (flMulVecOp (rnBinade 6) A b) b
    have hqp_lo : (59 / 64 : ℝ) * (c * b_sq) ≤ qp := by linarith [(abs_le.mp hqp_err).1]
    have hqp_hi : qp ≤ (69 / 64 : ℝ) * (c * b_sq) := by linarith [(abs_le.mp hqp_err).2]
    have hqp_pos : 0 < qp := lt_of_lt_of_le (by positivity) hqp_lo
    have hrr_lo : (61 / 64 : ℝ) * b_sq ≤ rr := by linarith [(abs_le.mp hrr_err).1]
    have hrr_hi : rr ≤ (67 / 64 : ℝ) * b_sq := by linarith [(abs_le.mp hrr_err).2]
    have hrr_pos : 0 < rr := lt_of_lt_of_le (by positivity) hrr_lo
    refine ⟨1, ?_, ?_⟩
    · rw [hscgNoBreakdown_def]
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      dsimp only
      intro _
      simpa only [hscgIter_zero, hr0, flDotPermOp_refl, flMulVecPermOp_refl] using
        ⟨hqp_pos.ne', hrr_pos.ne'⟩
    · set a0 := rnBinade 6 (rr / qp)
      have ha0_bounds : (4 / 5 : ℝ) ≤ c * a0 ∧ c * a0 ≤ 6 / 5 := by
        have hdiv_lo : (61 / 69 : ℝ) ≤ c * (rr / qp) := by
          rw [← mul_div_assoc, le_div_iff₀ hqp_pos]; nlinarith
        have hdiv_hi : c * (rr / qp) ≤ 67 / 59 := by
          rw [← mul_div_assoc, div_le_iff₀ hqp_pos]; nlinarith
        have hdr := rnBinade_six_round_bound (rr / qp)
        rw [abs_of_nonneg (div_nonneg hrr_pos.le hqp_pos.le)] at hdr
        have hdr1 := mul_le_mul_of_nonneg_left (abs_le.mp hdr).1 hc_pos.le
        have hdr2 := mul_le_mul_of_nonneg_left (abs_le.mp hdr).2 hc_pos.le
        constructor <;> nlinarith
      have hx1_eq : (hscgIter (rnBinade 6) (Equiv.refl (Fin 2)) A b 0 1).1 =
          fun i ↦ rnBinade 6 (a0 * b i) := by
        rw [hscgIter_succ, hscgIter_zero, hr0, hscgStep_of_ne_zero _ _ _ _ _ hb0,
          hscgStepRaw_fst, hscgAlpha_def]
        simp only [flDotPermOp_refl, flMulVecPermOp_refl]
        ext i
        rw [flAxpyOp_apply, Pi.zero_apply, zero_add]
        exact rnBinade_idem hp1 _
      have hcoord_res : ∀ i : Fin 2, |b i - c * rnBinade 6 (a0 * b i)| ≤ (1 / 4 : ℝ) * |b i| := by
        intro i
        have hmi := rnBinade_six_round_bound (a0 * b i)
        have ha0_pos : 0 < a0 := pos_of_mul_pos_right (by linarith [ha0_bounds.1]) hc_pos.le
        rw [show b i - c * rnBinade 6 (a0 * b i) =
            (1 - c * a0) * b i - c * (rnBinade 6 (a0 * b i) - a0 * b i) by ring]
        calc |(1 - c * a0) * b i - c * (rnBinade 6 (a0 * b i) - a0 * b i)|
            ≤ |(1 - c * a0) * b i| + |c * (rnBinade 6 (a0 * b i) - a0 * b i)| := abs_sub _ _
          _ = |1 - c * a0| * |b i| + c * |rnBinade 6 (a0 * b i) - a0 * b i| := by
              rw [abs_mul, abs_mul, abs_of_pos hc_pos]
          _ ≤ (1 / 5 : ℝ) * |b i| + c * ((1 / 64 : ℝ) * (a0 * |b i|)) := by
              have habs_ca : |1 - c * a0| ≤ 1 / 5 := by
                rw [abs_le]; constructor <;> linarith [ha0_bounds.1, ha0_bounds.2]
              gcongr
              simpa [abs_mul, abs_of_pos ha0_pos] using hmi
          _ ≤ (1 / 4 : ℝ) * |b i| := by nlinarith [abs_nonneg (b i), ha0_bounds.2]
      let bE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 b
      let x1E : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 (hscgIter (rnBinade 6) (Equiv.refl (Fin 2)) A b 0 1).1
      have hres_sq : ‖bE - A.toEuclideanLin x1E‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖bE‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
        have hsum_eq : ∑ i : Fin 2, ‖(bE - A.toEuclideanLin x1E).ofLp i‖ ^ 2 =
            (b 0 - c * rnBinade 6 (a0 * b 0)) ^ 2 + (b 1 - c * rnBinade 6 (a0 * b 1)) ^ 2 := by
          have hx1E_eq : x1E = WithLp.toLp 2 (fun i ↦ rnBinade 6 (a0 * b i)) := by
            simp only [x1E, hx1_eq]
          rw [hx1E_eq, Fin.sum_univ_two]
          simp [bE, hA_eq, Real.norm_eq_abs, sq_abs]
        have hbE_eq : ∑ i : Fin 2, ‖bE.ofLp i‖ ^ 2 = b 0 ^ 2 + b 1 ^ 2 := by
          rw [Fin.sum_univ_two]; simp [bE, Real.norm_eq_abs, sq_abs]
        rw [hsum_eq, hbE_eq]
        have hc0 := pow_le_pow_left₀ (abs_nonneg _) (hcoord_res 0) 2
        have hc1 := pow_le_pow_left₀ (abs_nonneg _) (hcoord_res 1) 2
        rw [sq_abs, mul_pow, sq_abs] at hc0 hc1
        nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
      have hres_norm : ‖bE - A.toEuclideanLin x1E‖ ≤ (1 / 2 : ℝ) * ‖bE‖ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hres_sq
      have hbE_ne : bE ≠ 0 := fun h ↦ hb0 (by simpa [bE] using congrArg WithLp.ofLp h)
      have hden_pos : 0 < ‖A‖ * ‖x1E‖ + ‖bE‖ := by
        linarith [mul_nonneg (norm_nonneg A) (norm_nonneg x1E), norm_pos_iff.mpr hbE_ne]
      rw [relBackwardError_of_pos A bE x1E hden_pos, div_le_iff₀ hden_pos]
      linarith [mul_nonneg (norm_nonneg A) (norm_nonneg x1E)]

end CgCurvatureLoss

/-! ### Uniform polynomial smallness on disjoint spectral intervals -/

section DisjointSpectralIntervals

/-- Separation radius threshold `min(λ_0, (1 / 2) * min_{j < n - 1} (λ_{j+1} - λ_j))` ensuring that
closed `δ`-intervals around `λ_0 < λ_1 < ... < λ_{n-1}` are positive and pairwise disjoint. -/
noncomputable def spectralClusterRadiusBound {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ) : ℝ :=
  min (lam ⟨0, by omega⟩)
    ((1 / 2 : ℝ) * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin (n - 1) ↦ lam ⟨j.val + 1, by omega⟩ - lam ⟨j.val, by omega⟩))

theorem spectralClusterRadiusBound_def {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ) :
    spectralClusterRadiusBound hn lam =
      min (lam ⟨0, by omega⟩)
        ((1 / 2 : ℝ) * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j : Fin (n - 1) ↦ lam ⟨j.val + 1, by omega⟩ - lam ⟨j.val, by omega⟩)) := by rfl

/-- Union `⋃ j : Fin n, [lam j - δ, lam j + δ]` of closed `δ`-intervals around `lam`. -/
def spectralClusterSet {n : ℕ} (lam : Fin n → ℝ) (δ : ℝ) : Set ℝ :=
  ⋃ j : Fin n, Set.Icc (lam j - δ) (lam j + δ)

theorem spectralClusterSet_def {n : ℕ} (lam : Fin n → ℝ) (δ : ℝ) :
    spectralClusterSet lam δ = ⋃ j : Fin n, Set.Icc (lam j - δ) (lam j + δ) := by rfl

@[simp, grind =] theorem mem_spectralClusterSet_iff {n : ℕ} {lam : Fin n → ℝ} {δ x : ℝ} :
    x ∈ spectralClusterSet lam δ ↔ ∃ j : Fin n, x ∈ Set.Icc (lam j - δ) (lam j + δ) :=
  Set.mem_iUnion

/-- The `n + 1` Lagrange interpolation nodes `x_0 = 0` and `x_{j+1} = lam j` (`j : Fin n`). -/
def lagrangeZeroSpecNodes {n : ℕ} (lam : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases 0 lam

theorem lagrangeZeroSpecNodes_def {n : ℕ} (lam : Fin n → ℝ) :
    lagrangeZeroSpecNodes lam = Fin.cases 0 lam := by rfl

@[simp, grind =] theorem lagrangeZeroSpecNodes_zero {n : ℕ} (lam : Fin n → ℝ) :
    lagrangeZeroSpecNodes lam 0 = 0 := by rfl

@[simp, grind =] theorem lagrangeZeroSpecNodes_succ {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    lagrangeZeroSpecNodes lam j.succ = lam j := by rfl

/-- Lebesgue-type factor `Λ(δ) = 1 + ∑ j : Fin n, |ℓ_{j+1}(λ_{n-1} + δ)|` at the right endpoint
`λ_{n-1} + δ` of the largest spectral interval. -/
noncomputable def intervalLebesgueFactor {n : ℕ} [NeZero n] (lam : Fin n → ℝ) (δ : ℝ) : ℝ :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  1 + ∑ j : Fin n,
    |(Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).eval (lam last + δ)|

theorem intervalLebesgueFactor_def {n : ℕ} [NeZero n] (lam : Fin n → ℝ) (δ : ℝ) :
    intervalLebesgueFactor lam δ =
      1 + ∑ j : Fin n,
        |(Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).eval
          (lam ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ + δ)| := by rfl

private lemma injOn_lagrangeZeroSpecNodes {n : ℕ} [NeZero n] {lam : Fin n → ℝ}
    (hlam0 : 0 < lam ⟨0, NeZero.pos n⟩) (hmono : StrictMono lam) :
    Set.InjOn (lagrangeZeroSpecNodes lam) (Finset.univ : Finset (Fin (n + 1))) := by
  have hstrict : StrictMono (lagrangeZeroSpecNodes lam) := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact False.elim (lt_irrefl _ hab)
      | succ j =>
        simp only [lagrangeZeroSpecNodes_zero, lagrangeZeroSpecNodes_succ]
        rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hj_pos
        · rwa [show j = ⟨0, NeZero.pos n⟩ from Fin.ext hj0.symm]
        · exact hlam0.trans (hmono (show (⟨0, NeZero.pos n⟩ : Fin n) < j from hj_pos))
    | succ i =>
      cases b using Fin.cases with
      | zero => exact False.elim (Nat.not_lt_zero _ hab)
      | succ j =>
        simp only [lagrangeZeroSpecNodes_succ]
        exact hmono (Fin.succ_lt_succ_iff.mp hab)
  exact hstrict.injective.injOn

private lemma eval_lagrange_basis_zero {n : ℕ} [NeZero n] {lam : Fin n → ℝ}
    (hlam0 : 0 < lam ⟨0, NeZero.pos n⟩) (hmono : StrictMono lam) (x : ℝ) :
    (Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) 0).eval x =
      ∏ j : Fin n, (1 - x / lam j) := by
  have hlam_pos : ∀ j : Fin n, 0 < lam j := fun j ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hj_pos
    · rwa [show j = ⟨0, NeZero.pos n⟩ from Fin.ext hj0.symm]
    · exact hlam0.trans (hmono (show (⟨0, NeZero.pos n⟩ : Fin n) < j from hj_pos))
  let P : ℝ[X] := ∏ j : Fin n, (1 - Polynomial.C (lam j)⁻¹ * Polynomial.X)
  have hP_eval : ∀ t : ℝ, P.eval t = ∏ j : Fin n, (1 - t / lam j) := fun t ↦ by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have heq_poly : Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) 0 = P := by
    have hinj := injOn_lagrangeZeroSpecNodes hlam0 hmono
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ) hinj ?_ ?_ ?_
    · rw [Lagrange.degree_basis hinj (Finset.mem_univ 0), Finset.card_fin]
      exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
    · have hnat : P.natDegree ≤ n := by
        refine (Polynomial.natDegree_prod_le Finset.univ
          (fun j : Fin n ↦ 1 - Polynomial.C (lam j)⁻¹ * Polynomial.X)).trans ?_
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            (1 - Polynomial.C (lam j)⁻¹ * Polynomial.X).natDegree ≤ 1 := fun j _ ↦ by
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          simp [Polynomial.natDegree_C_mul_X _ (inv_ne_zero (hlam_pos j).ne')]
        exact (Finset.sum_le_sum hterm).trans (by simp)
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnat)).trans_lt
        (by rw [Finset.card_fin]; exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega)))
    · intro i _
      refine Fin.cases ?_ ?_ i
      · rw [Lagrange.eval_basis_self hinj (Finset.mem_univ 0), lagrangeZeroSpecNodes_zero,
          hP_eval 0]
        simp
      · intro j
        rw [Lagrange.eval_basis_of_ne (Fin.succ_ne_zero j).symm (Finset.mem_univ _),
          lagrangeZeroSpecNodes_succ, hP_eval (lam j)]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [(hlam_pos j).ne'])).symm
  rw [heq_poly, hP_eval]

private lemma abs_eval_lagrange_basis_zero_right {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hlam0 : 0 < lam ⟨0, by omega⟩) (hmono : StrictMono lam) {δ : ℝ} (hδ_pos : 0 < δ) :
    have : NeZero n := ⟨by omega⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    |(Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) 0).eval (lam last + δ)| =
      (δ / lam last) * ∏ j : Fin (n - 1), ((lam last + δ) / lam ⟨j.val, by omega⟩ - 1) := by
  have : NeZero n := ⟨by omega⟩
  dsimp only
  set last : Fin n := ⟨n - 1, by omega⟩
  have hlam_pos : ∀ j : Fin n, 0 < lam j := fun j ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hj_pos
    · rwa [show j = ⟨0, by omega⟩ from Fin.ext hj0.symm]
    · exact hlam0.trans (hmono (show (⟨0, by omega⟩ : Fin n) < j from hj_pos))
  rw [eval_lagrange_basis_zero hlam0 hmono (lam last + δ), Finset.abs_prod]
  have hterm : ∀ j : Fin n, |1 - (lam last + δ) / lam j| = (lam last + δ) / lam j - 1 := fun j ↦ by
    have hj_le : lam j ≤ lam last := by
      rcases eq_or_lt_of_le (show j.val ≤ n - 1 by omega) with heq | hlt
      · rw [show j = last from Fin.ext heq]
      · exact (hmono (show j < last from hlt)).le
    have hgt1 : 1 < (lam last + δ) / lam j := (one_lt_div (hlam_pos j)).mpr (by linarith)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt1)]
  simp_rw [hterm]
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
  have hlast_term : (lam last + δ) / lam (e (Fin.last (n - 1))) - 1 = δ / lam last := by
    have he_last : e (Fin.last (n - 1)) = last := Fin.ext (by simp [e, last])
    rw [he_last]; field_simp [(hlam_pos last).ne']; ring
  have hinit_prod : (∏ j : Fin (n - 1), ((lam last + δ) / lam (e j.castSucc) - 1)) =
      ∏ j : Fin (n - 1), ((lam last + δ) / lam ⟨j.val, by omega⟩ - 1) :=
    Finset.prod_congr rfl fun j _ ↦ by
      have hej : e j.castSucc = ⟨j.val, by omega⟩ := Fin.ext (by simp [e])
      rw [hej]
  rw [hlast_term, hinit_prod, mul_comm]

/-- Uniform smallness lower bound on disjoint spectral intervals: for `2 ≤ n`, strictly increasing
positive eigenvalues `lam`, and `0 < δ < spectralClusterRadiusBound hn lam`:
1. the cluster intervals `[lam j - δ, lam j + δ]` lie strictly in `(0, ∞)` and are pairwise
   disjoint;
2. for every polynomial `q : ℝ[X]` of degree at most `n` with `q(0) = 1`, `max_{x ∈ E} |q(x)|` is
   attained by `sSup ((fun x ↦ |q.eval x|) '' E)` and bounded below by
   `|ℓ_0(λ_{n-1} + δ)| / Λ(δ)`;
3. this lower bound equals
   `(δ / (λ_{n-1} * Λ(δ))) * ∏ j : Fin (n - 1), ((λ_{n-1} + δ) / λ_j - 1)`. -/
theorem uniform_smallness_disjoint_intervals {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hlam0 : 0 < lam ⟨0, by omega⟩) (hmono : StrictMono lam)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < spectralClusterRadiusBound hn lam) :
    have : NeZero n := ⟨by omega⟩
    let E := spectralClusterSet lam δ
    let last : Fin n := ⟨n - 1, by omega⟩
    let l0 := Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) 0
    (∀ x ∈ E, 0 < x) ∧
      Pairwise (Function.onFun Disjoint (fun j : Fin n ↦ Set.Icc (lam j - δ) (lam j + δ))) ∧
      (|l0.eval (lam last + δ)| / intervalLebesgueFactor lam δ =
        (δ / (lam last * intervalLebesgueFactor lam δ)) *
          ∏ j : Fin (n - 1), ((lam last + δ) / lam ⟨j.val, by omega⟩ - 1)) ∧
      ∀ q : ℝ[X], q.natDegree ≤ n → q.eval 0 = 1 →
        IsGreatest ((fun x ↦ |q.eval x|) '' E) (sSup ((fun x ↦ |q.eval x|) '' E)) ∧
          |l0.eval (lam last + δ)| / intervalLebesgueFactor lam δ ≤
            sSup ((fun x ↦ |q.eval x|) '' E) := by
  have : NeZero n := ⟨by omega⟩
  dsimp only
  set E := spectralClusterSet lam δ
  set last : Fin n := ⟨n - 1, by omega⟩
  set l0 := Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) 0
  rw [spectralClusterRadiusBound_def, lt_min_iff] at hδ_lt
  obtain ⟨hδ_lam0, hδ_gap⟩ := hδ_lt
  have hpos_E : ∀ x ∈ E, 0 < x := by
    intro x hx
    rw [mem_spectralClusterSet_iff] at hx
    obtain ⟨j, hj1, _⟩ := hx
    have hlam_ge : lam ⟨0, by omega⟩ ≤ lam j := by
      rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hj_pos
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0.symm]
      · exact (hmono (show (⟨0, by omega⟩ : Fin n) < j from hj_pos)).le
    linarith
  have hgap_adj : ∀ j : Fin (n - 1),
      2 * δ < lam ⟨j.val + 1, by omega⟩ - lam ⟨j.val, by omega⟩ := fun j ↦ by
    have hle := Finset.inf'_le
      (f := fun i : Fin (n - 1) ↦ lam ⟨i.val + 1, by omega⟩ - lam ⟨i.val, by omega⟩)
      (Finset.mem_univ j)
    linarith
  have hdisj : Pairwise
      (Function.onFun Disjoint (fun j : Fin n ↦ Set.Icc (lam j - δ) (lam j + δ))) := by
    have hlt_wlog : ∀ {a b : Fin n}, a < b →
        Disjoint (Set.Icc (lam a - δ) (lam a + δ)) (Set.Icc (lam b - δ) (lam b + δ)) := by
      intro a b hab
      rw [Set.disjoint_iff]
      rintro x ⟨⟨_, hxa⟩, ⟨hxb, _⟩⟩
      have hadj := hgap_adj ⟨a.val, by omega⟩
      have hle_b : lam ⟨a.val + 1, by omega⟩ ≤ lam b :=
        hmono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hab))
      linarith
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hlt_wlog hlt
    · exact (hlt_wlog hgt).symm
  have hprod_formula : |l0.eval (lam last + δ)| / intervalLebesgueFactor lam δ =
      (δ / (lam last * intervalLebesgueFactor lam δ)) *
        ∏ j : Fin (n - 1), ((lam last + δ) / lam ⟨j.val, by omega⟩ - 1) := by
    rw [abs_eval_lagrange_basis_zero_right hn hlam0 hmono hδ_pos]; ring
  refine ⟨hpos_E, hdisj, hprod_formula, fun q hq_deg hq0 ↦ ?_⟩
  have hE_comp : IsCompact E := isCompact_iUnion fun _ ↦ isCompact_Icc
  have hE_ne : E.Nonempty :=
    ⟨lam last + δ, mem_spectralClusterSet_iff.mpr ⟨last, by linarith, by linarith⟩⟩
  have himg_comp : IsCompact ((fun x ↦ |q.eval x|) '' E) := hE_comp.image q.continuous.abs
  have himg_ne : ((fun x ↦ |q.eval x|) '' E).Nonempty := hE_ne.image _
  have hgreat : IsGreatest ((fun x ↦ |q.eval x|) '' E) (sSup ((fun x ↦ |q.eval x|) '' E)) :=
    ⟨himg_comp.sSup_mem himg_ne, fun _ hy ↦ le_csSup himg_comp.bddAbove hy⟩
  refine ⟨hgreat, ?_⟩
  have hinj := injOn_lagrangeZeroSpecNodes hlam0 hmono
  have hq_deg_lt : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_fin]
    exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq_deg)).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega)))
  have hq_eval_split : ∀ x : ℝ, q.eval x =
      l0.eval x + ∑ j : Fin n, q.eval (lam j) *
        (Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).eval x := by
    have heval_sum : ∀ (f : Fin (n + 1) → ℝ[X]) (t : ℝ),
        (∑ i : Fin (n + 1), f i).eval t = ∑ i : Fin (n + 1), (f i).eval t := fun f t ↦
      map_sum (Polynomial.evalRingHom t) f Finset.univ
    let S : ℝ[X] := ∑ i : Fin (n + 1),
      Polynomial.C (q.eval (lagrangeZeroSpecNodes lam i)) *
        Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) i
    have hS_deg : S.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by rw [Finset.card_fin]; exact WithBot.bot_lt_coe _)]
      intro i _
      have hbi_deg : (Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) i).degree <
          (Finset.univ : Finset (Fin (n + 1))).card := by
        rw [Lagrange.degree_basis hinj (Finset.mem_univ i), Finset.card_fin]
        exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
      refine ((Polynomial.degree_mul_le _ _).trans ?_).trans_lt hbi_deg
      have hC : (Polynomial.C (q.eval (lagrangeZeroSpecNodes lam i))).degree ≤ 0 :=
        Polynomial.degree_C_le
      simpa using add_le_add_left hC
        (Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) i).degree
    have hq_eq_S : q = S := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ) hinj hq_deg_lt
        hS_deg fun i _ ↦ ?_
      symm
      rw [heval_sum, Finset.sum_eq_single i]
      · simp [Lagrange.eval_basis_self hinj (Finset.mem_univ i)]
      · intro k _ hki
        simp [Lagrange.eval_basis_of_ne (v := lagrangeZeroSpecNodes lam) hki (Finset.mem_univ i)]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    intro x
    conv_lhs => rw [hq_eq_S]
    rw [heval_sum, Fin.sum_univ_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, lagrangeZeroSpecNodes_zero, hq0, one_mul,
      lagrangeZeroSpecNodes_succ, l0]
  set M := sSup ((fun x ↦ |q.eval x|) '' E)
  have hM_bound : ∀ x ∈ E, |q.eval x| ≤ M := fun x hx ↦ hgreat.2 ⟨x, hx, rfl⟩
  have hΛ_pos : 0 < intervalLebesgueFactor lam δ := by
    rw [intervalLebesgueFactor_def]
    have hnn : 0 ≤ ∑ j : Fin n,
        |(Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).eval (lam last + δ)| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  rw [div_le_iff₀ hΛ_pos]
  have h_id_sub : l0.eval (lam last + δ) = q.eval (lam last + δ) -
      ∑ j : Fin n, q.eval (lam j) *
        (Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).eval (lam last + δ) := by
    linarith [hq_eval_split (lam last + δ)]
  calc |l0.eval (lam last + δ)|
      ≤ |q.eval (lam last + δ)| +
          |∑ j : Fin n, q.eval (lam j) *
            (Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).eval
              (lam last + δ)| := by rw [h_id_sub]; exact abs_sub _ _
    _ ≤ |q.eval (lam last + δ)| +
          ∑ j : Fin n, |q.eval (lam j)| *
            |(Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).eval
              (lam last + δ)| := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ M + ∑ j : Fin n, M *
          |(Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).eval
            (lam last + δ)| := by
        gcongr with j _
        · exact hM_bound (lam last + δ)
            (mem_spectralClusterSet_iff.mpr ⟨last, by linarith, by linarith⟩)
        · exact hM_bound (lam j)
            (mem_spectralClusterSet_iff.mpr ⟨j, by linarith, by linarith⟩)
    _ = M * intervalLebesgueFactor lam δ := by
        rw [← Finset.mul_sum, intervalLebesgueFactor_def]; ring

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For fixed strictly increasing positive nodes `lam`, `Λ(δ) → 2` as `δ → 0` (both on full
`nhds 0` and on `nhdsWithin 0 (Set.Ioi 0)`). -/
theorem tendsto_intervalLebesgueFactor_two {n : ℕ} [NeZero n] {lam : Fin n → ℝ}
    (hlam0 : 0 < lam ⟨0, NeZero.pos n⟩) (hmono : StrictMono lam) :
    Filter.Tendsto (intervalLebesgueFactor lam) (nhds 0) (nhds 2) ∧
      Filter.Tendsto (intervalLebesgueFactor lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  set last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hinj := injOn_lagrangeZeroSpecNodes hlam0 hmono
  have hcont : Continuous (intervalLebesgueFactor lam) := by
    rw [funext (intervalLebesgueFactor_def lam)]
    refine continuous_const.add (continuous_finset_sum_real Finset.univ _ fun j _ ↦ ?_)
    exact ((Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) j.succ).continuous.comp
      (continuous_const.add continuous_id)).abs
  have hval0 : intervalLebesgueFactor lam 0 = 2 := by
    rw [intervalLebesgueFactor_def, add_zero, Finset.sum_eq_single last]
    · have h1 := Lagrange.eval_basis_self hinj (Finset.mem_univ last.succ)
      rw [lagrangeZeroSpecNodes_succ] at h1
      rw [h1, abs_one]; norm_num
    · intro j _ hj_ne
      have hne_succ : j.succ ≠ last.succ := fun h ↦ hj_ne (Fin.succ_injective _ h)
      have h0 := Lagrange.eval_basis_of_ne (v := lagrangeZeroSpecNodes lam)
        hne_succ (Finset.mem_univ last.succ)
      rw [lagrangeZeroSpecNodes_succ] at h0
      rw [h0, abs_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ last))
  have htend : Filter.Tendsto (intervalLebesgueFactor lam) (nhds 0) (nhds 2) := by
    rw [← hval0]; exact hcont.continuousAt
  exact ⟨htend, tendsto_nhdsWithin_of_tendsto_nhds htend⟩

/-- First-order asymptotic coefficient of the interval lower bound as `δ → 0⁺`:
`lim_{δ → 0⁺} (1 / δ) * (|ℓ_0(λ_{n-1} + δ)| / Λ(δ)) =
  (1 / (2 * λ_{n-1})) * ∏ j : Fin (n - 1), (λ_{n-1} / λ_j - 1)`. -/
theorem tendsto_first_order_interval_lower_bound {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hlam0 : 0 < lam ⟨0, by omega⟩) (hmono : StrictMono lam) :
    have : NeZero n := ⟨by omega⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    let l0 := Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) 0
    Filter.Tendsto
      (fun δ : ℝ ↦ (1 / δ) * (|l0.eval (lam last + δ)| / intervalLebesgueFactor lam δ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / (2 * lam last)) *
        ∏ j : Fin (n - 1), (lam last / lam ⟨j.val, by omega⟩ - 1))) := by
  have : NeZero n := ⟨by omega⟩
  dsimp only
  set last : Fin n := ⟨n - 1, by omega⟩
  set l0 := Lagrange.basis Finset.univ (lagrangeZeroSpecNodes lam) 0
  have hlam_last_pos : 0 < lam last :=
    hlam0.trans (hmono (Fin.mk_lt_mk.mpr (by omega)))
  let F : ℝ → ℝ := fun δ ↦
    (1 / (lam last * intervalLebesgueFactor lam δ)) *
      ∏ j : Fin (n - 1), ((lam last + δ) / lam ⟨j.val, by omega⟩ - 1)
  have heq_on : ∀ δ ∈ Set.Ioi (0 : ℝ),
      F δ = (1 / δ) * (|l0.eval (lam last + δ)| / intervalLebesgueFactor lam δ) := by
    intro δ hδ
    have hδ_pos : 0 < δ := hδ
    rw [abs_eval_lagrange_basis_zero_right hn hlam0 hmono hδ_pos]
    dsimp only [F, last]
    have hlam_ne : lam ⟨n - 1, by omega⟩ ≠ 0 := hlam_last_pos.ne'
    field_simp [hδ_pos.ne', hlam_ne]
  have htend_F : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / (2 * lam last)) *
        ∏ j : Fin (n - 1), (lam last / lam ⟨j.val, by omega⟩ - 1))) := by
    have htΛ := (tendsto_intervalLebesgueFactor_two hlam0 hmono).2
    have ht1 : Filter.Tendsto (fun δ ↦ 1 / (lam last * intervalLebesgueFactor lam δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * lam last))) := by
      have hden_ne : lam last * 2 ≠ 0 := by positivity
      have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := (1 : ℝ)))
        (tendsto_const_nhds.mul htΛ) hden_ne
      rwa [mul_comm (lam last) 2] at hdiv
    have hcont_prod : Continuous
        (fun δ : ℝ ↦ ∏ j : Fin (n - 1), ((lam last + δ) / lam ⟨j.val, by omega⟩ - 1)) :=
      continuous_finset_prod_real Finset.univ _ fun j _ ↦
        ((continuous_const.add continuous_id).div_const _).sub continuous_const
    have ht2 : Filter.Tendsto
        (fun δ : ℝ ↦ ∏ j : Fin (n - 1), ((lam last + δ) / lam ⟨j.val, by omega⟩ - 1))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∏ j : Fin (n - 1), (lam last / lam ⟨j.val, by omega⟩ - 1))) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont_prod.tendsto 0)
    exact ht1.mul ht2
  exact htend_F.congr' (eventually_nhdsWithin_of_forall heq_on)

end DisjointSpectralIntervals

end Papers.arxiv_2609_08066
