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
public import Papers.arxiv_2609_08066.ScaleInvariance

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steepest Descent in Finite Precision: Exact Two-Cycle and Geometric Residual Decrease

Formalizes Section 3 of `arXiv:2609.08066` on Algorithm 1 steepest descent with a recursively
updated residual:
1. Exact period-2 cycle (`sd_two_cycle`) for `p ≥ 2`, `u = 2 ^ (-p)`, `A = diag(u / 8, 1)`,
   `b = (2, 1)^T`, `x₀ = (8 / u, 0)^T` (`κ₂(A) u = 8`), with `r_j = b - A x_j` and `‖r_j‖₂ = √2`.
2. One-step perturbation bound (`sd_one_step_error`, `sd_one_step_error_inNormalRange`): under
   `c_A γ_n κ₂(A) ≤ 1 / 16`, `fl(⟨q, r⟩) > 0`, `a > 0`, and
   `‖f‖_{A⁻¹} ≤ 14 c_A γ_n κ₂(A) ‖r‖_{A⁻¹}`.
3. Geometric residual decrease (`sd_residual_geometric_convergence`,
   `sd_iter_geometric_convergence_inNormalRange`, `sd_iter_eventually_lt_rnBinade`) under
   `14 c_A γ_n κ₂(A) (κ₂(A) + 1) ≤ 1`.
4. Sharper positive-diagonal bound (`flMulVecPermOp_diagonal_eq`, `sd_diagonal_one_step_error`,
   `sd_diagonal_geometric_convergence`, `sd_diagonal_iter_geometric_convergence_inNormalRange`)
   under `7 γ_{n+1} (κ₂(A) + 1) ≤ 1`, plus an IEEE-754 binary64 witness
   (`sd_binary64_nonvacuity_witness`).

## Source correspondence (`main.tex`, Section 3)

- `\label{thm:sd-cycle}`: `sd_two_cycle`.
- `\label{lem:sd-one-step}` (`eq:sd-perturbed-step`, `eq:three-inequalities`, `eq:a-tilde-bounds`):
  `sd_one_step_error`, `sd_one_step_error_inNormalRange`.
- `\label{thm:sd-positive}` (`eq:sd-condition`, `eq:sd-geometric`):
  `sd_residual_geometric_convergence`, `sd_iter_geometric_convergence_inNormalRange`,
  `sd_iter_eventually_lt_rnBinade`.
- `\label{rem:sd-diagonal}`: `flMulVecPermOp_diagonal_eq`, `sd_diagonal_one_step_error`,
  `sd_diagonal_geometric_convergence`, `sd_diagonal_iter_geometric_convergence_inNormalRange`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Exact floating-point two-cycle for steepest descent -/

section SteepestDescentTwoCycle

private lemma norm_fin_two_one_pm_one (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖(WithLp.toLp 2 (![1, s] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]; congr 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rcases hs with rfl | rfl <;> norm_num

private lemma l2CondNumber_fin_two_diagonal {d0 d1 : ℝ} (hd0 : 0 < d0) (hle : d0 ≤ d1) :
    Matrix.l2CondNumber (Matrix.diagonal ![d0, d1]) = d1 / d0 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d0, d1]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i; · simpa using hd0
    · simpa using lt_of_lt_of_le hd0 hle
  have htr : RCLike.re A.trace = d0 + d1 := by simp [A, Matrix.trace, Fin.sum_univ_two]
  have hdet : RCLike.re A.det = d0 * d1 := by simp [A]
  have hsqrt : Real.sqrt ((RCLike.re A.trace) ^ 2 - 4 * RCLike.re A.det) = d1 - d0 := by
    rw [htr, hdet, show (d0 + d1) ^ 2 - 4 * (d0 * d1) = (d1 - d0) ^ 2 by ring,
      Real.sqrt_sq (sub_nonneg.mpr hle)]
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA, hA.isHermitian.maxEigenvalue_fin_two,
    hA.isHermitian.minEigenvalue_fin_two, hsqrt, htr]; congr 1 <;> ring

private lemma exponent_bounds_of_two_cycle_normal {p : ℕ} {eMin eMax : ℤ}
    (ha : IsNormalBinaryFloat p eMin eMax (unitRoundoff p / 8))
    (hX : IsNormalBinaryFloat p eMin eMax (8 / unitRoundoff p)) :
    eMin ≤ -(p : ℤ) - 3 ∧ (p : ℤ) + 3 ≤ eMax := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hu_pos := unitRoundoff_pos p
  have ha_eq : unitRoundoff p / 8 = (2 : ℝ) ^ (-(p : ℤ) - 3) := by
    rw [unitRoundoff_def, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_sub₀ h2ne]
  have hX_eq : 8 / unitRoundoff p = (2 : ℝ) ^ ((p : ℤ) + 3) := by
    rw [unitRoundoff_def, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_sub₀ h2ne]
    congr 1; ring
  rcases (isNormalBinaryFloat_iff p eMin eMax _).mp ha with h0 | ⟨-, hlo, -⟩
  · exact False.elim ((by positivity : unitRoundoff p / 8 ≠ 0) h0)
  rcases (isNormalBinaryFloat_iff p eMin eMax _).mp hX with h0 | ⟨-, -, hhi⟩
  · exact False.elim ((by positivity : 8 / unitRoundoff p ≠ 0) h0)
  rw [ha_eq, abs_of_pos (by positivity)] at hlo; rw [hX_eq, abs_of_pos (by positivity)] at hhi
  have heMin := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlo
  have hlt : (2 : ℝ) ^ ((p : ℤ) + 3) < (2 : ℝ) ^ (eMax + 1) := by
    rw [zpow_add_one₀ h2ne, mul_comm]
    exact lt_of_le_of_lt hhi
      (mul_lt_mul_of_pos_right (by linarith [machineEps_pos p]) (by positivity))
  have heMax1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  exact ⟨heMin, by omega⟩

private lemma flDotPermWithin_fin_two_of_refl {fl : ℝ → ℝ} {P : ℝ → Prop} {x y : Fin 2 → ℝ}
    (h0 : P (x 0 * y 0)) (h1 : P (x 1 * y 1)) (hsum : P (fl (x 0 * y 0) + fl (x 1 * y 1))) :
    FlDotPermWithin fl P (Equiv.refl (Fin 2)) x y := by
  rw [flDotPermWithin_iff]; refine ⟨fun j ↦ by fin_cases j <;> assumption, ?_⟩
  rw [flSumOpWithin_succ_succ, flSumOpWithin_one, flSumOp_one]; exact ⟨trivial, hsum⟩

private lemma two_cycle_half_step {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    (heMin : eMin ≤ -(p : ℤ) - 3) (heMax : (p : ℤ) + 3 ≤ eMax)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let u := unitRoundoff p; let a := u / 8; let X := 8 / u
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, 1]; let σ := Equiv.refl (Fin 2)
    SdStepWithin fl (InNormalRange p eMin eMax) σ A ![1, s] ∧
      flDotPermOp fl σ (flMulVecPermOp fl σ A ![1, s]) ![1, s] = 1 ∧
      sdStepCoeff fl σ A ![1, s] = 2 ∧
      sdStep fl σ A ![X, 1 - s] ![1, s] = (![X, 1 + s], ![1, -s]) := by
  dsimp only
  set u := unitRoundoff p; set a := u / 8; set X := 8 / u
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, 1]; set σ := Equiv.refl (Fin 2)
  have hp1 : 1 ≤ p := by omega
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hu_pos : 0 < u := unitRoundoff_pos p
  have ha_eq : a = (2 : ℝ) ^ (-(p : ℤ) - 3) := by
    rw [show a = u / 8 from rfl, show u = unitRoundoff p from rfl, unitRoundoff_def,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_sub₀ h2ne]
  have h2a_eq : 2 * a = (2 : ℝ) ^ (-(p : ℤ) - 2) := by
    rw [ha_eq, ← zpow_one_add₀ h2ne]; congr 1; ring
  have hX_eq : X = (2 : ℝ) ^ ((p : ℤ) + 3) := by
    rw [show X = 8 / u from rfl, show u = unitRoundoff p from rfl, unitRoundoff_def,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_sub₀ h2ne]; congr 1; ring
  have h1_norm : IsNormalBinaryFloat p eMin eMax 1 := by
    simpa using isNormalBinaryFloat_zpow_two hp1 (eMin := eMin) (eMax := eMax) (k := 0)
      (by omega) (by omega)
  have h2_norm : IsNormalBinaryFloat p eMin eMax 2 := by
    simpa using isNormalBinaryFloat_zpow_two hp1 (eMin := eMin) (eMax := eMax) (k := 1)
      (by omega) (by omega)
  have ha_norm : IsNormalBinaryFloat p eMin eMax a := by
    rw [ha_eq]; exact isNormalBinaryFloat_zpow_two hp1 heMin (by omega)
  have h2a_norm : IsNormalBinaryFloat p eMin eMax (2 * a) := by
    rw [h2a_eq]; exact isNormalBinaryFloat_zpow_two hp1 (by omega) (by omega)
  have hX_norm : IsNormalBinaryFloat p eMin eMax X := by
    rw [hX_eq]; exact isNormalBinaryFloat_zpow_two hp1 (by omega) heMax
  have hs_norm : IsNormalBinaryFloat p eMin eMax s := by
    rcases hs with rfl | rfl; exacts [h1_norm, h1_norm.neg]
  have hfl_zero := fl_eq_self_of_isNormalBinaryFloat hp1 hfl (isNormalBinaryFloat_zero p eMin eMax)
  have hfl_one := fl_eq_self_of_isNormalBinaryFloat hp1 hfl h1_norm
  have hfl_neg1 := fl_eq_self_of_isNormalBinaryFloat hp1 hfl h1_norm.neg
  have hfl_two := fl_eq_self_of_isNormalBinaryFloat hp1 hfl h2_norm
  have hfl_neg2 := fl_eq_self_of_isNormalBinaryFloat hp1 hfl h2_norm.neg
  have hfl_a := fl_eq_self_of_isNormalBinaryFloat hp1 hfl ha_norm
  have hfl_2a := fl_eq_self_of_isNormalBinaryFloat hp1 hfl h2a_norm
  have hfl_s := fl_eq_self_of_isNormalBinaryFloat hp1 hfl hs_norm
  have hq : flMulVecPermOp fl σ A ![1, s] = ![a, s] := by
    ext i; rw [show σ = Equiv.refl (Fin 2) from rfl, flMulVecPermOp_refl, flMulVecOp_apply,
      flDotOp_fin_two]; fin_cases i <;> simp [A, hfl_zero, hfl_a, hfl_s]
  have hq_within : FlMulVecPermWithin fl (InNormalRange p eMin eMax) σ A ![1, s] := by
    rw [flMulVecPermWithin_iff]; intro i; fin_cases i
    · exact flDotPermWithin_fin_two_of_refl (by simpa [A] using ha_norm.inNormalRange hp1)
        (by simp [A]) (by simpa [A, hfl_zero, hfl_a] using ha_norm.inNormalRange hp1)
    · exact flDotPermWithin_fin_two_of_refl (by simp [A])
        (by simpa [A] using hs_norm.inNormalRange hp1)
        (by simpa [A, hfl_zero, hfl_s] using hs_norm.inNormalRange hp1)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  have hrr : flDotPermOp fl σ ![1, s] ![1, s] = 2 := by
    rw [show σ = Equiv.refl (Fin 2) from rfl, flDotPermOp_refl, flDotOp_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hss, hfl_one, h11, hfl_two]
  have hrr_within : FlDotPermWithin fl (InNormalRange p eMin eMax) σ ![1, s] ![1, s] :=
    flDotPermWithin_fin_two_of_refl (by simpa using h1_norm.inNormalRange hp1)
      (by simpa [hss] using h1_norm.inNormalRange hp1) (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hss, hfl_one, h11]
        exact h2_norm.inNormalRange hp1)
  have h1_hi : |1| ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax := by
    rcases (isNormalBinaryFloat_iff p eMin eMax 1).mp h1_norm with h0 | ⟨-, -, hhi⟩
    · exact False.elim (one_ne_zero h0)
    · exact hhi
  have ha1_range : InNormalRange p eMin eMax (a + 1) := by
    rw [inNormalRange_iff]; refine Or.inr ⟨?_, ?_⟩
    · rw [abs_of_pos (by positivity)]
      have hle0 : (2 : ℝ) ^ eMin ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : eMin ≤ 0)
      linarith [show 0 < a by positivity]
    · rw [show a + 1 = 1 + unitRoundoff p / 8 by ring,
        rnBinade_one_add_eq_one_of_le hp (by positivity) (by linarith)]; exact h1_hi
  have hfl_a1 : fl (a + 1) = 1 := by
    rw [hfl _ ha1_range, show a + 1 = 1 + unitRoundoff p / 8 by ring,
      rnBinade_one_add_eq_one_of_le hp (by positivity) (by linarith)]
  have hqr : flDotPermOp fl σ (flMulVecPermOp fl σ A ![1, s]) ![1, s] = 1 := by
    rw [hq, show σ = Equiv.refl (Fin 2) from rfl, flDotPermOp_refl, flDotOp_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, hss, hfl_a, hfl_one, hfl_a1]
  have hqr_within : FlDotPermWithin fl (InNormalRange p eMin eMax) σ
      (flMulVecPermOp fl σ A ![1, s]) ![1, s] := by
    rw [hq]; exact flDotPermWithin_fin_two_of_refl (by simpa using ha_norm.inNormalRange hp1)
      (by simpa [hss] using h1_norm.inNormalRange hp1)
      (by simpa [hss, hfl_a, hfl_one] using ha1_range)
  have ha_coeff : sdStepCoeff fl σ A ![1, s] = 2 := by
    rw [sdStepCoeff_def, hrr, hqr, div_one, hfl_two]
  have hrn_X2 : rnBinade p (X + 2) = X := by
    rw [hX_eq]; refine rnBinade_zpow_two_add_eq_self_of_le hp ((p : ℤ) + 3) (by norm_num) ?_
    rw [unitRoundoff_def, ← zpow_add₀ h2ne, show (p : ℤ) + 3 + -(p : ℤ) = 3 by ring]; norm_num
  have hX2_range : InNormalRange p eMin eMax (X + 2) := by
    rw [inNormalRange_iff]; refine Or.inr ⟨?_, ?_⟩
    · rw [abs_of_pos (by positivity), hX_eq]
      linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : eMin ≤ (p : ℤ) + 3)]
    · rw [hrn_X2]; rcases (isNormalBinaryFloat_iff p eMin eMax X).mp hX_norm with h0 | ⟨-, -, hhi⟩
      · exact False.elim ((by positivity : X ≠ 0) h0)
      · exact hhi
  have hfl_X2 : fl (X + 2) = X := by rw [hfl _ hX2_range, hrn_X2]
  have h2a_u : 2 * a = unitRoundoff p / 4 := by
    rw [show a = u / 8 from rfl, show u = unitRoundoff p from rfl]; ring
  have h1_2a_range : InNormalRange p eMin eMax (1 - 2 * a) := by
    rw [inNormalRange_iff]; refine Or.inr ⟨?_, ?_⟩
    · have hu_le : u ≤ 1 / 4 := by
        rw [show u = unitRoundoff p from rfl, unitRoundoff_def]
        exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(p : ℤ) ≤ -2)).trans_eq
          (by norm_num)
      have hle_half : (2 : ℝ) ^ eMin ≤ 1 / 2 :=
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : eMin ≤ -1)).trans_eq
          (by norm_num)
      rw [abs_of_pos (by linarith [show a = u / 8 from rfl])]; linarith [show a = u / 8 from rfl]
    · rw [h2a_u, rnBinade_one_sub_eq_one_of_lt hp (by positivity) (by linarith)]; exact h1_hi
  have hfl_1_2a : fl (1 - 2 * a) = 1 := by
    rw [hfl _ h1_2a_range, h2a_u, rnBinade_one_sub_eq_one_of_lt hp (by positivity) (by linarith)]
  have hsub_within : FlSubAxpyWithin fl (InNormalRange p eMin eMax)
      (sdStepCoeff fl σ A ![1, s]) ![1, s] (flMulVecPermOp fl σ A ![1, s]) := by
    rw [ha_coeff, hq, flSubAxpyWithin_iff]; intro i; fin_cases i
    · exact ⟨by simpa using h2a_norm.inNormalRange hp1, by simpa [hfl_2a] using h1_2a_range⟩
    · change InNormalRange p eMin eMax (2 * s) ∧ InNormalRange p eMin eMax (s - fl (2 * s))
      rcases hs with rfl | rfl
      · refine ⟨by simpa using h2_norm.inNormalRange hp1, ?_⟩
        rw [show (1 : ℝ) - fl (2 * 1) = -1 by norm_num [hfl_two]]
        exact h1_norm.neg.inNormalRange hp1
      · refine ⟨by simpa using h2_norm.neg.inNormalRange hp1, ?_⟩
        rw [show (-1 : ℝ) - fl (2 * -1) = 1 by norm_num [hfl_neg2]]
        exact h1_norm.inNormalRange hp1
  have hstep_within : SdStepWithin fl (InNormalRange p eMin eMax) σ A ![1, s] := by
    rw [sdStepWithin_def]; refine ⟨hq_within, hrr_within, hqr_within, ?_, hsub_within⟩
    rw [hrr, hqr, div_one]; exact h2_norm.inNormalRange hp1
  have hr_ne : (![1, s] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp at h0
  have hx_next : flAxpyOp fl 2 ![X, 1 - s] ![1, s] = ![X, 1 + s] := by
    ext i; rw [flAxpyOp_apply]; fin_cases i
    · simp [hfl_two, hfl_X2]
    · rcases hs with rfl | rfl <;> norm_num [hfl_one, hfl_two, hfl_neg2, hfl_zero]
  have hr_next : flSubAxpyOp fl 2 ![1, s] ![a, s] = ![1, -s] := by
    ext i; rw [flSubAxpyOp_apply]; fin_cases i
    · simp [hfl_2a, hfl_1_2a]
    · rcases hs with rfl | rfl <;> norm_num [hfl_one, hfl_neg1, hfl_two, hfl_neg2]
  have hstep : sdStep fl σ A ![X, 1 - s] ![1, s] = (![X, 1 + s], ![1, -s]) := by
    rw [sdStep_of_ne_zero fl σ A ![X, 1 - s] hr_ne, sdStepRaw_def, ha_coeff, hq, hx_next, hr_next]
  exact ⟨hstep_within, hqr, ha_coeff, hstep⟩

/-- **Exact floating-point two-cycle for steepest descent**: for any binary floating-point format
with precision `p ≥ 2`, round-to-nearest-even `fl` agreeing with `rnBinade p` on
`InNormalRange p eMin eMax`, and unit roundoff `u = 2 ^ (-p)` such that `a = u / 8` and `X = 8 / u`
are normal, `A = diag(a, 1)`, `b = (2, 1)^T`, `x₀ = (X, 0)^T` satisfies `A.PosDef`, `κ₂(A) u = 8`,
every step of Algorithm 1 stays in `InNormalRange p eMin eMax`, and the trajectory enters the exact
period-2 cycle `(x_{2j}, r_{2j}) = ((X, 0)^T, (1, 1)^T)` and
`(x_{2j+1}, r_{2j+1}) = ((X, 2)^T, (1, -1)^T)` with `r_j = b - A x_j` and `‖b - A x_j‖₂ = √2` for
all `j ≥ 0`. -/
theorem sd_two_cycle {p : ℕ} (hp : 2 ≤ p) {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    (ha : IsNormalBinaryFloat p eMin eMax (unitRoundoff p / 8))
    (hX : IsNormalBinaryFloat p eMin eMax (8 / unitRoundoff p)) :
    let u := unitRoundoff p; let a := u / 8; let X := 8 / u
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, 1]
    let b : Fin 2 → ℝ := ![2, 1]; let x0 : Fin 2 → ℝ := ![X, 0]; let σ := Equiv.refl (Fin 2)
    A.PosDef ∧ Matrix.l2CondNumber A * u = 8 ∧ sdInitRes fl σ A b x0 = ![1, 1] ∧
      (∀ j : ℕ, let s := sdIter fl σ A b x0 j
        s.2 ≠ 0 ∧ SdStepWithin fl (InNormalRange p eMin eMax) σ A s.2 ∧
          flDotPermOp fl σ (flMulVecPermOp fl σ A s.2) s.2 ≠ 0) ∧
      (∀ j : ℕ, sdIter fl σ A b x0 (2 * j) = (![X, 0], ![1, 1]) ∧
        sdIter fl σ A b x0 (2 * j + 1) = (![X, 2], ![1, -1])) ∧
      (∀ j : ℕ, let s := sdIter fl σ A b x0 j
        s.2 = b - A *ᵥ s.1 ∧
        ‖(WithLp.toLp 2 (b - A *ᵥ s.1) : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2) := by
  dsimp only
  set u := unitRoundoff p; set a := u / 8; set X := 8 / u
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, 1]
  set b : Fin 2 → ℝ := ![2, 1]; set x0 : Fin 2 → ℝ := ![X, 0]; set σ := Equiv.refl (Fin 2)
  have hp1 : 1 ≤ p := by omega
  have hu_pos : 0 < u := unitRoundoff_pos p
  have ha_pos : 0 < a := by positivity
  have hu_le : u ≤ 1 / 4 := by
    rw [show u = unitRoundoff p from rfl, unitRoundoff_def]
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(p : ℤ) ≤ -2)).trans_eq
      (by norm_num)
  have hA_posdef : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [ha_pos]
  have hkappa : Matrix.l2CondNumber A * u = 8 := by
    rw [show A = Matrix.diagonal ![a, 1] from rfl,
      l2CondNumber_fin_two_diagonal ha_pos (by linarith [show a = u / 8 from rfl]),
      show a = u / 8 from rfl]; field_simp [hu_pos.ne']
  obtain ⟨heMin, heMax⟩ := exponent_bounds_of_two_cycle_normal ha hX
  have h1_norm : IsNormalBinaryFloat p eMin eMax 1 := by
    simpa using isNormalBinaryFloat_zpow_two hp1 (eMin := eMin) (eMax := eMax) (k := 0)
      (by omega) (by omega)
  have hfl_zero := fl_eq_self_of_isNormalBinaryFloat hp1 hfl (isNormalBinaryFloat_zero p eMin eMax)
  have hfl_one := fl_eq_self_of_isNormalBinaryFloat hp1 hfl h1_norm
  have haX : a * X = 1 := by
    rw [show a = u / 8 from rfl, show X = 8 / u from rfl]; field_simp [hu_pos.ne']
  have hr0 : sdInitRes fl σ A b x0 = ![1, 1] := by
    ext i; rw [sdInitRes_def, flSubVecOp_apply, show σ = Equiv.refl (Fin 2) from rfl,
      flMulVecPermOp_refl, flMulVecOp_apply, flDotOp_fin_two]
    fin_cases i
    · simp [b, x0, A, hfl_zero, haX]; norm_num [hfl_one]
    · simp [b, x0, A, hfl_zero, hfl_one]
  have hstep_pos := two_cycle_half_step hp hfl heMin heMax 1 (Or.inl rfl)
  have hstep_neg := two_cycle_half_step hp hfl heMin heMax (-1) (Or.inr rfl)
  have horbit : ∀ j : ℕ, sdIter fl σ A b x0 (2 * j) = (![X, 0], ![1, 1]) ∧
      sdIter fl σ A b x0 (2 * j + 1) = (![X, 2], ![1, -1]) := by
    intro j; induction j with
    | zero =>
      have h0 : sdIter fl σ A b x0 0 = (![X, 0], ![1, 1]) := by rw [sdIter_zero, hr0]
      have h1 : sdIter fl σ A b x0 1 = (![X, 2], ![1, -1]) := by
        rw [sdIter_succ, h0]; have hs1 := hstep_pos.2.2.2; norm_num at hs1; exact hs1
      exact ⟨h0, h1⟩
    | succ k ih =>
      have h2k2 : sdIter fl σ A b x0 (2 * (k + 1)) = (![X, 0], ![1, 1]) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, sdIter_succ, ih.2]
        have hs2 := hstep_neg.2.2.2; norm_num at hs2; exact hs2
      have h2k3 : sdIter fl σ A b x0 (2 * (k + 1) + 1) = (![X, 2], ![1, -1]) := by
        rw [sdIter_succ, h2k2]; have hs1 := hstep_pos.2.2.2; norm_num at hs1; exact hs1
      exact ⟨h2k2, h2k3⟩
  have hwell : ∀ j : ℕ, let s := sdIter fl σ A b x0 j
      s.2 ≠ 0 ∧ SdStepWithin fl (InNormalRange p eMin eMax) σ A s.2 ∧
        flDotPermOp fl σ (flMulVecPermOp fl σ A s.2) s.2 ≠ 0 := by
    intro j; dsimp only; rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hj : j = 2 * k := by omega
      subst hj; rw [(horbit k).1]
      exact ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0, hstep_pos.1,
        by rw [hstep_pos.2.1]; exact one_ne_zero⟩
    · subst hk; rw [(horbit k).2]
      exact ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0, hstep_neg.1,
        by rw [hstep_neg.2.1]; exact one_ne_zero⟩
  have htrue : ∀ j : ℕ, let s := sdIter fl σ A b x0 j
      s.2 = b - A *ᵥ s.1 ∧
      ‖(WithLp.toLp 2 (b - A *ᵥ s.1) : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
    intro j; dsimp only; rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hj : j = 2 * k := by omega
      subst hj; rw [(horbit k).1]
      have hres : (![1, 1] : Fin 2 → ℝ) = b - A *ᵥ ![X, 0] := by
        ext i; fin_cases i <;> simp [b, A, Matrix.mulVec, haX]; ring
      rw [← hres]; exact ⟨rfl, norm_fin_two_one_pm_one 1 (Or.inl rfl)⟩
    · subst hk; rw [(horbit k).2]
      have hres : (![1, -1] : Fin 2 → ℝ) = b - A *ᵥ ![X, 2] := by
        ext i; fin_cases i <;> simp [b, A, Matrix.mulVec, haX] <;> ring
      rw [← hres]; exact ⟨rfl, norm_fin_two_one_pm_one (-1) (Or.inr rfl)⟩
  exact ⟨hA_posdef, hkappa, hr0, hwell, horbit, htrue⟩

end SteepestDescentTwoCycle

/-! ### One-step perturbation bound for steepest descent -/

section SteepestDescentOneStep

/-- Exact steepest-descent step coefficient `ã(r) = ⟪r, r⟫ / ⟪A r, r⟫` on `Fin n → ℝ`. -/
noncomputable def sdExactStepCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : ℝ :=
  let rE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r
  ⟪rE, rE⟫_ℝ / ⟪A.toEuclideanLin rE, rE⟫_ℝ

theorem sdExactStepCoeff_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    sdExactStepCoeff A r =
      let rE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r
      ⟪rE, rE⟫_ℝ / ⟪A.toEuclideanLin rE, rE⟫_ℝ := by rfl

/-- Stored next residual `r⁺ = fl(r - a q)` in Algorithm 1 steepest descent. -/
noncomputable def sdNextRes (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : Fin n → ℝ :=
  flSubAxpyOp fl (sdStepCoeff fl σ A r) r (flMulVecPermOp fl σ A r)

theorem sdNextRes_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    sdNextRes fl σ A r =
      flSubAxpyOp fl (sdStepCoeff fl σ A r) r (flMulVecPermOp fl σ A r) := by rfl

theorem sdStepRaw_snd_eq_sdNextRes (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (x r : Fin n → ℝ) :
    (sdStepRaw fl σ A x r).2 = sdNextRes fl σ A r := by rw [sdStepRaw_snd, sdNextRes_def]

private lemma flSumOpWithin_mono {fl : ℝ → ℝ} {P Q : ℝ → Prop} (hPQ : ∀ z, P z → Q z) :
    ∀ {m : ℕ} {x : Fin m → ℝ}, FlSumOpWithin fl P x → FlSumOpWithin fl Q x
  | 0, _, _ => by rw [flSumOpWithin_zero]; trivial
  | 1, _, _ => by rw [flSumOpWithin_one]; trivial
  | _ + 2, _, hx => by
    rw [flSumOpWithin_succ_succ] at hx ⊢; exact ⟨flSumOpWithin_mono hPQ hx.1, hPQ _ hx.2⟩

private lemma flDotPermWithin_mono {fl : ℝ → ℝ} {P Q : ℝ → Prop} (hPQ : ∀ z, P z → Q z)
    {n : ℕ} {σ : Equiv.Perm (Fin n)} {x y : Fin n → ℝ}
    (hxy : FlDotPermWithin fl P σ x y) : FlDotPermWithin fl Q σ x y := by
  rw [flDotPermWithin_iff] at hxy ⊢; exact ⟨fun i ↦ hPQ _ (hxy.1 i), flSumOpWithin_mono hPQ hxy.2⟩

/-- Monotonicity of `SdStepWithin` with respect to pointwise implication of range predicates. -/
theorem SdStepWithin.mono {fl : ℝ → ℝ} {P Q : ℝ → Prop} (hPQ : ∀ z, P z → Q z) {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    (h : SdStepWithin fl P σ A r) : SdStepWithin fl Q σ A r := by
  rw [sdStepWithin_def] at h ⊢; rcases h with ⟨h1, h2, h3, h4, h5⟩
  rw [flMulVecPermWithin_iff] at h1 ⊢; rw [flSubAxpyWithin_iff] at h5 ⊢
  exact ⟨fun i ↦ flDotPermWithin_mono hPQ (h1 i), flDotPermWithin_mono hPQ h2,
    flDotPermWithin_mono hPQ h3, hPQ _ h4, fun i ↦ ⟨hPQ _ (h5 i).1, hPQ _ (h5 i).2⟩⟩

/-- Every step satisfying `SdStepWithin fl (InNormalRange p eMin eMax)` satisfies the standard
relative-error model `IsFloatRound (unitRoundoff p)` on all intermediate operations. -/
theorem SdStepWithin.to_isFloatRound {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    (h : SdStepWithin fl (InNormalRange p eMin eMax) σ A r) :
    SdStepWithin fl (fun z ↦ IsFloatRound (unitRoundoff p) z (fl z)) σ A r :=
  h.mono fun _ hz ↦ isFloatRound_of_inNormalRange hfl hz

private lemma inner_withLp_eq_dotProduct {n : ℕ} (x y : Fin n → ℝ) :
    ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 y⟫_ℝ = dotProduct x y := by
  rw [PiLp.inner_apply, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]

private lemma abs_flSubAxpyOp_sub_le_quad {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    {a : ℝ} (ha : 0 < a) {x y : Fin n → ℝ}
    (hxy : FlSubAxpyWithin fl (fun z ↦ IsFloatRound u z (fl z)) a x y) (i : Fin n) :
    |flSubAxpyOp fl a x y i - (x i - a * y i)| ≤ u * |x i| + (2 * u + u ^ 2) * a * |y i| := by
  rw [flSubAxpyWithin_iff] at hxy
  obtain ⟨δ1, hδ1, hfl1⟩ := (isFloatRound_iff _ _ _).mp (hxy i).1
  obtain ⟨δ2, hδ2, hfl2⟩ := (isFloatRound_iff _ _ _).mp (hxy i).2
  rw [flSubAxpyOp_apply, hfl2, hfl1,
    show (x i - a * y i * (1 + δ1)) * (1 + δ2) - (x i - a * y i) =
      δ2 * x i - (δ1 + δ2 + δ1 * δ2) * (a * y i) by ring]
  have h1 := abs_sub (δ2 * x i) ((δ1 + δ2 + δ1 * δ2) * (a * y i))
  have h2 : |δ2 * x i| ≤ u * |x i| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδ2 (abs_nonneg _)
  have h3 : |δ1 + δ2 + δ1 * δ2| ≤ 2 * u + u ^ 2 := by
    have ha1 := abs_add_le (δ1 + δ2) (δ1 * δ2); have ha2 := abs_add_le δ1 δ2
    rw [abs_mul] at ha1; have := mul_le_mul hδ1 hδ2 (abs_nonneg _) hu; nlinarith
  have h4 : |(δ1 + δ2 + δ1 * δ2) * (a * y i)| ≤ (2 * u + u ^ 2) * a * |y i| := by
    rw [abs_mul, abs_mul, abs_of_pos ha, mul_assoc (2 * u + u ^ 2)]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

private lemma sdNextRes_pert_decomp {fl : ℝ → ℝ} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (ψ : ℝ)
    (ha : sdStepCoeff fl σ A r = sdExactStepCoeff A r * (1 + ψ)) :
    let q := flMulVecPermOp fl σ A r; let a := sdStepCoeff fl σ A r
    let aTilde := sdExactStepCoeff A r; let rE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r
    let ArE := A.toEuclideanLin rE; let dqE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (q - A *ᵥ r)
    let eE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (flSubAxpyOp fl a r q - (r - a • q))
    (WithLp.toLp 2 (sdNextRes fl σ A r) : EuclideanSpace ℝ (Fin n)) =
      (rE - aTilde • ArE) + ((-(ψ * aTilde)) • ArE - ((1 + ψ) * aTilde) • dqE + eE) := by
  dsimp only; apply WithLp.ofLp_injective 2; ext i; rw [sdNextRes_def]
  change flSubAxpyOp fl (sdStepCoeff fl σ A r) r (flMulVecPermOp fl σ A r) i =
    (r i - sdExactStepCoeff A r * (A *ᵥ r) i) + (-(ψ * sdExactStepCoeff A r) * (A *ᵥ r) i -
      ((1 + ψ) * sdExactStepCoeff A r) * (flMulVecPermOp fl σ A r i - (A *ᵥ r) i) +
      (flSubAxpyOp fl (sdStepCoeff fl σ A r) r (flMulVecPermOp fl σ A r) i -
        (r i - sdStepCoeff fl σ A r * flMulVecPermOp fl σ A r i)))
  rw [ha]; ring

private lemma invEnergyNorm_sd_defect_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (rE dqE eE : EuclideanSpace ℝ (Fin n)) {ψ aTilde : ℝ} (haTilde : 0 < aTilde)
    (h1ψ : 0 < 1 + ψ) :
    invEnergyNorm A ((-(ψ * aTilde)) • A.toEuclideanLin rE - ((1 + ψ) * aTilde) • dqE + eE) ≤
      |ψ| * (aTilde * A.energyNorm rE) + (1 + ψ) * (aTilde * invEnergyNorm A dqE) +
        invEnergyNorm A eE := by
  refine ((invEnergyNorm_add_le hA _ _).trans
    (add_le_add (invEnergyNorm_sub_le hA _ _) le_rfl)).trans_eq ?_
  rw [invEnergyNorm_smul hA, invEnergyNorm_smul hA, abs_neg, abs_mul, abs_of_pos haTilde,
    abs_of_pos (mul_pos h1ψ haTilde), invEnergyNorm_toEuclideanLin hA]; ring

private lemma sdExactStepCoeff_mul_energyNorm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (r : Fin n → ℝ) (hr : r ≠ 0) :
    sdExactStepCoeff A r * A.energyNorm (WithLp.toLp 2 r) ≤ invEnergyNorm A (WithLp.toLp 2 r) := by
  set rE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r
  have hrE_ne : rE ≠ 0 := fun h ↦ hr (congrArg WithLp.ofLp h)
  have hE_pos : 0 < A.energyNorm rE := by
    have hne : A.energyNorm rE ≠ 0 := by rwa [ne_eq, A.energyNorm_eq_zero_iff hA]
    exact lt_of_le_of_ne (A.energyNorm_nonneg rE) (Ne.symm hne)
  have haTilde_eq : sdExactStepCoeff A r = ‖rE‖ ^ 2 / A.energyNorm rE ^ 2 := by
    rw [sdExactStepCoeff_def]; dsimp only
    rw [real_inner_self_eq_norm_sq, energyNorm_sq hA, real_inner_comm]
  rw [haTilde_eq, div_mul_eq_mul_div, sq (A.energyNorm rE), mul_div_mul_right _ _ hE_pos.ne',
    div_le_iff₀ hE_pos, mul_comm (invEnergyNorm A rE)]
  exact sq_norm_le_energyNorm_mul_invEnergyNorm hA rE

private lemma abs_rel_ratio_sub_one_le {θ₁ δ₃ η θ₂ η₀ : ℝ}
    (hη₀_nn : 0 ≤ η₀) (hη₀_le : η₀ ≤ 1 / 16)
    (hθ₁ : |θ₁| ≤ η₀) (hδ₃ : |δ₃| ≤ η₀) (hη : |η| ≤ η₀) (hθ₂ : |θ₂| ≤ 2 * η₀) :
    |(1 + θ₁) * (1 + δ₃) / ((1 + η) * (1 + θ₂)) - 1| ≤ (127 / 20) * η₀ := by
  have h1η : 15 / 16 ≤ 1 + η := by have := (abs_le.mp hη).1; linarith
  have h1θ₂ : 7 / 8 ≤ 1 + θ₂ := by have := (abs_le.mp hθ₂).1; linarith
  have hden_ge : 105 / 128 ≤ (1 + η) * (1 + θ₂) := by nlinarith
  have hden_pos : 0 < (1 + η) * (1 + θ₂) := by linarith
  have hprod1 : |θ₁ * δ₃| ≤ η₀ * (1 / 16) := by
    rw [abs_mul]; exact mul_le_mul hθ₁ (hδ₃.trans hη₀_le) (abs_nonneg _) hη₀_nn
  have hprod2 : |η * θ₂| ≤ η₀ * (2 * (1 / 16)) := by
    rw [abs_mul]; exact mul_le_mul hη (by linarith) (abs_nonneg _) hη₀_nn
  have hdiff_le : |(1 + θ₁) * (1 + δ₃) - (1 + η) * (1 + θ₂)| ≤ (83 / 16) * η₀ := by
    rw [show (1 + θ₁) * (1 + δ₃) - (1 + η) * (1 + θ₂) =
      θ₁ + δ₃ + θ₁ * δ₃ - η - θ₂ - η * θ₂ by ring]
    have := abs_sub (θ₁ + δ₃ + θ₁ * δ₃ - η - θ₂) (η * θ₂)
    have := abs_sub (θ₁ + δ₃ + θ₁ * δ₃ - η) θ₂; have := abs_sub (θ₁ + δ₃ + θ₁ * δ₃) η
    have := abs_add_le (θ₁ + δ₃) (θ₁ * δ₃); have := abs_add_le θ₁ δ₃; linarith
  rw [show (1 + θ₁) * (1 + δ₃) / ((1 + η) * (1 + θ₂)) - 1 =
      ((1 + θ₁) * (1 + δ₃) - (1 + η) * (1 + θ₂)) / ((1 + η) * (1 + θ₂)) by
        field_simp [hden_pos.ne'], abs_div, abs_of_pos hden_pos]
  exact (div_le_div₀ (by positivity) hdiff_le (by norm_num) hden_ge).trans (by linarith)

/-- **One-step perturbation bound for steepest descent**: for SPD `A` (`1 ≤ n`), nonzero `r`,
and `c_A γ_n κ₂(A) ≤ 1 / 16` with no underflow or overflow on any intermediate operation, the
computed denominator `fl(⟨q, r⟩)` and step size `a` are strictly positive, and the stored next
residual satisfies `r⁺ = (I - ã(r) A) r + f` with
`‖f‖_{A⁻¹} ≤ 14 c_A γ_n κ₂(A) ‖r‖_{A⁻¹}`. -/
theorem sd_one_step_error {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {r : Fin n → ℝ} (hr : r ≠ 0) {fl : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hnu : (n : ℝ) * u < 1)
    (hsmall : entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A ≤ 1 / 16)
    (σ : Equiv.Perm (Fin n))
    (hW : SdStepWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ A r) :
    0 < flDotPermOp fl σ (flMulVecPermOp fl σ A r) r ∧
      0 < sdStepCoeff fl σ A r ∧
      ∃ f : EuclideanSpace ℝ (Fin n),
        (WithLp.toLp 2 (sdNextRes fl σ A r) : EuclideanSpace ℝ (Fin n)) =
          ((WithLp.toLp 2 r : EuclideanSpace ℝ (Fin n)) -
            sdExactStepCoeff A r • A.toEuclideanLin (WithLp.toLp 2 r)) + f ∧
        invEnergyNorm A f ≤
          14 * entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A *
            invEnergyNorm A (WithLp.toLp 2 r) := by
  let q := flMulVecPermOp fl σ A r
  let rE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r; let ArE := A.toEuclideanLin rE
  let qE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 q
  let dqE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (q - A *ᵥ r)
  set cA := entryAbsCondFactor A; set gam := gamma n u
  set kap := Matrix.l2CondNumber A; set η₀ := cA * gam * kap
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hrE_pos : 0 < ‖rE‖ := norm_pos_iff.mpr fun h ↦ hr (congrArg WithLp.ofLp h)
  have hrE_sq_pos : 0 < ‖rE‖ ^ 2 := sq_pos_of_pos hrE_pos
  have hAne : A ≠ 0 := hA.isUnit.ne_zero
  have hAnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hcA_ge : 1 ≤ cA := one_le_entryAbsCondFactor hAne
  have hkap_ge : 1 ≤ kap := Matrix.one_le_l2CondNumber hA.isUnit
  have hgam_pos : 0 < gam := gamma_pos hn1 hu hnu
  have hu_le_gam : u ≤ gam := le_gamma_of_one_le hn1 hu.le hnu
  have hη₀_pos : 0 < η₀ := by positivity
  have hgam_le_η₀ : gam ≤ η₀ := (le_mul_of_one_le_left hgam_pos.le hcA_ge).trans
    (le_mul_of_one_le_right (by positivity) hkap_ge)
  have hu_le_η₀ : u ≤ η₀ := hu_le_gam.trans hgam_le_η₀
  have hlamMin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hlamMax_pos : 0 < hA.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hlamMin_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hkap_eq : kap = ‖A‖ / hA.isHermitian.minEigenvalue := by
    rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA
  have hη₀_lam : η₀ * hA.isHermitian.minEigenvalue = cA * gam * ‖A‖ := by
    rw [show η₀ = cA * gam * kap from rfl, hkap_eq, mul_assoc (cA * gam),
      div_mul_cancel₀ _ hlamMin_pos.ne']
  have hAr_ge : hA.isHermitian.minEigenvalue * ‖rE‖ ^ 2 ≤ ⟪ArE, rE⟫_ℝ := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real] using hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner rE
  have hAr_pos : 0 < ⟪ArE, rE⟫_ℝ := lt_of_lt_of_le (mul_pos hlamMin_pos hrE_sq_pos) hAr_ge
  have haTilde_pos : 0 < sdExactStepCoeff A r := by
    rw [sdExactStepCoeff_def]; dsimp only; rw [real_inner_self_eq_norm_sq]
    exact div_pos hrE_sq_pos hAr_pos
  rw [sdStepWithin_def] at hW; rcases hW with ⟨hArW, hrrW, hqrW, hdivW, hsubW⟩
  have hdq_norm : ‖dqE‖ ≤ gam * cA * ‖A‖ * ‖rE‖ := by
    have h1 := norm_flMulVecPermOp_sub_mulVec_le hu.le hnu σ A hArW
    have hcA_mul : cA * ‖A‖ = ‖A.entryAbs‖ := by
      rw [show cA = entryAbsCondFactor A from rfl, entryAbsCondFactor_def]
      field_simp [hAnorm_pos.ne']
    exact h1.trans_eq (by rw [← hcA_mul]; ring)
  have hqE_split : qE = ArE + dqE := by
    apply WithLp.ofLp_injective 2; ext i; simp [qE, ArE, dqE, q, rE]
  have hqr_split : dotProduct q r = ⟪ArE, rE⟫_ℝ + ⟪dqE, rE⟫_ℝ := by
    rw [← inner_withLp_eq_dotProduct q r]; change ⟪qE, rE⟫_ℝ = _; rw [hqE_split, inner_add_left]
  set η : ℝ := ⟪dqE, rE⟫_ℝ / ⟪ArE, rE⟫_ℝ
  have hqr_mul : dotProduct q r = ⟪ArE, rE⟫_ℝ * (1 + η) := by
    rw [hqr_split, mul_add, mul_one, mul_div_cancel₀ _ hAr_pos.ne']
  have hη_le : |η| ≤ η₀ := by
    rw [abs_div, abs_of_pos hAr_pos, div_le_iff₀ hAr_pos]
    have h1 := abs_real_inner_le_norm dqE rE
    have h2 : ‖dqE‖ * ‖rE‖ ≤ cA * gam * ‖A‖ * ‖rE‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hdq_norm (norm_nonneg rE)).trans_eq (by ring)
    have h3 := mul_le_mul_of_nonneg_left hAr_ge hη₀_pos.le
    rw [← mul_assoc, hη₀_lam] at h3; linarith
  have h1η_pos : 0 < 1 + η := by have := (abs_le.mp hη_le).1; linarith
  have hqr_exact_pos : 0 < dotProduct q r := by rw [hqr_mul]; exact mul_pos hAr_pos h1η_pos
  have hrr_eq_norm : dotProduct r r = ‖rE‖ ^ 2 := by
    rw [← inner_withLp_eq_dotProduct, real_inner_self_eq_norm_sq]
  set θ₁ : ℝ := (flDotPermOp fl σ r r - dotProduct r r) / dotProduct r r
  have hfl_rr : flDotPermOp fl σ r r = dotProduct r r * (1 + θ₁) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by linarith [hrr_eq_norm])]; ring
  have hθ₁_le : |θ₁| ≤ gam := by
    have hden_pos : 0 < dotProduct r r := by linarith [hrr_eq_norm]
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have h1 := abs_flDotPermOp_sub_dotProduct_le_norm hu.le hnu σ hrrW
    rwa [mul_assoc, ← sq, ← hrr_eq_norm] at h1
  have hAr_norm : ‖ArE‖ ≤ ‖A‖ * ‖rE‖ := by
    have hm := A.l2_opNorm_mulVec rE
    have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ rE.ofLp) = ArE := rfl
    rwa [heq] at hm
  have hqE_norm : ‖qE‖ ≤ (1 + η₀) * ‖A‖ * ‖rE‖ := by
    have hcg_le : cA * gam ≤ η₀ := le_mul_of_one_le_right (by positivity) hkap_ge
    have h1 := ((norm_add_le ArE dqE).trans (add_le_add hAr_norm hdq_norm)).trans_eq
      (show ‖A‖ * ‖rE‖ + gam * cA * ‖A‖ * ‖rE‖ = (1 + cA * gam) * ‖A‖ * ‖rE‖ by ring)
    rw [hqE_split]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hAnorm_pos.le) hrE_pos.le)
  set θ₂ : ℝ := (flDotPermOp fl σ q r - dotProduct q r) / dotProduct q r
  have hfl_qr : flDotPermOp fl σ q r = dotProduct q r * (1 + θ₂) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hqr_exact_pos.ne']; ring
  have hθ₂_le : |θ₂| ≤ 2 * η₀ := by
    rw [abs_div, abs_of_pos hqr_exact_pos, div_le_iff₀ hqr_exact_pos]
    have hnum_le : |flDotPermOp fl σ q r - dotProduct q r| ≤ gam * (1 + η₀) * ‖A‖ * ‖rE‖ ^ 2 :=
      ((abs_flDotPermOp_sub_dotProduct_le_norm hu.le hnu σ hqrW).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqE_norm hgam_pos.le)
          (norm_nonneg rE))).trans_eq (by ring)
    have h1η_ge : 1 - η₀ ≤ 1 + η := by have := (abs_le.mp hη_le).1; linarith
    have hden_ge : (1 - η₀) * (hA.isHermitian.minEigenvalue * ‖rE‖ ^ 2) ≤ dotProduct q r := by
      rw [hqr_mul]
      exact ((mul_le_mul_of_nonneg_right h1η_ge (by positivity)).trans
        (mul_le_mul_of_nonneg_left hAr_ge (by linarith))).trans_eq (by ring)
    have hconst : gam * (1 + η₀) ≤ 2 * (1 - η₀) * (cA * gam) := by
      have h2 := mul_le_mul_of_nonneg_left hcA_ge (by linarith : 0 ≤ 2 * (1 - η₀))
      have h1 : 1 + η₀ ≤ 2 * (1 - η₀) * cA := by linarith
      exact (mul_le_mul_of_nonneg_left h1 hgam_pos.le).trans_eq (by ring)
    have hscale : gam * (1 + η₀) * (‖A‖ * ‖rE‖ ^ 2) ≤
        2 * η₀ * ((1 - η₀) * (hA.isHermitian.minEigenvalue * ‖rE‖ ^ 2)) :=
      (mul_le_mul_of_nonneg_right hconst (by positivity)).trans_eq (by
        rw [show 2 * (1 - η₀) * (cA * gam) * (‖A‖ * ‖rE‖ ^ 2) =
          2 * (1 - η₀) * (cA * gam * ‖A‖) * ‖rE‖ ^ 2 by ring, ← hη₀_lam]; ring)
    linarith [mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 2 * η₀)]
  have h1θ₂_pos : 0 < 1 + θ₂ := by have := (abs_le.mp hθ₂_le).1; linarith
  have hfl_qr_pos : 0 < flDotPermOp fl σ q r := by rw [hfl_qr]; exact mul_pos hqr_exact_pos h1θ₂_pos
  obtain ⟨δ₃, hδ₃_le, hfl_div⟩ := (isFloatRound_iff _ _ _).mp hdivW
  set ψ : ℝ := sdStepCoeff fl σ A r / sdExactStepCoeff A r - 1
  have ha_mul : sdStepCoeff fl σ A r = sdExactStepCoeff A r * (1 + ψ) := by
    rw [add_sub_cancel, mul_div_cancel₀ _ haTilde_pos.ne']
  have haTilde_dot : sdExactStepCoeff A r = dotProduct r r / ⟪ArE, rE⟫_ℝ := by
    rw [sdExactStepCoeff_def]; dsimp only; rw [inner_withLp_eq_dotProduct]
  have h1ψ_eq : 1 + ψ = (1 + θ₁) * (1 + δ₃) / ((1 + η) * (1 + θ₂)) := by
    rw [add_sub_cancel, sdStepCoeff_def]
    change fl (flDotPermOp fl σ r r / flDotPermOp fl σ q r) / sdExactStepCoeff A r = _
    rw [hfl_div, hfl_rr, hfl_qr, hqr_mul, haTilde_dot]
    have hrr_ne : dotProduct r r ≠ 0 := by linarith [hrr_eq_norm]
    field_simp [hrr_ne, hAr_pos.ne', h1η_pos.ne', h1θ₂_pos.ne']
  have hψ_le : |ψ| ≤ (127 / 20) * η₀ := by
    rw [show ψ = (1 + θ₁) * (1 + δ₃) / ((1 + η) * (1 + θ₂)) - 1 by linarith]
    exact abs_rel_ratio_sub_one_le hη₀_pos.le hsmall
      (hθ₁_le.trans hgam_le_η₀) (hδ₃_le.trans hu_le_η₀) hη_le hθ₂_le
  have h1ψ_pos : 0 < 1 + ψ := by have := (abs_le.mp hψ_le).1; linarith
  have ha_pos : 0 < sdStepCoeff fl σ A r := by rw [ha_mul]; exact mul_pos haTilde_pos h1ψ_pos
  let eE : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (flSubAxpyOp fl (sdStepCoeff fl σ A r) r q - (r - sdStepCoeff fl σ A r • q))
  let f : EuclideanSpace ℝ (Fin n) :=
    (-(ψ * sdExactStepCoeff A r)) • ArE - ((1 + ψ) * sdExactStepCoeff A r) • dqE + eE
  have he_norm : ‖eE‖ ≤ u * ‖rE‖ + 3 * u * sdStepCoeff fl σ A r * ‖qE‖ := by
    have h1 := norm_flSubAxpyOp_sub_le hu.le (by linarith : u ≤ 1) (sdStepCoeff fl σ A r) hsubW
    rwa [abs_of_pos ha_pos] at h1
  have haTilde_energy := sdExactStepCoeff_mul_energyNorm_le hA r hr
  set smin : ℝ := (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹
  have haTilde_norm : sdExactStepCoeff A r * ‖rE‖ ≤ smin * invEnergyNorm A rE :=
    ((mul_le_mul_of_nonneg_left (norm_le_inv_sqrt_minEigenvalue_mul_energyNorm hA rE)
        haTilde_pos.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left haTilde_energy (by positivity))
  have hinv_sq : smin * smin = (hA.isHermitian.minEigenvalue)⁻¹ := by
    rw [show smin = (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ from rfl, ← sq, inv_pow,
      Real.sq_sqrt hlamMin_pos.le]
  have hsqrt_kap : smin * Real.sqrt hA.isHermitian.maxEigenvalue = Real.sqrt kap := by
    rw [show smin = (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ from rfl,
      show kap = Matrix.l2CondNumber A from rfl,
      l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA,
      Real.sqrt_div hlamMax_pos.le, div_eq_inv_mul]
  have hdq_inv : invEnergyNorm A dqE ≤ smin * (gam * cA * ‖A‖ * ‖rE‖) :=
    (invEnergyNorm_le_inv_sqrt_minEigenvalue_mul_norm hA dqE).trans
      (mul_le_mul_of_nonneg_left hdq_norm (by positivity))
  have haTilde_dq : sdExactStepCoeff A r * invEnergyNorm A dqE ≤ η₀ * invEnergyNorm A rE := by
    have h1 : sdExactStepCoeff A r * invEnergyNorm A dqE ≤
        gam * cA * ‖A‖ * smin * (sdExactStepCoeff A r * ‖rE‖) :=
      (mul_le_mul_of_nonneg_left hdq_inv haTilde_pos.le).trans_eq (by ring)
    exact (h1.trans (mul_le_mul_of_nonneg_left haTilde_norm (by positivity))).trans_eq (by
      rw [show gam * cA * ‖A‖ * smin * (smin * invEnergyNorm A rE) =
        (cA * gam * ‖A‖) * (smin * smin) * invEnergyNorm A rE by ring,
        hinv_sq, ← hη₀_lam, mul_inv_cancel_right₀ hlamMin_pos.ne'])
  have h1ψ_le : 1 + ψ ≤ 7 / 5 := by have := (abs_le.mp hψ_le).2; linarith
  have hukap : u * kap ≤ η₀ :=
    (mul_le_mul_of_nonneg_right hu_le_gam (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hgam_pos.le hcA_ge) (by positivity))
  have he_part1 : smin * (u * ‖rE‖) ≤ η₀ * invEnergyNorm A rE := by
    have hsqrt_le : Real.sqrt kap ≤ kap :=
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith) hkap_ge)).trans_eq
        (Real.sqrt_mul_self (by linarith))
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_le_sqrt_maxEigenvalue_mul_invEnergyNorm hA rE) hu.le)
      (by positivity : 0 ≤ smin)
    rw [show smin * (u * (Real.sqrt hA.isHermitian.maxEigenvalue * invEnergyNorm A rE)) =
      u * (smin * Real.sqrt hA.isHermitian.maxEigenvalue) * invEnergyNorm A rE by ring,
      hsqrt_kap] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsqrt_le hu.le).trans hukap) (invEnergyNorm_nonneg A rE))
  have he_part2 : smin * (3 * u * sdStepCoeff fl σ A r * ‖qE‖) ≤
      (9 / 2) * η₀ * invEnergyNorm A rE := by
    have haq : sdStepCoeff fl σ A r * ‖qE‖ ≤
        (7 / 5) * (1 + 1 / 16) * (sdExactStepCoeff A r * ‖A‖ * ‖rE‖) := by
      rw [ha_mul]
      exact (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ψ_le haTilde_pos.le)
          (norm_nonneg qE)).trans (mul_le_mul_of_nonneg_left hqE_norm (by positivity))).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : 1 + η₀ ≤ 1 + 1 / 16) hAnorm_pos.le)
          hrE_pos.le) (by positivity))).trans_eq (by ring)
    have h1 : smin * (3 * u * (sdStepCoeff fl σ A r * ‖qE‖)) ≤
        3 * (7 / 5) * (1 + 1 / 16) * (u * ‖A‖) * (smin * smin) * invEnergyNorm A rE :=
      (((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haq (by positivity))
          (by positivity : 0 ≤ smin)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left haTilde_norm
          (by positivity : 0 ≤ 3 * (7 / 5) * (1 + 1 / 16) * (u * ‖A‖) * smin))).trans_eq
        (by ring)
    have h2 : 3 * (7 / 5) * (1 + 1 / 16) * (u * ‖A‖) * (smin * smin) * invEnergyNorm A rE =
        3 * (7 / 5) * (1 + 1 / 16) * (u * kap) * invEnergyNorm A rE := by
      rw [hinv_sq, hkap_eq]; field_simp [hlamMin_pos.ne']
    rw [show smin * (3 * u * sdStepCoeff fl σ A r * ‖qE‖) =
      smin * (3 * u * (sdStepCoeff fl σ A r * ‖qE‖)) by ring]
    exact (h1.trans_eq h2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (invEnergyNorm_nonneg A rE))
  have he_inv : invEnergyNorm A eE ≤ (1 + 9 / 2) * η₀ * invEnergyNorm A rE := by
    have h1 := (invEnergyNorm_le_inv_sqrt_minEigenvalue_mul_norm hA eE).trans
      (mul_le_mul_of_nonneg_left he_norm (by positivity))
    linarith [he_part1, he_part2]
  have hf_bound : invEnergyNorm A f ≤ 14 * cA * gam * kap * invEnergyNorm A (WithLp.toLp 2 r) := by
    have hdef := invEnergyNorm_sd_defect_le hA rE dqE eE haTilde_pos h1ψ_pos
    have ht1 : |ψ| * (sdExactStepCoeff A r * A.energyNorm rE) ≤
        (127 / 20) * η₀ * invEnergyNorm A rE :=
      (mul_le_mul_of_nonneg_right hψ_le (mul_nonneg haTilde_pos.le (A.energyNorm_nonneg rE))).trans
        ((mul_le_mul_of_nonneg_left haTilde_energy (by positivity)).trans_eq (by ring))
    have ht2 : (1 + ψ) * (sdExactStepCoeff A r * invEnergyNorm A dqE) ≤
        (7 / 5) * η₀ * invEnergyNorm A rE :=
      (mul_le_mul_of_nonneg_right h1ψ_le
        (mul_nonneg haTilde_pos.le (invEnergyNorm_nonneg A dqE))).trans
        ((mul_le_mul_of_nonneg_left haTilde_dq (by positivity)).trans_eq (by ring))
    have hsum : invEnergyNorm A f ≤
        ((127 / 20 : ℝ) + 7 / 5 + (1 + 9 / 2)) * (η₀ * invEnergyNorm A rE) := by linarith
    have h14 : (127 / 20 : ℝ) + 7 / 5 + (1 + 9 / 2) ≤ 14 := by norm_num
    exact (hsum.trans (mul_le_mul_of_nonneg_right h14
      (mul_nonneg hη₀_pos.le (invEnergyNorm_nonneg A rE)))).trans_eq (by
        dsimp only [rE]; rw [show η₀ = cA * gam * kap from rfl]; ring)
  exact ⟨hfl_qr_pos, ha_pos, f, sdNextRes_pert_decomp σ A r ψ ha_mul, hf_bound⟩

/-- Specialization of `sd_one_step_error` to binary round-to-nearest arithmetic agreeing with
`rnBinade p` on `InNormalRange p eMin eMax`. -/
theorem sd_one_step_error_inNormalRange {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {r : Fin n → ℝ} (hr : r ≠ 0) (hnu : (n : ℝ) * unitRoundoff p < 1)
    (hsmall : entryAbsCondFactor A * gamma n (unitRoundoff p) * Matrix.l2CondNumber A ≤ 1 / 16)
    (σ : Equiv.Perm (Fin n))
    (hW : SdStepWithin fl (InNormalRange p eMin eMax) σ A r) :
    0 < flDotPermOp fl σ (flMulVecPermOp fl σ A r) r ∧ 0 < sdStepCoeff fl σ A r ∧
      ∃ f : EuclideanSpace ℝ (Fin n),
        (WithLp.toLp 2 (sdNextRes fl σ A r) : EuclideanSpace ℝ (Fin n)) =
          ((WithLp.toLp 2 r : EuclideanSpace ℝ (Fin n)) -
            sdExactStepCoeff A r • A.toEuclideanLin (WithLp.toLp 2 r)) + f ∧
        invEnergyNorm A f ≤
          14 * entryAbsCondFactor A * gamma n (unitRoundoff p) * Matrix.l2CondNumber A *
            invEnergyNorm A (WithLp.toLp 2 r) :=
  sd_one_step_error hA hr (unitRoundoff_pos p) hnu hsmall σ (hW.to_isFloatRound hfl)

end SteepestDescentOneStep

/-! ### Geometric decrease of the recursively updated residual -/

section SteepestDescentConvergence

/-- Per-step `A⁻¹`-norm contraction factor
`θ = (κ₂(A) - 1) / (κ₂(A) + 1) + 14 c_A γ_n κ₂(A)`. -/
noncomputable def sdContractionFactor (n : ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) +
    14 * entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A

theorem sdContractionFactor_def (n : ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    sdContractionFactor n u A =
      (Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) +
        14 * entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A := by rfl

theorem sdContractionFactor_nonneg {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    0 ≤ sdContractionFactor n u A := by
  have := Matrix.one_le_l2CondNumber hA.isUnit
  have := one_le_entryAbsCondFactor hA.isUnit.ne_zero
  have := gamma_nonneg hu hnu; rw [sdContractionFactor_def]; positivity

theorem sdContractionFactor_le_one_sub_inv {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {u : ℝ}
    (hcond : 14 * entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A *
      (Matrix.l2CondNumber A + 1) ≤ 1) :
    sdContractionFactor n u A ≤ 1 - 1 / (Matrix.l2CondNumber A + 1) := by
  have hkap := Matrix.one_le_l2CondNumber hA.isUnit
  have hden : 0 < Matrix.l2CondNumber A + 1 := by linarith
  have hterm := (le_div_iff₀ hden).mpr hcond
  have hid : (Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) +
      1 / (Matrix.l2CondNumber A + 1) = 1 - 1 / (Matrix.l2CondNumber A + 1) := by
    field_simp [hden.ne']; ring
  rw [sdContractionFactor_def]; linarith

theorem sdContractionFactor_lt_one {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {u : ℝ}
    (hcond : 14 * entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A *
      (Matrix.l2CondNumber A + 1) ≤ 1) :
    sdContractionFactor n u A < 1 := by
  have hkap := Matrix.one_le_l2CondNumber hA.isUnit
  have hinv : 0 < 1 / (Matrix.l2CondNumber A + 1) := by positivity
  linarith [sdContractionFactor_le_one_sub_inv hA hcond]

private lemma small_of_sd_condition {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {u : ℝ}
    (hcond : 14 * entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A *
      (Matrix.l2CondNumber A + 1) ≤ 1) :
    entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A ≤ 1 / 16 := by
  have hkap := Matrix.one_le_l2CondNumber hA.isUnit
  have hhalf : 1 / (Matrix.l2CondNumber A + 1) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hterm := ((le_div_iff₀ (by linarith : 0 < Matrix.l2CondNumber A + 1)).mpr hcond).trans hhalf
  linarith

private lemma geometric_convergence_of_defect {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (fl : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (x0 r0 : Fin n → ℝ) (k : ℕ)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 / (Matrix.l2CondNumber A + 1))
    (hstep : ∀ j < k, let s := sdIterFrom fl σ A x0 r0 j; s.2 ≠ 0 →
      ∃ f : EuclideanSpace ℝ (Fin n),
        (WithLp.toLp 2 (sdNextRes fl σ A s.2) : EuclideanSpace ℝ (Fin n)) =
          ((WithLp.toLp 2 s.2 : EuclideanSpace ℝ (Fin n)) -
            sdExactStepCoeff A s.2 • A.toEuclideanLin (WithLp.toLp 2 s.2)) + f ∧
        invEnergyNorm A f ≤ δ * invEnergyNorm A (WithLp.toLp 2 s.2)) :
    (∀ j < k,
      invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (j + 1)).2) ≤
        ((Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) + δ) *
          invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2) ∧
      invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (j + 1)).2) ≤
        (1 - 1 / (Matrix.l2CondNumber A + 1)) *
          invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2)) ∧
    (∀ j ≤ k,
      invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2) ≤
        ((Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) + δ) ^ j *
          invEnergyNorm A (WithLp.toLp 2 r0) ∧
      invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2) ≤
        (1 - 1 / (Matrix.l2CondNumber A + 1)) ^ j * invEnergyNorm A (WithLp.toLp 2 r0) ∧
      ‖(WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2 : EuclideanSpace ℝ (Fin n))‖ ≤
        Real.sqrt (Matrix.l2CondNumber A) * (1 - 1 / (Matrix.l2CondNumber A + 1)) ^ j *
          ‖(WithLp.toLp 2 r0 : EuclideanSpace ℝ (Fin n))‖) := by
  set θ := (Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) + δ
  set α := 1 - 1 / (Matrix.l2CondNumber A + 1)
  have hkap := Matrix.one_le_l2CondNumber hA.isUnit
  have hden : 0 < Matrix.l2CondNumber A + 1 := by linarith
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ α := by
    have hid : (Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) +
        1 / (Matrix.l2CondNumber A + 1) = 1 - 1 / (Matrix.l2CondNumber A + 1) := by
      field_simp [hden.ne']; ring
    linarith
  have hα_nn : 0 ≤ α := hθ_nn.trans hθ_le
  have hone : ∀ j < k, invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (j + 1)).2) ≤
      θ * invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2) := by
    intro j hj; set s := sdIterFrom fl σ A x0 r0 j
    set rj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 s.2; rw [sdIterFrom_succ]
    by_cases hr0 : s.2 = 0
    · have hrj0 : rj = 0 := by apply WithLp.ofLp_injective 2; exact hr0
      rw [hr0, sdStep_zero_res, hrj0]; simp [invEnergyNorm_zero]
    · have hrj_ne : rj ≠ 0 := fun h ↦ hr0 (congrArg WithLp.ofLp h)
      rw [sdStep_of_ne_zero fl σ A _ hr0, sdStepRaw_snd_eq_sdNextRes]
      obtain ⟨f, hf_eq, hf_le⟩ := hstep j hj hr0
      have hexact := invEnergyNorm_sd_exact_contraction hA hrj_ne; dsimp only at hexact; rw [hf_eq]
      exact ((invEnergyNorm_add_le hA _ _).trans (add_le_add hexact hf_le)).trans_eq (by ring)
  refine ⟨fun j hj ↦ ⟨hone j hj, (hone j hj).trans
      (mul_le_mul_of_nonneg_right hθ_le (invEnergyNorm_nonneg A _))⟩, fun j hj ↦ ?_⟩
  induction j with
  | zero =>
    have hsqrt1 : 1 ≤ Real.sqrt (Matrix.l2CondNumber A) := by simpa using Real.sqrt_le_sqrt hkap
    simp only [sdIterFrom_zero, pow_zero, one_mul, le_refl, true_and]
    nlinarith [norm_nonneg (WithLp.toLp 2 r0 : EuclideanSpace ℝ (Fin n))]
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_le hj; obtain ⟨ih_θ, -, -⟩ := ih hm.le
    have hθm : invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (m + 1)).2) ≤
        θ ^ (m + 1) * invEnergyNorm A (WithLp.toLp 2 r0) := by
      rw [pow_succ', mul_assoc]; exact (hone m hm).trans (mul_le_mul_of_nonneg_left ih_θ hθ_nn)
    have hαm : invEnergyNorm A (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (m + 1)).2) ≤
        α ^ (m + 1) * invEnergyNorm A (WithLp.toLp 2 r0) :=
      hθm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ_nn hθ_le _)
        (invEnergyNorm_nonneg A _))
    have h2m : ‖(WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (m + 1)).2 : EuclideanSpace ℝ (Fin n))‖ ≤
        Real.sqrt (Matrix.l2CondNumber A) * α ^ (m + 1) *
          ‖(WithLp.toLp 2 r0 : EuclideanSpace ℝ (Fin n))‖ := by
      have h1 := norm_le_sqrt_maxEigenvalue_mul_invEnergyNorm hA
        (WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (m + 1)).2)
      have h2 := invEnergyNorm_le_inv_sqrt_minEigenvalue_mul_norm hA (WithLp.toLp 2 r0)
      have hlamMax_pos : 0 < hA.isHermitian.maxEigenvalue :=
        lt_of_lt_of_le hA.minEigenvalue_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
      have hsqrt_kap : Real.sqrt hA.isHermitian.maxEigenvalue *
          (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ = Real.sqrt (Matrix.l2CondNumber A) := by
        rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA,
          Real.sqrt_div hlamMax_pos.le, div_eq_mul_inv]
      exact (h1.trans (mul_le_mul_of_nonneg_left
        (hαm.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hα_nn _)))
        (Real.sqrt_nonneg _))).trans_eq (by rw [← hsqrt_kap]; ring)
    exact ⟨hθm, hαm, h2m⟩

/-- **Geometric decrease of the recursively updated residual of steepest descent**: for SPD `A`
satisfying `14 c_A γ_n κ₂(A) (κ₂(A) + 1) ≤ 1`, if every nonzero step before `k` satisfies the
relative-error model `IsFloatRound u` (without underflow or overflow), then at every step `j < k`
the stored residual contracts by `θ ≤ 1 - 1 / (κ₂(A) + 1)` in `‖·‖_{A⁻¹}`, and for all `j ≤ k`,
`‖r_j‖_{A⁻¹} ≤ θ ^ j ‖r₀‖_{A⁻¹} ≤ (1 - 1 / (κ₂(A) + 1)) ^ j ‖r₀‖_{A⁻¹}` and
`‖r_j‖₂ ≤ √(κ₂(A)) (1 - 1 / (κ₂(A) + 1)) ^ j ‖r₀‖₂`. -/
theorem sd_residual_geometric_convergence {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {fl : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hnu : (n : ℝ) * u < 1)
    (hcond : 14 * entryAbsCondFactor A * gamma n u * Matrix.l2CondNumber A *
      (Matrix.l2CondNumber A + 1) ≤ 1)
    (σ : Equiv.Perm (Fin n)) (x0 r0 : Fin n → ℝ) (k : ℕ)
    (hW : ∀ i < k, let s := sdIterFrom fl σ A x0 r0 i
      s.2 ≠ 0 → SdStepWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ A s.2) :
    let θ := sdContractionFactor n u A; let α := 1 - 1 / (Matrix.l2CondNumber A + 1)
    (∀ j < k,
      let rj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2
      let rj1 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (j + 1)).2
      invEnergyNorm A rj1 ≤ θ * invEnergyNorm A rj ∧ invEnergyNorm A rj1 ≤ α * invEnergyNorm A rj) ∧
      (∀ j ≤ k,
        let rj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2
        let r0E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r0
        invEnergyNorm A rj ≤ θ ^ j * invEnergyNorm A r0E ∧
          invEnergyNorm A rj ≤ α ^ j * invEnergyNorm A r0E ∧
          ‖rj‖ ≤ Real.sqrt (Matrix.l2CondNumber A) * α ^ j * ‖r0E‖) := by
  have hkap := Matrix.one_le_l2CondNumber hA.isUnit
  have hcA := one_le_entryAbsCondFactor hA.isUnit.ne_zero
  have hgam := gamma_nonneg hu.le hnu
  simpa only [sdContractionFactor_def] using geometric_convergence_of_defect hA fl σ x0 r0 k
    (by positivity) ((le_div_iff₀ (by linarith)).mpr hcond) fun j hj hr0 ↦
      (sd_one_step_error hA hr0 hu hnu (small_of_sd_condition hA hcond) σ (hW j hj hr0)).2.2

/-- Specialization of `sd_residual_geometric_convergence` to `sdIter` in binary round-to-nearest
arithmetic with normal range `InNormalRange p eMin eMax`. -/
theorem sd_iter_geometric_convergence_inNormalRange {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hnu : (n : ℝ) * unitRoundoff p < 1)
    (hcond : 14 * entryAbsCondFactor A * gamma n (unitRoundoff p) * Matrix.l2CondNumber A *
      (Matrix.l2CondNumber A + 1) ≤ 1)
    (σ : Equiv.Perm (Fin n)) (b x0 : Fin n → ℝ) (k : ℕ)
    (hW : ∀ i < k, let s := sdIter fl σ A b x0 i
      s.2 ≠ 0 → SdStepWithin fl (InNormalRange p eMin eMax) σ A s.2) :
    ∀ j ≤ k,
      let rj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdIter fl σ A b x0 j).2
      let r0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdInitRes fl σ A b x0)
      let α := 1 - 1 / (Matrix.l2CondNumber A + 1)
      invEnergyNorm A rj ≤ α ^ j * invEnergyNorm A r0 ∧
        ‖rj‖ ≤ Real.sqrt (Matrix.l2CondNumber A) * α ^ j * ‖r0‖ := by
  intro j hj
  have hmain := sd_residual_geometric_convergence hA (unitRoundoff_pos p) hnu hcond σ x0
    (sdInitRes fl σ A b x0) k (fun i hi hr0 ↦ by
      rw [← sdIter_def] at hr0 ⊢; exact (hW i hi hr0).to_isFloatRound hfl)
  obtain ⟨-, hα, h2⟩ := hmain.2 j hj; simpa only [sdIter_def] using And.intro hα h2

/-- In the unbounded-exponent binary round-to-nearest model `rnBinade p`, under
`14 c_A γ_n κ₂(A) (κ₂(A) + 1) ≤ 1`, the stored steepest-descent residual falls below every
positive threshold `ε > 0` in finitely many steps. -/
theorem sd_iter_eventually_lt_rnBinade (p : ℕ) {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hnu : (n : ℝ) * unitRoundoff p < 1)
    (hcond : 14 * entryAbsCondFactor A * gamma n (unitRoundoff p) * Matrix.l2CondNumber A *
      (Matrix.l2CondNumber A + 1) ≤ 1)
    (σ : Equiv.Perm (Fin n)) (b x0 : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ j ≥ K,
      ‖(WithLp.toLp 2 (sdIter (rnBinade p) σ A b x0 j).2 : EuclideanSpace ℝ (Fin n))‖ < ε := by
  let r0E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdInitRes (rnBinade p) σ A b x0)
  let α : ℝ := 1 - 1 / (Matrix.l2CondNumber A + 1)
  have hkap := Matrix.one_le_l2CondNumber hA.isUnit
  have hα_nn : 0 ≤ α := by
    have : 1 / (Matrix.l2CondNumber A + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have hα_lt : α < 1 := sub_lt_self 1 (by positivity)
  let C : ℝ := Real.sqrt (Matrix.l2CondNumber A) * ‖r0E‖ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos) hα_lt
  refine ⟨K, fun j hj ↦ ?_⟩
  have hmain := sd_residual_geometric_convergence hA (unitRoundoff_pos p) hnu hcond σ x0
    (sdInitRes (rnBinade p) σ A b x0) j
    (fun _ _ _ ↦ sdStepWithin_of_forall (fun z ↦ isFloatRound_rnBinade p z) σ A _)
  obtain ⟨-, -, h2⟩ := hmain.2 j le_rfl; rw [← sdIter_def] at h2
  have hlt_C : α ^ j * C < ε :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα_nn hα_lt.le hj) hC_pos.le).trans_lt
      (mul_lt_mul_of_pos_right hK hC_pos)).trans_eq (div_mul_cancel₀ _ hC_pos.ne')
  nlinarith [pow_nonneg hα_nn j]

end SteepestDescentConvergence

/-! ### Sharper diagonal-matrix analysis (`7 γ_{n+1} (κ₂(A) + 1) ≤ 1`) -/

section SteepestDescentDiagonal

/-- Per-step `A⁻¹`-norm contraction factor for positive diagonal matrices:
`θ_diag = (κ₂(A) - 1) / (κ₂(A) + 1) + 7 γ_{n+1}`. -/
noncomputable def sdDiagContractionFactor (n : ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) + 7 * gamma (n + 1) u

theorem sdDiagContractionFactor_def (n : ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    sdDiagContractionFactor n u A =
      (Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1) + 7 * gamma (n + 1) u := by rfl

private lemma invEnergyNorm_sq_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ (Fin n)) :
    invEnergyNorm (Matrix.diagonal d) x ^ 2 = ∑ i : Fin n, (d i)⁻¹ * (x.ofLp i) ^ 2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  have hA : A.PosDef := Matrix.PosDef.diagonal hd
  have hinv_eq : A⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := Matrix.inv_eq_right_inv <| by
    rw [show A = Matrix.diagonal d from rfl, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i).ne']
    · simp [hij]
  rw [invEnergyNorm_sq hA, hinv_eq, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Matrix.diagonal (fun j ↦ (d j)⁻¹) *ᵥ x.ofLp) i * x.ofLp i = (d i)⁻¹ * (x.ofLp i) ^ 2
  rw [Matrix.mulVec_diagonal]; ring

private lemma energyNorm_sq_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.diagonal d).energyNorm x ^ 2 = ∑ i : Fin n, d i * (x.ofLp i) ^ 2 := by
  rw [energyNorm_sq (Matrix.PosDef.diagonal hd), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Matrix.diagonal d *ᵥ x.ofLp) i * x.ofLp i = d i * (x.ofLp i) ^ 2
  rw [Matrix.mulVec_diagonal]; ring

private lemma invEnergyNorm_le_of_entry_bound_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (v w : EuclideanSpace ℝ (Fin n)) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ i, |v.ofLp i| ≤ c * |w.ofLp i|) :
    invEnergyNorm (Matrix.diagonal d) v ≤ c * invEnergyNorm (Matrix.diagonal d) w := by
  refine (sq_le_sq₀ (invEnergyNorm_nonneg _ v) (mul_nonneg hc (invEnergyNorm_nonneg _ w))).mp ?_
  rw [mul_pow, invEnergyNorm_sq_diagonal hd v, invEnergyNorm_sq_diagonal hd w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : (v.ofLp i) ^ 2 ≤ (c * w.ofLp i) ^ 2 := by
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  nlinarith [inv_nonneg.mpr (hd i).le]

private lemma invEnergyNorm_le_energyNorm_of_entry_bound_diagonal {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (v rE : EuclideanSpace ℝ (Fin n)) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ i, |v.ofLp i| ≤ c * (d i * |rE.ofLp i|)) :
    invEnergyNorm (Matrix.diagonal d) v ≤ c * (Matrix.diagonal d).energyNorm rE := by
  refine (sq_le_sq₀ (invEnergyNorm_nonneg _ v)
    (mul_nonneg hc ((Matrix.diagonal d).energyNorm_nonneg rE))).mp ?_
  rw [mul_pow, invEnergyNorm_sq_diagonal hd v, energyNorm_sq_diagonal hd rE, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : (v.ofLp i) ^ 2 ≤ (c * (d i * rE.ofLp i)) ^ 2 := by
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  exact (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (hd i).le)).trans_eq
    (by field_simp [(hd i).ne'])

private lemma one_add_mul_one_add_gamma_sub_one_le {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hn1u : ((n + 1 : ℕ) : ℝ) * u < 1) : (1 + u) * (1 + gamma n u) - 1 ≤ gamma (n + 1) u := by
  have hnu : (n : ℝ) * u < 1 := by
    have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    nlinarith
  have hden_n : 0 < 1 - (n : ℝ) * u := sub_pos.mpr hnu
  have hden_n1 : 0 < 1 - ((n + 1 : ℕ) : ℝ) * u := sub_pos.mpr hn1u
  rw [gamma_def, gamma_def]
  have h1 : 1 + (n : ℝ) * u / (1 - (n : ℝ) * u) = 1 / (1 - (n : ℝ) * u) := by
    field_simp [hden_n.ne']; ring
  have h2 : ((n + 1 : ℕ) : ℝ) * u / (1 - ((n + 1 : ℕ) : ℝ) * u) =
      1 / (1 - ((n + 1 : ℕ) : ℝ) * u) - 1 := by field_simp [hden_n1.ne']; ring
  have hquot : (1 + u) / (1 - (n : ℝ) * u) ≤ 1 / (1 - ((n + 1 : ℕ) : ℝ) * u) := by
    rw [div_le_div_iff₀ hden_n hden_n1]; push_cast
    nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) n]
  rw [h1, h2, mul_one_div]; linarith

private lemma diagonal_defect_scalar_bound {u g ψ invE rE norm_dq norm_e : ℝ}
    (hu0 : 0 ≤ u) (hug : u ≤ g) (hg : g ≤ 1 / 14)
    (hinvE0 : 0 ≤ invE) (hrE0 : 0 ≤ rE) (hinvE_le : invE ≤ rE) (hdq0 : 0 ≤ norm_dq)
    (hψ_abs : |ψ| ≤ 2 * g / (1 - g)) (h1ψ0 : 0 ≤ 1 + ψ) (h1ψ_le : 1 + ψ ≤ (1 + g) / (1 - g))
    (hdq : norm_dq ≤ u * invE)
    (he : norm_e ≤ u * rE + (2 * u + u ^ 2) * (1 + ψ) * (1 + u) * invE) :
    |ψ| * invE + (1 + ψ) * norm_dq + norm_e ≤ 7 * g * rE := by
  have hg0 : 0 ≤ g := hu0.trans hug
  have hden : 0 < 1 - g := by linarith
  have hrat : 2 / (1 - g) + (1 + g) / (1 - g) + 1 + (2 + g) * (1 + g) ^ 2 / (1 - g) ≤ 7 := by
    rw [show 2 / (1 - g) + (1 + g) / (1 - g) + 1 + (2 + g) * (1 + g) ^ 2 / (1 - g) =
      (2 + (1 + g) + (1 - g) + (2 + g) * (1 + g) ^ 2) / (1 - g) by field_simp [hden.ne'],
      div_le_iff₀ hden]; nlinarith [sq_nonneg g]
  have ht1 : |ψ| * invE ≤ (2 * g / (1 - g)) * rE :=
    mul_le_mul hψ_abs hinvE_le hinvE0 (div_nonneg (by linarith) hden.le)
  have hdq_rE : norm_dq ≤ g * rE := hdq.trans (mul_le_mul hug hinvE_le hinvE0 hg0)
  have ht2 : (1 + ψ) * norm_dq ≤ ((1 + g) / (1 - g)) * g * rE :=
    (mul_le_mul h1ψ_le hdq_rE hdq0 (div_nonneg (by linarith) hden.le)).trans_eq (by ring)
  have h3a : u * rE ≤ g * rE := mul_le_mul_of_nonneg_right hug hrE0
  have hq1 : 2 * u + u ^ 2 ≤ (2 + g) * g := by nlinarith
  have hq2 : (1 + ψ) * (1 + u) ≤ (1 + g) ^ 2 / (1 - g) :=
    (mul_le_mul h1ψ_le (by linarith : 1 + u ≤ 1 + g) (by linarith)
      (div_nonneg (by linarith) hden.le)).trans_eq (by ring)
  have h3b : (2 * u + u ^ 2) * (1 + ψ) * (1 + u) * invE ≤
      ((2 + g) * (1 + g) ^ 2 / (1 - g)) * g * rE := by
    rw [show (2 * u + u ^ 2) * (1 + ψ) * (1 + u) * invE =
      ((2 * u + u ^ 2) * ((1 + ψ) * (1 + u))) * invE by ring]
    exact (mul_le_mul (mul_le_mul hq1 hq2 (mul_nonneg h1ψ0 (by linarith)) (by nlinarith))
      hinvE_le hinvE0 (by positivity)).trans_eq (by ring)
  have hsum : |ψ| * invE + (1 + ψ) * norm_dq + norm_e ≤
      (2 * g / (1 - g)) * rE + ((1 + g) / (1 - g)) * g * rE +
        (g * rE + ((2 + g) * (1 + g) ^ 2 / (1 - g)) * g * rE) := by linarith
  exact ((hsum.trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hrat (mul_nonneg hg0 hrE0))).trans_eq (by ring)

/-- **One-step perturbation bound for positive diagonal matrices**: when `A = Matrix.diagonal d`
with `0 < d i`, `7 γ_{n+1} ≤ 1 / 2`, and `|fl(A r)_i - (A r)_i| ≤ u |(A r)_i|` (which holds
automatically for binary round-to-nearest arithmetic via `flMulVecPermOp_diagonal_eq`), the
computed denominator `fl(⟨q, r⟩)` and step size `a` are strictly positive and the stored next
residual satisfies `r⁺ = (I - ã(r) A) r + f` with `‖f‖_{A⁻¹} ≤ 7 γ_{n+1} ‖r‖_{A⁻¹}`. -/
theorem sd_diagonal_one_step_error {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {r : Fin n → ℝ} (hr : r ≠ 0) {fl : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hn1u : ((n + 1 : ℕ) : ℝ) * u < 1) (hg : 7 * gamma (n + 1) u ≤ 1 / 2)
    (σ : Equiv.Perm (Fin n))
    (hW : SdStepWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ (Matrix.diagonal d) r)
    (hq_diag : ∀ i, IsFloatRound u (d i * r i)
      (flMulVecPermOp fl σ (Matrix.diagonal d) r i)) :
    let A := Matrix.diagonal d
    0 < flDotPermOp fl σ (flMulVecPermOp fl σ A r) r ∧ 0 < sdStepCoeff fl σ A r ∧
      ∃ f : EuclideanSpace ℝ (Fin n),
        (WithLp.toLp 2 (sdNextRes fl σ A r) : EuclideanSpace ℝ (Fin n)) =
          ((WithLp.toLp 2 r : EuclideanSpace ℝ (Fin n)) -
            sdExactStepCoeff A r • A.toEuclideanLin (WithLp.toLp 2 r)) + f ∧
        invEnergyNorm A f ≤ 7 * gamma (n + 1) u * invEnergyNorm A (WithLp.toLp 2 r) := by
  dsimp only
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  have hA : A.PosDef := Matrix.PosDef.diagonal hd
  let q := flMulVecPermOp fl σ A r
  let rE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r; let ArE := A.toEuclideanLin rE
  let qE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 q
  let dqE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (q - A *ᵥ r)
  set g : ℝ := gamma (n + 1) u
  have hnu : (n : ℝ) * u < 1 := by
    have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    nlinarith
  have hg_pos : 0 < g := gamma_pos (by omega) hu hn1u
  have hg_le : g ≤ 1 / 14 := by linarith
  have hu_le_g : u ≤ g := le_gamma_of_one_le (by omega) hu.le hn1u
  have hrE_ne : rE ≠ 0 := fun h ↦ hr (congrArg WithLp.ofLp h)
  have hrE_pos : 0 < ‖rE‖ := norm_pos_iff.mpr hrE_ne
  have hAr_pos : 0 < ⟪ArE, rE⟫_ℝ := by
    rw [real_inner_comm, ← energyNorm_sq hA]
    have hne : A.energyNorm rE ≠ 0 := by rwa [ne_eq, A.energyNorm_eq_zero_iff hA]
    exact sq_pos_of_pos (lt_of_le_of_ne (A.energyNorm_nonneg rE) (Ne.symm hne))
  have haTilde_pos : 0 < sdExactStepCoeff A r := by
    rw [sdExactStepCoeff_def]; dsimp only; rw [real_inner_self_eq_norm_sq]
    exact div_pos (sq_pos_of_pos hrE_pos) hAr_pos
  rw [sdStepWithin_def] at hW; rcases hW with ⟨-, hrrW, hqrW, hdivW, hsubW⟩
  choose δq hδq_le hδq_eq using fun i ↦ (isFloatRound_iff _ _ _).mp (hq_diag i)
  have hq_nonneg_prod : ∀ i, 0 ≤ q i * r i := fun i ↦ by
    rw [show q i = d i * r i * (1 + δq i) from hδq_eq i,
      show d i * r i * (1 + δq i) * r i = d i * (1 + δq i) * (r i) ^ 2 by ring]
    have h1 : 0 ≤ 1 + δq i := by have := (abs_le.mp (hδq_le i)).1; linarith
    exact mul_nonneg (mul_nonneg (hd i).le h1) (sq_nonneg _)
  have hAr_dot : ⟪ArE, rE⟫_ℝ = ∑ i : Fin n, d i * (r i) ^ 2 := by
    rw [inner_withLp_eq_dotProduct, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (Matrix.diagonal d *ᵥ r) i * r i = d i * (r i) ^ 2; rw [Matrix.mulVec_diagonal]; ring
  have hqr_rel_u : |dotProduct q r - ⟪ArE, rE⟫_ℝ| ≤ u * ⟪ArE, rE⟫_ℝ := by
    rw [dotProduct, hAr_dot, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [show q i = d i * r i * (1 + δq i) from hδq_eq i,
      show d i * r i * (1 + δq i) * r i - d i * (r i) ^ 2 = δq i * (d i * (r i) ^ 2) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg (hd i).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hδq_le i) (mul_nonneg (hd i).le (sq_nonneg _))
  have hfl_qr_rel_n : |flDotPermOp fl σ q r - dotProduct q r| ≤ gamma n u * dotProduct q r := by
    have h1 := abs_flDotPermOp_sub_dotProduct_le_gamma hu.le hnu σ hqrW
    have habs : dotProduct (fun i ↦ |q i|) (fun i ↦ |r i|) = dotProduct q r :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← abs_mul, abs_of_nonneg (hq_nonneg_prod i)]
    rwa [habs] at h1
  set τ_den : ℝ := (flDotPermOp fl σ q r - ⟪ArE, rE⟫_ℝ) / ⟪ArE, rE⟫_ℝ
  have hfl_qr_eq : flDotPermOp fl σ q r = ⟪ArE, rE⟫_ℝ * (1 + τ_den) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hAr_pos.ne']; ring
  have hτ_den_le : |τ_den| ≤ g := by
    rw [abs_div, abs_of_pos hAr_pos, div_le_iff₀ hAr_pos]
    have hqr_le : dotProduct q r ≤ (1 + u) * ⟪ArE, rE⟫_ℝ := by
      have := (abs_le.mp hqr_rel_u).2; linarith
    have h1 := abs_add_le (flDotPermOp fl σ q r - dotProduct q r) (dotProduct q r - ⟪ArE, rE⟫_ℝ)
    rw [show (flDotPermOp fl σ q r - dotProduct q r) + (dotProduct q r - ⟪ArE, rE⟫_ℝ) =
      flDotPermOp fl σ q r - ⟪ArE, rE⟫_ℝ by ring] at h1
    have h2 : gamma n u * dotProduct q r ≤ gamma n u * ((1 + u) * ⟪ArE, rE⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hqr_le (gamma_nonneg hu.le hnu)
    have h3 : gamma n u * ((1 + u) * ⟪ArE, rE⟫_ℝ) + u * ⟪ArE, rE⟫_ℝ =
        ((1 + u) * (1 + gamma n u) - 1) * ⟪ArE, rE⟫_ℝ := by ring
    exact (by linarith : |flDotPermOp fl σ q r - ⟪ArE, rE⟫_ℝ| ≤
        ((1 + u) * (1 + gamma n u) - 1) * ⟪ArE, rE⟫_ℝ).trans
      (mul_le_mul_of_nonneg_right (one_add_mul_one_add_gamma_sub_one_le hu.le hn1u) hAr_pos.le)
  have h1τ_den_pos : 0 < 1 + τ_den := by have := (abs_le.mp hτ_den_le).1; linarith
  have hfl_qr_pos : 0 < flDotPermOp fl σ q r := by rw [hfl_qr_eq]; exact mul_pos hAr_pos h1τ_den_pos
  have hrr_pos : 0 < dotProduct r r := by
    rw [← inner_withLp_eq_dotProduct, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hrE_pos
  have hfl_rr_rel : |flDotPermOp fl σ r r - dotProduct r r| ≤ gamma n u * dotProduct r r := by
    have h1 := abs_flDotPermOp_sub_dotProduct_le_gamma hu.le hnu σ hrrW
    have habs : dotProduct (fun i ↦ |r i|) (fun i ↦ |r i|) = dotProduct r r :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    rwa [habs] at h1
  obtain ⟨δ₃, hδ₃_le, hfl_div⟩ := (isFloatRound_iff _ _ _).mp hdivW
  set τ_num : ℝ := (flDotPermOp fl σ r r * (1 + δ₃) - dotProduct r r) / dotProduct r r
  have hτ_num_le : |τ_num| ≤ g := by
    rw [abs_div, abs_of_pos hrr_pos, div_le_iff₀ hrr_pos]
    have hgam_nn := gamma_nonneg hu.le hnu
    have hgam_le1 : gamma n u ≤ 1 :=
      (gamma_mono_left (Nat.le_succ n) hu.le hn1u).trans (by linarith)
    have hfl_rr_le : |flDotPermOp fl σ r r| ≤ (1 + gamma n u) * dotProduct r r := by
      have hlo := (abs_le.mp hfl_rr_rel).1; have hhi := (abs_le.mp hfl_rr_rel).2
      have hnn : 0 ≤ flDotPermOp fl σ r r := by
        linarith [mul_le_mul_of_nonneg_right hgam_le1 hrr_pos.le]
      rw [abs_of_nonneg hnn]; linarith
    have h1 := abs_add_le (flDotPermOp fl σ r r - dotProduct r r) (flDotPermOp fl σ r r * δ₃)
    rw [show (flDotPermOp fl σ r r - dotProduct r r) + flDotPermOp fl σ r r * δ₃ =
      flDotPermOp fl σ r r * (1 + δ₃) - dotProduct r r by ring, abs_mul] at h1
    have hmul_prod : |flDotPermOp fl σ r r| * |δ₃| ≤ ((1 + gamma n u) * dotProduct r r) * u :=
      mul_le_mul hfl_rr_le hδ₃_le (abs_nonneg _) (mul_nonneg (by linarith) hrr_pos.le)
    have hid : gamma n u * dotProduct r r + ((1 + gamma n u) * dotProduct r r) * u =
        ((1 + u) * (1 + gamma n u) - 1) * dotProduct r r := by ring
    exact (by linarith : |flDotPermOp fl σ r r * (1 + δ₃) - dotProduct r r| ≤
        ((1 + u) * (1 + gamma n u) - 1) * dotProduct r r).trans
      (mul_le_mul_of_nonneg_right (one_add_mul_one_add_gamma_sub_one_le hu.le hn1u) hrr_pos.le)
  set ψ : ℝ := sdStepCoeff fl σ A r / sdExactStepCoeff A r - 1
  have ha_mul : sdStepCoeff fl σ A r = sdExactStepCoeff A r * (1 + ψ) := by
    rw [add_sub_cancel, mul_div_cancel₀ _ haTilde_pos.ne']
  have haTilde_dot : sdExactStepCoeff A r = dotProduct r r / ⟪ArE, rE⟫_ℝ := by
    rw [sdExactStepCoeff_def]; dsimp only; rw [inner_withLp_eq_dotProduct]
  have h1ψ_eq : 1 + ψ = (1 + τ_num) / (1 + τ_den) := by
    rw [add_sub_cancel, sdStepCoeff_def]
    change fl (flDotPermOp fl σ r r / flDotPermOp fl σ q r) / sdExactStepCoeff A r = _
    rw [hfl_div, hfl_qr_eq, haTilde_dot, div_mul_eq_mul_div,
      show flDotPermOp fl σ r r * (1 + δ₃) = dotProduct r r * (1 + τ_num) by
        dsimp only [τ_num]; field_simp [hrr_pos.ne']; ring]
    field_simp [hrr_pos.ne', hAr_pos.ne', h1τ_den_pos.ne']
  have hden_ge : 1 - g ≤ 1 + τ_den := by have := (abs_le.mp hτ_den_le).1; linarith
  have hden_pos : 0 < 1 - g := by linarith
  have hψ_le : |ψ| ≤ 2 * g / (1 - g) := by
    have hψ_eq : ψ = (τ_num - τ_den) / (1 + τ_den) := by
      rw [show ψ = (1 + τ_num) / (1 + τ_den) - 1 by linarith]; field_simp [h1τ_den_pos.ne']; ring
    rw [hψ_eq, abs_div, abs_of_pos h1τ_den_pos]
    exact div_le_div₀ (by positivity) (by linarith [abs_sub τ_num τ_den]) hden_pos hden_ge
  have h1ψ_pos : 0 < 1 + ψ := by
    have hlo := (abs_le.mp hψ_le).1
    have h2g : 2 * g / (1 - g) ≤ 2 * (1 / 14) / (1 - 1 / 14) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
    linarith
  have h1ψ_le : 1 + ψ ≤ (1 + g) / (1 - g) := by
    have hhi := (abs_le.mp hψ_le).2
    have hid : 1 + 2 * g / (1 - g) = (1 + g) / (1 - g) := by field_simp [hden_pos.ne']; ring
    linarith
  have ha_pos : 0 < sdStepCoeff fl σ A r := by rw [ha_mul]; exact mul_pos haTilde_pos h1ψ_pos
  have hdq_inv : invEnergyNorm A dqE ≤ u * A.energyNorm rE := by
    refine invEnergyNorm_le_energyNorm_of_entry_bound_diagonal hd dqE rE u hu.le fun i ↦ ?_
    change |q i - (Matrix.diagonal d *ᵥ r) i| ≤ u * (d i * |r i|)
    rw [Matrix.mulVec_diagonal, show q i = d i * r i * (1 + δq i) from hδq_eq i,
      show d i * r i * (1 + δq i) - d i * r i = δq i * (d i * r i) by ring,
      abs_mul, abs_mul, abs_of_pos (hd i)]
    exact mul_le_mul_of_nonneg_right (hδq_le i) (mul_nonneg (hd i).le (abs_nonneg (r i)))
  have hqE_split : qE = ArE + dqE := by
    apply WithLp.ofLp_injective 2; ext i; simp [qE, ArE, dqE, q, rE]
  have hqE_inv : invEnergyNorm A qE ≤ (1 + u) * A.energyNorm rE := by
    have h1 := invEnergyNorm_add_le hA ArE dqE
    rw [← hqE_split, invEnergyNorm_toEuclideanLin hA] at h1; linarith
  let eE : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (flSubAxpyOp fl (sdStepCoeff fl σ A r) r q - (r - sdStepCoeff fl σ A r • q))
  let f : EuclideanSpace ℝ (Fin n) :=
    (-(ψ * sdExactStepCoeff A r)) • ArE - ((1 + ψ) * sdExactStepCoeff A r) • dqE + eE
  have he_inv_le : invEnergyNorm A eE ≤ u * invEnergyNorm A rE +
      (2 * u + u ^ 2) * sdStepCoeff fl σ A r * invEnergyNorm A qE := by
    let e1 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ u * |r i|)
    let e2 : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ ((2 * u + u ^ 2) * sdStepCoeff fl σ A r) * |q i|)
    have h_maj : invEnergyNorm A eE ≤ invEnergyNorm A (e1 + e2) := by
      simpa only [A, one_mul] using
        invEnergyNorm_le_of_entry_bound_diagonal hd eE (e1 + e2) 1 zero_le_one fun i ↦ by
          have hnn : 0 ≤ (e1 + e2).ofLp i := by
            change 0 ≤ u * |r i| + (2 * u + u ^ 2) * sdStepCoeff fl σ A r * |q i|; positivity
          rw [one_mul, abs_of_nonneg hnn]
          exact abs_flSubAxpyOp_sub_le_quad hu.le ha_pos hsubW i
    have he1 : invEnergyNorm A e1 ≤ u * invEnergyNorm A rE := by
      simpa only [A] using invEnergyNorm_le_of_entry_bound_diagonal hd e1 rE u hu.le fun i ↦ by
        change |(u * |r i| : ℝ)| ≤ u * |r i|; rw [abs_of_nonneg (by positivity)]
    have he2 : invEnergyNorm A e2 ≤
        (2 * u + u ^ 2) * sdStepCoeff fl σ A r * invEnergyNorm A qE := by
      simpa only [A] using invEnergyNorm_le_of_entry_bound_diagonal hd e2 qE
        ((2 * u + u ^ 2) * sdStepCoeff fl σ A r) (by positivity) fun i ↦ by
        change |(((2 * u + u ^ 2) * sdStepCoeff fl σ A r) * |q i| : ℝ)| ≤
          ((2 * u + u ^ 2) * sdStepCoeff fl σ A r) * |q i|
        rw [abs_of_nonneg (by positivity)]
    exact (h_maj.trans (invEnergyNorm_add_le hA e1 e2)).trans (add_le_add he1 he2)
  have haTilde_energy := sdExactStepCoeff_mul_energyNorm_le hA r hr
  have hnorm_dq : sdExactStepCoeff A r * invEnergyNorm A dqE ≤
      u * (sdExactStepCoeff A r * A.energyNorm rE) :=
    (mul_le_mul_of_nonneg_left hdq_inv haTilde_pos.le).trans_eq (by ring)
  have hnorm_e : invEnergyNorm A eE ≤ u * invEnergyNorm A rE +
      (2 * u + u ^ 2) * (1 + ψ) * (1 + u) * (sdExactStepCoeff A r * A.energyNorm rE) := by
    have haq : sdStepCoeff fl σ A r * invEnergyNorm A qE ≤
        (1 + ψ) * (1 + u) * (sdExactStepCoeff A r * A.energyNorm rE) := by
      rw [ha_mul]
      exact (mul_le_mul_of_nonneg_left hqE_inv
        (mul_nonneg haTilde_pos.le h1ψ_pos.le)).trans_eq (by ring)
    have hstep := mul_le_mul_of_nonneg_left haq (by positivity : 0 ≤ 2 * u + u ^ 2)
    linarith
  have hf_bound : invEnergyNorm A f ≤ 7 * g * invEnergyNorm A rE :=
    (invEnergyNorm_sd_defect_le hA rE dqE eE haTilde_pos h1ψ_pos).trans
      (diagonal_defect_scalar_bound hu.le hu_le_g hg_le
        (mul_nonneg haTilde_pos.le (A.energyNorm_nonneg rE)) (invEnergyNorm_nonneg A rE)
        haTilde_energy (mul_nonneg haTilde_pos.le (invEnergyNorm_nonneg A dqE))
        hψ_le h1ψ_pos.le h1ψ_le hnorm_dq hnorm_e)
  exact ⟨hfl_qr_pos, ha_pos, f, sdNextRes_pert_decomp σ A r ψ ha_mul, hf_bound⟩

private lemma flSumOp_zero_of_all_zero {fl : ℝ → ℝ} (hfl0 : fl 0 = 0) :
    ∀ {r : ℕ} (w : Fin r → ℝ), (∀ j, w j = 0) → flSumOp fl w = 0
  | 0, _, _ => flSumOp_zero fl _
  | 1, w, hw => by rw [flSumOp_one, hw 0]
  | _ + 2, w, hw => by
    rw [flSumOp_succ_succ, flSumOp_zero_of_all_zero hfl0 (Fin.init w) (fun j ↦ hw j.castSucc),
      hw (Fin.last _), zero_add, hfl0]

private lemma flSumOp_eq_single_of_zero {fl : ℝ → ℝ} (hfl0 : fl 0 = 0) :
    ∀ {m : ℕ} (v : Fin m → ℝ) (k : Fin m),
      (∀ j : Fin m, j ≠ k → v j = 0) → fl (v k) = v k → flSumOp fl v = v k
  | 0, _, k, _, _ => k.elim0
  | 1, v, k, _, _ => by fin_cases k; simp [flSumOp_one]
  | m + 2, v, k, hzero, hfix => by
    rw [flSumOp_succ_succ]
    by_cases hk : k = Fin.last (m + 1)
    · subst hk
      rw [flSumOp_zero_of_all_zero hfl0 (Fin.init v) (fun j ↦ hzero _ (Fin.castSucc_ne_last j)),
        zero_add, hfix]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      have hinit : flSumOp fl (Fin.init v) = v j.castSucc :=
        flSumOp_eq_single_of_zero hfl0 (Fin.init v) j
          (fun l hlj ↦ hzero l.castSucc (fun h ↦ hlj (Fin.castSucc_inj.mp h)))
          (by simpa [Fin.init] using hfix)
      rw [hinit, hzero _ (Fin.castSucc_ne_last j).symm, add_zero, hfix]

private lemma fl_idem_of_inNormalRange {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {z : ℝ} (hz : InNormalRange p eMin eMax z) : fl (fl z) = fl z := by
  have hfl0 := fl_eq_self_of_isNormalBinaryFloat hp hfl (isNormalBinaryFloat_zero p eMin eMax)
  have hrange : InNormalRange p eMin eMax (fl z) := by
    rw [inNormalRange_iff] at hz ⊢
    rcases hz with rfl | ⟨hlo, hhi⟩
    · rw [hfl0]; exact Or.inl rfl
    · by_cases hfz : fl z = 0
      · exact Or.inl hfz
      · have hz_in : InNormalRange p eMin eMax z :=
          (inNormalRange_iff _ _ _ _).mpr (Or.inr ⟨hlo, hhi⟩)
        have hz_ne : z ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hlo)
        have hexp_le : eMin ≤ binadeExponent z := by
          have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
            (lt_of_le_of_lt hlo (abs_lt_zpow_binadeExponent_add_one hz_ne))
          omega
        refine Or.inr ⟨?_, by rw [hfl z hz_in, rnBinade_idem hp z]; exact hhi⟩
        rw [hfl z hz_in]
        rcases lt_trichotomy z 0 with hneg | rfl | hpos
        · have h1 := (rnBinade_mem_closed_binade hp (neg_pos.mpr hneg)).1
          rw [rnBinade_neg, binadeExponent_neg] at h1
          rw [abs_of_nonpos (by linarith [show (0 : ℝ) < (2 : ℝ) ^ binadeExponent z by positivity])]
          exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp_le).trans (by linarith)
        · exact False.elim (hz_ne rfl)
        · have h1 := (rnBinade_mem_closed_binade hp hpos).1
          rw [abs_of_pos (lt_of_lt_of_le (by positivity) h1)]
          exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp_le).trans h1
  rw [hfl _ hrange, hfl z hz, rnBinade_idem hp z]

/-- For positive diagonal `A = Matrix.diagonal d` and any rounding map `fl` agreeing with
`rnBinade p` on `InNormalRange p eMin eMax`, `flMulVecPermOp fl σ A r i = fl (d i * r i)` with
zero summation rounding error. -/
theorem flMulVecPermOp_diagonal_eq {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (d r : Fin n → ℝ)
    (hW : FlMulVecPermWithin fl (InNormalRange p eMin eMax) σ (Matrix.diagonal d) r) (i : Fin n) :
    flMulVecPermOp fl σ (Matrix.diagonal d) r i = fl (d i * r i) := by
  have hfl0 := fl_eq_self_of_isNormalBinaryFloat hp hfl (isNormalBinaryFloat_zero p eMin eMax)
  rw [flMulVecPermOp_apply, flDotPermOp_def, flSumPermOp_def]
  let v : Fin n → ℝ := (fun j ↦ fl (Matrix.diagonal d i j * r j)) ∘ σ
  have hv_zero : ∀ j : Fin n, j ≠ σ.symm i → v j = 0 := fun j hj ↦ by
    have hne : σ j ≠ i := fun h ↦ hj (σ.symm_apply_eq.mpr h.symm).symm
    simp [v, Matrix.diagonal_apply, hne.symm, hfl0]
  have hv_fix : fl (v (σ.symm i)) = v (σ.symm i) := by
    have hWi := (flMulVecPermWithin_iff _ _ _ _ _).mp hW i
    have hmem : InNormalRange p eMin eMax (d i * r i) := by
      simpa [Matrix.diagonal] using ((flDotPermWithin_iff _ _ _ _ _).mp hWi).1 i
    simpa [v, Matrix.diagonal] using fl_idem_of_inNormalRange hp hfl hmem
  simpa [v, Matrix.diagonal] using flSumOp_eq_single_of_zero hfl0 v (σ.symm i) hv_zero hv_fix

/-- **Geometric decrease of the stored residual for positive diagonal matrices**: under
`7 γ_{n+1} (κ₂(A) + 1) ≤ 1`, the stored residual contracts geometrically with factor
`θ_diag = (κ₂(A) - 1) / (κ₂(A) + 1) + 7 γ_{n+1} ≤ 1 - 1 / (κ₂(A) + 1)`. -/
theorem sd_diagonal_geometric_convergence {n : ℕ} [NeZero n] {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {fl : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hn1u : ((n + 1 : ℕ) : ℝ) * u < 1)
    (hcond : 7 * gamma (n + 1) u * (Matrix.l2CondNumber (Matrix.diagonal d) + 1) ≤ 1)
    (σ : Equiv.Perm (Fin n)) (x0 r0 : Fin n → ℝ) (k : ℕ)
    (hW : ∀ i < k, let s := sdIterFrom fl σ (Matrix.diagonal d) x0 r0 i
      s.2 ≠ 0 → SdStepWithin fl (fun z ↦ IsFloatRound u z (fl z)) σ (Matrix.diagonal d) s.2 ∧
        ∀ j, IsFloatRound u (d j * s.2 j) (flMulVecPermOp fl σ (Matrix.diagonal d) s.2 j)) :
    let A := Matrix.diagonal d
    let θ := sdDiagContractionFactor n u A; let α := 1 - 1 / (Matrix.l2CondNumber A + 1)
    (∀ j < k,
      let rj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2
      let rj1 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 (j + 1)).2
      invEnergyNorm A rj1 ≤ θ * invEnergyNorm A rj ∧ invEnergyNorm A rj1 ≤ α * invEnergyNorm A rj) ∧
      (∀ j ≤ k,
        let rj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdIterFrom fl σ A x0 r0 j).2
        let r0E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r0
        invEnergyNorm A rj ≤ θ ^ j * invEnergyNorm A r0E ∧
          invEnergyNorm A rj ≤ α ^ j * invEnergyNorm A r0E ∧
          ‖rj‖ ≤ Real.sqrt (Matrix.l2CondNumber A) * α ^ j * ‖r0E‖) := by
  have hA : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  have hkap := Matrix.one_le_l2CondNumber hA.isUnit
  have hg_pos : 0 < gamma (n + 1) u := gamma_pos (by omega) hu hn1u
  have hterm : 7 * gamma (n + 1) u ≤ 1 / (Matrix.l2CondNumber (Matrix.diagonal d) + 1) :=
    (le_div_iff₀ (by linarith)).mpr hcond
  have hg_half : 7 * gamma (n + 1) u ≤ 1 / 2 :=
    hterm.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  simpa only [sdDiagContractionFactor_def] using geometric_convergence_of_defect hA fl σ x0 r0 k
    (by positivity) hterm fun j hj hr0 ↦
      (sd_diagonal_one_step_error hd hr0 hu hn1u hg_half σ (hW j hj hr0).1 (hW j hj hr0).2).2.2

/-- Specialization of `sd_diagonal_geometric_convergence` to binary round-to-nearest arithmetic
agreeing with `rnBinade p` on `InNormalRange p eMin eMax`. -/
theorem sd_diagonal_iter_geometric_convergence_inNormalRange {p : ℕ} (hp : 1 ≤ p)
    {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {n : ℕ} [NeZero n] {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hn1u : ((n + 1 : ℕ) : ℝ) * unitRoundoff p < 1)
    (hcond : 7 * gamma (n + 1) (unitRoundoff p) *
      (Matrix.l2CondNumber (Matrix.diagonal d) + 1) ≤ 1)
    (σ : Equiv.Perm (Fin n)) (b x0 : Fin n → ℝ) (k : ℕ)
    (hW : ∀ i < k, let s := sdIter fl σ (Matrix.diagonal d) b x0 i
      s.2 ≠ 0 → SdStepWithin fl (InNormalRange p eMin eMax) σ (Matrix.diagonal d) s.2) :
    ∀ j ≤ k,
      let A := Matrix.diagonal d
      let rj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdIter fl σ A b x0 j).2
      let r0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sdInitRes fl σ A b x0)
      let α := 1 - 1 / (Matrix.l2CondNumber A + 1)
      invEnergyNorm A rj ≤ α ^ j * invEnergyNorm A r0 ∧
        ‖rj‖ ≤ Real.sqrt (Matrix.l2CondNumber A) * α ^ j * ‖r0‖ := by
  intro j hj; simp only [sdIter_def] at hW ⊢
  have hmain := sd_diagonal_geometric_convergence hd (unitRoundoff_pos p) hn1u hcond σ x0
    (sdInitRes fl σ (Matrix.diagonal d) b x0) k (fun i hi hr0 ↦ by
      have hWi := hW i hi hr0; have hWi' := hWi; rw [sdStepWithin_def] at hWi'
      refine ⟨hWi.to_isFloatRound hfl, fun l ↦ ?_⟩
      rw [flMulVecPermOp_diagonal_eq hp hfl σ d _ hWi'.1 l]
      have hmul := (flMulVecPermWithin_iff _ _ _ _ _).mp hWi'.1 l
      exact isFloatRound_of_inNormalRange hfl (by
        simpa [Matrix.diagonal] using ((flDotPermWithin_iff _ _ _ _ _).mp hmul).1 l))
  exact ⟨(hmain.2 j hj).2.1, (hmain.2 j hj).2.2⟩

end SteepestDescentDiagonal

/-! ### Non-vacuity witness in IEEE-754 binary64 -/

section NonVacuityWitness

/-- Concrete IEEE-754 binary64 (`p = 53`, `eMin = -1022`, `eMax = 1023`) non-vacuity witness
instantiating both `sd_two_cycle` (on `A = diag(2 ^ (-56), 1)`) and
`sd_residual_geometric_convergence` / `sd_diagonal_geometric_convergence` (on `A = diag(1, 2)`). -/
theorem sd_binary64_nonvacuity_witness :
    let fl := rnBinade 53; let σ := Equiv.refl (Fin 2)
    let A_cycle : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![unitRoundoff 53 / 8, 1]
    let A_conv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    sdIter fl σ A_cycle ![2, 1] ![8 / unitRoundoff 53, 0] 2 =
      (![8 / unitRoundoff 53, 0], ![1, 1]) ∧
    sdIter fl σ A_cycle ![2, 1] ![8 / unitRoundoff 53, 0] 3 =
      (![8 / unitRoundoff 53, 2], ![1, -1]) ∧
    14 * entryAbsCondFactor A_conv * gamma 2 (unitRoundoff 53) *
      Matrix.l2CondNumber A_conv * (Matrix.l2CondNumber A_conv + 1) ≤ 1 ∧
    7 * gamma 3 (unitRoundoff 53) * (Matrix.l2CondNumber A_conv + 1) ≤ 1 ∧
    sdContractionFactor 2 (unitRoundoff 53) A_conv < 1 := by
  dsimp only
  have ha : IsNormalBinaryFloat 53 (-1022) 1023 (unitRoundoff 53 / 8) := by
    rw [show unitRoundoff 53 / 8 = (2 : ℝ) ^ (-56 : ℤ) by rw [unitRoundoff_def]; norm_num]
    exact isNormalBinaryFloat_zpow_two (by omega) (by omega) (by omega)
  have hX : IsNormalBinaryFloat 53 (-1022) 1023 (8 / unitRoundoff 53) := by
    rw [show 8 / unitRoundoff 53 = (2 : ℝ) ^ (56 : ℤ) by rw [unitRoundoff_def]; norm_num]
    exact isNormalBinaryFloat_zpow_two (by omega) (by omega) (by omega)
  obtain ⟨-, -, -, -, horbit, -⟩ :=
    sd_two_cycle (p := 53) (by omega) (eMin := -1022) (eMax := 1023) (fun _ _ ↦ rfl) ha hX
  let A_conv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hA_conv : A_conv.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hkap : Matrix.l2CondNumber A_conv = 2 := by
    simpa [A_conv] using l2CondNumber_fin_two_diagonal (d0 := 1) (d1 := 2) zero_lt_one (by norm_num)
  have hcA_le2 : entryAbsCondFactor A_conv ≤ 2 := by
    refine (entryAbsCondFactor_le_sqrt A_conv).trans ?_
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by norm_num)
  have hcA_nn : 0 ≤ entryAbsCondFactor A_conv :=
    zero_le_one.trans (one_le_entryAbsCondFactor hA_conv.isUnit.ne_zero)
  have hu53 := unitRoundoff_def 53
  have hgam2 : gamma 2 (unitRoundoff 53) ≤ 1 / 1000 := by rw [gamma_def, hu53]; norm_num
  have hgam3 : gamma 3 (unitRoundoff 53) ≤ 1 / 1000 := by rw [gamma_def, hu53]; norm_num
  have hgam2_nn := gamma_nonneg (s := 2) (unitRoundoff_pos 53).le (by rw [hu53]; norm_num)
  have hcond : 14 * entryAbsCondFactor A_conv * gamma 2 (unitRoundoff 53) *
      Matrix.l2CondNumber A_conv * (Matrix.l2CondNumber A_conv + 1) ≤ 1 := by rw [hkap]; nlinarith
  have hcond_diag : 7 * gamma 3 (unitRoundoff 53) * (Matrix.l2CondNumber A_conv + 1) ≤ 1 := by
    rw [hkap]; nlinarith
  exact ⟨(horbit 1).1, (horbit 1).2, hcond, hcond_diag, sdContractionFactor_lt_one hA_conv hcond⟩

end NonVacuityWitness

end Papers.arxiv_2609_08066

