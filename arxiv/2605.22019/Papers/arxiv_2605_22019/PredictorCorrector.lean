module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, "Stability Analysis of
   Pantograph Delay Differential Equations", arXiv:2605.22019, https://arxiv.org/abs/2605.22019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Predictor-Corrector Method for the Pantograph Equation

Formalization of the trapezoidal predictor-corrector method with delayed linear interpolation
for the pantograph delay differential equation
`x'(t) = f(t, x(t), x(q t))` (`0 < q < 1`) on `[0, T]`, following the Appendix of
Sachin Bhalekar, *Stability Analysis of Pantograph Delay Differential Equations*
(`arXiv:2605.22019`).

## Main declarations

- **Grid and delayed linear interpolation**: `Pantograph.gridTime`, `Pantograph.delayIndex`,
  `Pantograph.delayFrac`, `Pantograph.delayFrac_nonneg`, `Pantograph.delayFrac_lt_one`,
  `Pantograph.delayIndex_succ_le`, `Pantograph.delayIndex_lt_self`, `Pantograph.delayInterp`,
  `Pantograph.delayInterp_zero`, `Pantograph.delayInterp_succ`,
  `Pantograph.delayInterp_eq_of_exact`, `Pantograph.delayInterp_eq_formula`,
  `Pantograph.delayInterp_eq_of_Ioo`.
- **Implicit decoupling horizon and small-step delay formulas**:
  `Pantograph.pcImplicitHorizon`, `Pantograph.one_le_pcImplicitHorizon`,
  `Pantograph.delayIndex_succ_le_pred_iff`, `Pantograph.delayIndex_eq_pred_of_le_horizon`,
  and exact `delayIndex`/`delayFrac`/`delayInterp` formulas for `n = 1, 2, 3`.
- **Predictor-corrector iteration**: `Pantograph.pcState`, `Pantograph.pcSol`,
  `Pantograph.pcDelay`, `Pantograph.pcPred`, `Pantograph.pcDelayPred`, `Pantograph.pcPred_eq`,
  `Pantograph.pcDelayPred_eq`, `Pantograph.pcDelay_eq_delayInterp`,
  `Pantograph.pcSol_succ_of_le_horizon`, `Pantograph.pcSol_succ_of_gt_horizon`, and explicit
  small-step recurrences for `n = 1, 2, 3`.
- **Error estimates and `O(h)` convergence**: `Pantograph.IsGeneralPantographSolOn`,
  `Pantograph.linear_interp_error_le`, `Pantograph.delayInterp_error_le`,
  `Pantograph.euler_step_error_le`, `Pantograph.trapezoidal_step_error_le`,
  `Pantograph.pcSol_error_pow_le`, `Pantograph.pcSol_error_le`,
  `Pantograph.pcSol_converges_of_lipschitz`.

## Source correspondence

Appendix (`lines 550–781`) of `main.tex` (`arXiv:2605.22019`):
- Equation `\label{1}` (`lines 552–554`): `Pantograph.IsGeneralPantographSolOn` (written in the
  general three-argument form `f t (x t) (x (q * t))` matching `\label{3}`–`\label{9}`), with
  convergence established in `Pantograph.pcSol_error_le` and
  `Pantograph.pcSol_converges_of_lipschitz`.
- Grid and delayed linear interpolation (`\label{4}`, `lines 556–603`, `632–641`):
  `Pantograph.gridTime`, `Pantograph.delayIndex`, `Pantograph.delayFrac`,
  `Pantograph.delayInterp`, `Pantograph.delayInterp_eq_of_exact`,
  `Pantograph.delayInterp_eq_formula`, `Pantograph.delayInterp_eq_of_Ioo`.
- Predictor-corrector iteration (`\label{3}`,
  `lines 564–574`, `609–649`): `Pantograph.pcState`, `Pantograph.pcSol`, `Pantograph.pcDelay`,
  `Pantograph.pcPred`, `Pantograph.pcDelayPred`, `Pantograph.pcPred_eq`,
  `Pantograph.pcDelayPred_eq`, `Pantograph.pcDelay_eq_delayInterp`,
  `Pantograph.pcSol_succ_of_le_horizon`, `Pantograph.pcSol_succ_of_gt_horizon`.
- Small-step illustrations (`\label{9}`, `lines 651–759`):
  `Pantograph.pcSol_one_eq`, `Pantograph.pcDelay_one_eq`, `Pantograph.pcDelay_two_eq_of_lt_half`,
  `Pantograph.pcSol_two_eq_of_lt_half`, `Pantograph.pcSol_two_eq_of_half_le`,
  `Pantograph.pcDelay_two_eq_of_half_le`, and the `n = 3` formulas.
- Implicit decoupling horizon `k = ⌊1 / (1 - q)⌋` (`lines 761–778`):
  `Pantograph.pcImplicitHorizon`, `Pantograph.delayIndex_succ_le_pred_iff`,
  `Pantograph.delayIndex_eq_pred_of_le_horizon`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Pantograph

/-! ### Grid and delayed linear interpolation -/

/-- The uniform grid point `t_n = n * h` for step size `h` and step index `n`. -/
noncomputable def gridTime (h : ℝ) (n : ℕ) : ℝ := (n : ℝ) * h

/-- Definitional unfolding lemma for `gridTime`. -/
theorem gridTime_def (h : ℝ) (n : ℕ) : gridTime h n = (n : ℝ) * h := rfl

@[simp, grind =]
theorem gridTime_apply (h : ℝ) (n : ℕ) : gridTime h n = (n : ℝ) * h := rfl

/-- The grid floor index `[q * n] = ⌊q * n⌋₊` locating `q * t_n` between `t_m` and `t_{m+1}`. -/
noncomputable def delayIndex (q : ℝ) (n : ℕ) : ℕ := Nat.floor (q * n)

/-- Definitional unfolding lemma for `delayIndex`. -/
theorem delayIndex_def (q : ℝ) (n : ℕ) : delayIndex q n = Nat.floor (q * n) := rfl

@[simp, grind =]
theorem delayIndex_apply (q : ℝ) (n : ℕ) : delayIndex q n = Nat.floor (q * n) := rfl

/-- The fractional part `δ_n = q * n - [q * n]` used for delayed linear interpolation. -/
noncomputable def delayFrac (q : ℝ) (n : ℕ) : ℝ := q * n - (delayIndex q n : ℝ)

/-- Definitional unfolding lemma for `delayFrac`. -/
theorem delayFrac_def (q : ℝ) (n : ℕ) :
    delayFrac q n = q * n - (delayIndex q n : ℝ) := rfl

@[simp, grind =]
theorem delayFrac_apply (q : ℝ) (n : ℕ) :
    delayFrac q n = q * n - (delayIndex q n : ℝ) := rfl

/-- When `0 ≤ q`, the interpolation weight `delayFrac q n` is nonnegative. -/
theorem delayFrac_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ delayFrac q n := by
  rw [delayFrac_apply, delayIndex_apply, sub_nonneg]
  exact Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg n))

/-- When `0 ≤ q`, the interpolation weight `delayFrac q n` is strictly less than `1`. -/
theorem delayFrac_lt_one {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : delayFrac q n < 1 := by
  rw [delayFrac_apply, delayIndex_apply, sub_lt_iff_lt_add']
  exact ((Nat.floor_eq_iff (mul_nonneg hq (Nat.cast_nonneg n))).1 rfl).2

/-- For `0 ≤ q < 1` and `0 < n`, the upper interpolation endpoint `delayIndex q n + 1` is at most
`n`. -/
theorem delayIndex_succ_le {q : ℝ} {n : ℕ} (hq : 0 ≤ q) (hq1 : q < 1) (hn : 0 < n) :
    delayIndex q n + 1 ≤ n := by
  rw [delayIndex_apply]
  apply Nat.succ_le_of_lt
  rw [Nat.floor_lt (mul_nonneg hq (Nat.cast_nonneg n))]
  exact mul_lt_of_lt_one_left (Nat.cast_pos.2 hn) hq1

/-- For `0 < q < 1` and `0 < n`, `delayIndex q n < n`. -/
theorem delayIndex_lt_self {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 0 < n) :
    delayIndex q n < n :=
  Nat.lt_of_succ_le (delayIndex_succ_le hq0.le hq1 hn)

/-- Delayed linear interpolation of grid values `x : ℕ → ℝ` at `q * t_n`: equals `x 0` at `n = 0`
and `(1 - δ_n) * x [qn] + δ_n * x ([qn] + 1)` for `n ≥ 1`. -/
noncomputable def delayInterp (q : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then x 0
  else (1 - delayFrac q n) * x (delayIndex q n) + delayFrac q n * x (delayIndex q n + 1)

/-- Definitional unfolding lemma for `delayInterp`. -/
theorem delayInterp_def (q : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    delayInterp q x n =
      if n = 0 then x 0
      else (1 - delayFrac q n) * x (delayIndex q n) + delayFrac q n * x (delayIndex q n + 1) :=
  rfl

@[simp, grind =]
theorem delayInterp_zero (q : ℝ) (x : ℕ → ℝ) : delayInterp q x 0 = x 0 := by
  simp [delayInterp_def]

@[simp, grind =]
theorem delayInterp_succ (q : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    delayInterp q x (n + 1) =
      (1 - delayFrac q (n + 1)) * x (delayIndex q (n + 1)) +
        delayFrac q (n + 1) * x (delayIndex q (n + 1) + 1) := by
  simp [delayInterp_def]

/-- When `q * n` lands exactly on an integer `m` with `0 ≤ q`, `delayInterp q x n` reduces to
`x m`. -/
theorem delayInterp_eq_of_exact {q : ℝ} (x : ℕ → ℝ) {n m : ℕ} (hq : 0 ≤ q)
    (hm : q * n = (m : ℝ)) : delayInterp q x n = x m := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero] at hm
    have hm0 : m = 0 := by exact_mod_cast hm.symm
    subst hm0
    exact delayInterp_zero q x
  | succ k =>
    have hidx : delayIndex q (k + 1) = m := by
      rw [delayIndex_apply, Nat.floor_eq_iff (mul_nonneg hq (Nat.cast_nonneg (k + 1)))]
      exact ⟨hm.ge, by linarith⟩
    have hfrac : delayFrac q (k + 1) = 0 := by
      rw [delayFrac_apply, hidx, hm, sub_self]
    rw [delayInterp_succ, hidx, hfrac]
    ring

/-- Explicit linear interpolation formula for `delayInterp` at any positive index `0 < n`. -/
theorem delayInterp_eq_formula (q : ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    delayInterp q x n =
      (1 - delayFrac q n) * x (delayIndex q n) + delayFrac q n * x (delayIndex q n + 1) := by
  rw [delayInterp_def]
  split_ifs with h
  · exact absurd h hn.ne'
  · rfl

/-- When `q * n ∈ ((m - 1 : ℝ), (m : ℝ))` with `1 ≤ m`, `delayInterp q x n` matches the
two-point linear interpolation `(1 - q * n + (m - 1)) * x (m - 1) + (q * n - m + 1) * x m`. -/
theorem delayInterp_eq_of_Ioo {q : ℝ} (x : ℕ → ℝ) {n m : ℕ} (hm : 1 ≤ m)
    (hlo : ((m - 1 : ℕ) : ℝ) < q * n) (hhi : q * n < (m : ℝ)) :
    delayInterp q x n =
      (1 - q * n + ((m - 1 : ℕ) : ℝ)) * x (m - 1) +
        (q * n - ((m - 1 : ℕ) : ℝ)) * x m := by
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have hnonneg : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, mul_zero] at hlo
    linarith
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  have hidx : delayIndex q n = m - 1 := by
    rw [delayIndex_apply, Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo.le)]
    exact ⟨hlo.le, hm_cast.symm ▸ hhi⟩
  have hfrac : delayFrac q n = q * n - ((m - 1 : ℕ) : ℝ) := by
    rw [delayFrac_apply, hidx]
  have hidx1 : delayIndex q n + 1 = m := by
    rw [hidx]
    exact Nat.sub_add_cancel hm
  rw [delayInterp_eq_formula q x hn_pos, hidx1, hidx, hfrac]
  ring

/-! ### Implicit decoupling horizon and small-step delay formulas -/

/-- The implicit decoupling horizon `k = ⌊1 / (1 - q)⌋₊`: for `1 ≤ n ≤ k`, computing `x_n`
requires the predictor `μ_n^p`, whereas for `n > k` all needed delayed terms have index `≤ n - 1`
and are already known. -/
noncomputable def pcImplicitHorizon (q : ℝ) : ℕ := Nat.floor (1 / (1 - q))

/-- Definitional unfolding lemma for `pcImplicitHorizon`. -/
theorem pcImplicitHorizon_def (q : ℝ) :
    pcImplicitHorizon q = Nat.floor (1 / (1 - q)) := rfl

@[simp, grind =]
theorem pcImplicitHorizon_apply (q : ℝ) :
    pcImplicitHorizon q = Nat.floor (1 / (1 - q)) := rfl

/-- For `0 ≤ q < 1`, the decoupling horizon satisfies `1 ≤ pcImplicitHorizon q`. -/
theorem one_le_pcImplicitHorizon {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    1 ≤ pcImplicitHorizon q := by
  rw [pcImplicitHorizon_apply, Nat.one_le_floor_iff, one_le_div (sub_pos.2 hq1)]
  linarith

/-- For `0 < q < 1` and `1 ≤ n`, all terms in `delayInterp` lie strictly before `n`
(`delayIndex q n + 1 ≤ n - 1`) if and only if `pcImplicitHorizon q < n`. -/
theorem delayIndex_succ_le_pred_iff {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 1 ≤ n) :
    delayIndex q n + 1 ≤ n - 1 ↔ pcImplicitHorizon q < n := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hqn : 0 ≤ q * n := mul_nonneg hq0.le (Nat.cast_nonneg n)
  have hinv : 0 ≤ 1 / (1 - q) := div_nonneg zero_le_one h1q.le
  rw [delayIndex_apply, pcImplicitHorizon_apply]
  have hlt_iff : Nat.floor (q * n) + 1 ≤ n - 1 ↔ Nat.floor (q * n) < n - 1 := by omega
  rw [hlt_iff, Nat.floor_lt hqn, Nat.floor_lt hinv, Nat.cast_sub hn, Nat.cast_one,
    div_lt_iff₀ h1q]
  constructor <;> intro h <;> nlinarith

/-- For `0 < q < 1` and `1 ≤ n ≤ pcImplicitHorizon q`, `delayIndex q n = n - 1`. -/
theorem delayIndex_eq_pred_of_le_horizon {q : ℝ} {n : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hn : 1 ≤ n) (hnk : n ≤ pcImplicitHorizon q) : delayIndex q n = n - 1 := by
  have hle : delayIndex q n + 1 ≤ n := delayIndex_succ_le hq0.le hq1 hn
  have hnot : ¬ delayIndex q n + 1 ≤ n - 1 := by
    rw [delayIndex_succ_le_pred_iff hq0 hq1 hn]
    exact not_lt.2 hnk
  omega

private lemma delayIndex_eq_of_bounds {q : ℝ} {n m : ℕ}
    (hlo : (m : ℝ) ≤ q * n) (hhi : q * n < (m : ℝ) + 1) :
    delayIndex q n = m := by
  rw [delayIndex_apply, Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hlo)]
  exact ⟨hlo, hhi⟩

/-- For `0 < q < 1`, `delayIndex q 1 = 0`. -/
theorem delayIndex_one_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    delayIndex q 1 = 0 :=
  delayIndex_eq_of_bounds (by simp [hq0.le]) (by simp [hq1])

/-- For `0 < q < 1`, `delayFrac q 1 = q`. -/
theorem delayFrac_one_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    delayFrac q 1 = q := by
  rw [delayFrac_apply, delayIndex_one_eq_zero hq0 hq1]
  ring

/-- For `0 < q < 1`, `delayInterp q x 1 = (1 - q) * x 0 + q * x 1`. -/
theorem delayInterp_one_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℕ → ℝ) :
    delayInterp q x 1 = (1 - q) * x 0 + q * x 1 := by
  rw [delayInterp_succ, delayIndex_one_eq_zero hq0 hq1, delayFrac_one_eq hq0 hq1]

/-- For `0 < q < 1/2`, `delayIndex q 2 = 0`. -/
theorem delayIndex_two_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    delayIndex q 2 = 0 :=
  delayIndex_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)

/-- For `0 < q < 1/2`, `delayFrac q 2 = 2 * q`. -/
theorem delayFrac_two_eq_of_lt_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    delayFrac q 2 = 2 * q := by
  rw [delayFrac_apply, delayIndex_two_eq_zero hq0 hq1]
  ring

/-- For `0 < q < 1/2`, `delayInterp q x 2 = (1 - 2 * q) * x 0 + (2 * q) * x 1`. -/
theorem delayInterp_two_eq_of_lt_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (x : ℕ → ℝ) :
    delayInterp q x 2 = (1 - 2 * q) * x 0 + (2 * q) * x 1 := by
  rw [delayInterp_succ, delayIndex_two_eq_zero hq0 hq1, delayFrac_two_eq_of_lt_half hq0 hq1]

/-- For `1/2 ≤ q < 1`, `delayIndex q 2 = 1`. -/
theorem delayIndex_two_eq_one {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) :
    delayIndex q 2 = 1 :=
  delayIndex_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)

/-- For `1/2 ≤ q < 1`, `delayFrac q 2 = 2 * q - 1`. -/
theorem delayFrac_two_eq_of_half_le {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) :
    delayFrac q 2 = 2 * q - 1 := by
  rw [delayFrac_apply, delayIndex_two_eq_one hq0 hq1]
  ring

/-- For `1/2 ≤ q < 1`, `delayInterp q x 2 = (2 - 2 * q) * x 1 + (2 * q - 1) * x 2`. -/
theorem delayInterp_two_eq_of_half_le {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) (x : ℕ → ℝ) :
    delayInterp q x 2 = (2 - 2 * q) * x 1 + (2 * q - 1) * x 2 := by
  rw [delayInterp_succ, delayIndex_two_eq_one hq0 hq1, delayFrac_two_eq_of_half_le hq0 hq1]
  ring

/-- For `0 < q < 1/3`, `delayIndex q 3 = 0`. -/
theorem delayIndex_three_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) :
    delayIndex q 3 = 0 :=
  delayIndex_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)

/-- For `0 < q < 1/3`, `delayFrac q 3 = 3 * q`. -/
theorem delayFrac_three_eq_of_lt_third {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) :
    delayFrac q 3 = 3 * q := by
  rw [delayFrac_apply, delayIndex_three_eq_zero hq0 hq1]
  ring

/-- For `0 < q < 1/3`, `delayInterp q x 3 = (1 - 3 * q) * x 0 + (3 * q) * x 1`. -/
theorem delayInterp_three_eq_of_lt_third {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) (x : ℕ → ℝ) :
    delayInterp q x 3 = (1 - 3 * q) * x 0 + (3 * q) * x 1 := by
  rw [delayInterp_succ, delayIndex_three_eq_zero hq0 hq1, delayFrac_three_eq_of_lt_third hq0 hq1]

/-- For `1/3 ≤ q < 2/3`, `delayIndex q 3 = 1`. -/
theorem delayIndex_three_eq_one {q : ℝ} (hq0 : 1 / 3 ≤ q) (hq1 : q < 2 / 3) :
    delayIndex q 3 = 1 :=
  delayIndex_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)

/-- For `1/3 ≤ q < 2/3`, `delayFrac q 3 = 3 * q - 1`. -/
theorem delayFrac_three_eq_of_third_le {q : ℝ} (hq0 : 1 / 3 ≤ q) (hq1 : q < 2 / 3) :
    delayFrac q 3 = 3 * q - 1 := by
  rw [delayFrac_apply, delayIndex_three_eq_one hq0 hq1]
  ring

/-- For `1/3 ≤ q < 2/3`, `delayInterp q x 3 = (2 - 3 * q) * x 1 + (3 * q - 1) * x 2`. -/
theorem delayInterp_three_eq_of_third_le {q : ℝ} (hq0 : 1 / 3 ≤ q) (hq1 : q < 2 / 3)
    (x : ℕ → ℝ) :
    delayInterp q x 3 = (2 - 3 * q) * x 1 + (3 * q - 1) * x 2 := by
  rw [delayInterp_succ, delayIndex_three_eq_one hq0 hq1, delayFrac_three_eq_of_third_le hq0 hq1]
  ring

/-- For `2/3 ≤ q < 1`, `delayIndex q 3 = 2`. -/
theorem delayIndex_three_eq_two {q : ℝ} (hq0 : 2 / 3 ≤ q) (hq1 : q < 1) :
    delayIndex q 3 = 2 :=
  delayIndex_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)

/-- For `2/3 ≤ q < 1`, `delayFrac q 3 = 3 * q - 2`. -/
theorem delayFrac_three_eq_of_two_thirds_le {q : ℝ} (hq0 : 2 / 3 ≤ q) (hq1 : q < 1) :
    delayFrac q 3 = 3 * q - 2 := by
  rw [delayFrac_apply, delayIndex_three_eq_two hq0 hq1]
  ring

/-- For `2/3 ≤ q < 1`, `delayInterp q x 3 = (3 - 3 * q) * x 2 + (3 * q - 2) * x 3`. -/
theorem delayInterp_three_eq_of_two_thirds_le {q : ℝ} (hq0 : 2 / 3 ≤ q) (hq1 : q < 1)
    (x : ℕ → ℝ) :
    delayInterp q x 3 = (3 - 3 * q) * x 2 + (3 * q - 2) * x 3 := by
  rw [delayInterp_succ, delayIndex_three_eq_two hq0 hq1,
    delayFrac_three_eq_of_two_thirds_le hq0 hq1]
  ring

/-! ### Predictor-corrector method -/

/-- Recursive predictor-corrector state `(x_n, μ_n)` for `x'(t) = f(t, x(t), x(qt))` with initial
value `x₀`, proportional delay `q`, and time step `h`. At `n = 0`, returns `(x₀, x₀)`. At `n + 1`,
computes the forward Euler predictor `x_{n+1}^p`, forms either the direct delayed interpolation
(when `delayIndex q (n + 1) + 1 ≤ n`) or the predicted delay `μ_{n+1}^p`, applies the Heun
trapezoidal corrector to obtain `x_{n+1}`, and updates `μ_{n+1}`. -/
noncomputable def pcState (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, x₀)
  | n + 1 =>
    let st := pcState f q h x₀ n
    let xn := st.1
    let mun := st.2
    let xp := xn + h * f ((n : ℝ) * h) xn mun
    let mup :=
      if _hidx : delayIndex q (n + 1) + 1 ≤ n then
        (1 - delayFrac q (n + 1)) * (pcState f q h x₀ (delayIndex q (n + 1))).1 +
          delayFrac q (n + 1) * (pcState f q h x₀ (delayIndex q (n + 1) + 1)).1
      else
        (1 - delayFrac q (n + 1)) * xn + delayFrac q (n + 1) * xp
    let xnext := xn + (h / 2) * (f (((n + 1 : ℕ) : ℝ) * h) xp mup + f ((n : ℝ) * h) xn mun)
    let munext :=
      if delayIndex q (n + 1) + 1 ≤ n then
        mup
      else
        (1 - delayFrac q (n + 1)) * xn + delayFrac q (n + 1) * xnext
    (xnext, munext)
termination_by n => n
decreasing_by all_goals omega

/-- Numerical solution sequence `x_n` produced by the predictor-corrector state `pcState`. -/
noncomputable def pcSol (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) (n : ℕ) : ℝ :=
  (pcState f q h x₀ n).1

/-- Definitional unfolding lemma for `pcSol`. -/
theorem pcSol_def (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) (n : ℕ) :
    pcSol f q h x₀ n = (pcState f q h x₀ n).1 := rfl

@[simp, grind =]
theorem pcSol_zero (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) : pcSol f q h x₀ 0 = x₀ := by
  simp [pcSol_def, pcState]

/-- Delayed approximation sequence `μ_n` produced by the predictor-corrector state `pcState`. -/
noncomputable def pcDelay (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) (n : ℕ) : ℝ :=
  (pcState f q h x₀ n).2

/-- Definitional unfolding lemma for `pcDelay`. -/
theorem pcDelay_def (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) (n : ℕ) :
    pcDelay f q h x₀ n = (pcState f q h x₀ n).2 := rfl

@[simp, grind =]
theorem pcDelay_zero (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) : pcDelay f q h x₀ 0 = x₀ := by
  simp [pcDelay_def, pcState]

/-- Forward Euler predictor `x_{n+1}^p` computed at step `n` for step `n + 1`. -/
noncomputable def pcPred (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) (n : ℕ) : ℝ :=
  pcSol f q h x₀ n + h * f (gridTime h n) (pcSol f q h x₀ n) (pcDelay f q h x₀ n)

/-- Explicit formula for the forward Euler predictor `x_{n+1}^p` at step `n`. -/
theorem pcPred_eq (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) (n : ℕ) :
    pcPred f q h x₀ n =
      pcSol f q h x₀ n + h * f (gridTime h n) (pcSol f q h x₀ n) (pcDelay f q h x₀ n) := rfl

/-- Predicted delayed value `μ_{n+1}^p` formed by linear interpolation between `x_n` and `x_{n+1}^p`
at step `n` for step `n + 1`. -/
noncomputable def pcDelayPred (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) (n : ℕ) : ℝ :=
  (1 - delayFrac q (n + 1)) * pcSol f q h x₀ n + delayFrac q (n + 1) * pcPred f q h x₀ n

/-- Explicit formula for the delayed predictor `μ_{n+1}^p` at step `n`. -/
theorem pcDelayPred_eq (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) (n : ℕ) :
    pcDelayPred f q h x₀ n =
      (1 - delayFrac q (n + 1)) * pcSol f q h x₀ n +
        delayFrac q (n + 1) * pcPred f q h x₀ n := rfl

/-- For `0 ≤ q < 1`, the delayed state `pcDelay f q h x₀ n` always equals the delayed linear
interpolation `delayInterp q (pcSol f q h x₀) n` at every step `n`. -/
theorem pcDelay_eq_delayInterp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) (n : ℕ) : pcDelay f q h x₀ n = delayInterp q (pcSol f q h x₀) n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [pcDelay_def, pcState]
    dsimp only
    split_ifs with hidx
    · rw [delayInterp_succ, pcSol_def, pcSol_def]
    · have hle : delayIndex q (k + 1) + 1 ≤ k + 1 :=
        delayIndex_succ_le hq0 hq1 (Nat.succ_pos k)
      have heq : delayIndex q (k + 1) = k := by omega
      rw [delayInterp_succ, heq, pcSol_def, pcSol_def, pcState]
      dsimp only
      split_ifs
      rfl

private lemma pcSol_succ_of_not_idx_le (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) {n : ℕ}
    (hnot : ¬ delayIndex q (n + 1) + 1 ≤ n) :
    pcSol f q h x₀ (n + 1) =
      pcSol f q h x₀ n +
        (h / 2) *
          (f (gridTime h (n + 1)) (pcPred f q h x₀ n) (pcDelayPred f q h x₀ n) +
            f (gridTime h n) (pcSol f q h x₀ n) (pcDelay f q h x₀ n)) := by
  rw [pcSol_def, pcState]
  dsimp only
  split_ifs
  rw [← pcSol_def, ← pcDelay_def]
  simp only [← gridTime_apply]
  rw [← pcPred_eq, ← pcDelayPred_eq]

private lemma pcSol_succ_of_idx_le (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) {n : ℕ}
    (hidx : delayIndex q (n + 1) + 1 ≤ n) :
    pcSol f q h x₀ (n + 1) =
      pcSol f q h x₀ n +
        (h / 2) *
          (f (gridTime h (n + 1)) (pcPred f q h x₀ n) (pcDelay f q h x₀ (n + 1)) +
            f (gridTime h n) (pcSol f q h x₀ n) (pcDelay f q h x₀ n)) := by
  have hdel :
      pcDelay f q h x₀ (n + 1) =
        (1 - delayFrac q (n + 1)) * (pcState f q h x₀ (delayIndex q (n + 1))).1 +
          delayFrac q (n + 1) * (pcState f q h x₀ (delayIndex q (n + 1) + 1)).1 := by
    rw [pcDelay_def, pcState]
    dsimp only
    split_ifs
    rfl
  rw [pcSol_def, pcState]
  dsimp only
  split_ifs
  rw [← hdel, ← pcSol_def, ← pcDelay_def]
  simp only [← gridTime_apply]
  rw [← pcPred_eq]

/-- Corrector step for `n + 1 ≤ pcImplicitHorizon q` (`0 < q < 1`): uses the predicted delay
`pcDelayPred f q h x₀ n`. -/
theorem pcSol_succ_of_le_horizon {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) {n : ℕ} (hn : n + 1 ≤ pcImplicitHorizon q) :
    pcSol f q h x₀ (n + 1) =
      pcSol f q h x₀ n +
        (h / 2) *
          (f (gridTime h (n + 1)) (pcPred f q h x₀ n) (pcDelayPred f q h x₀ n) +
            f (gridTime h n) (pcSol f q h x₀ n) (pcDelay f q h x₀ n)) := by
  have hnot : ¬ delayIndex q (n + 1) + 1 ≤ n := by
    have hiff := delayIndex_succ_le_pred_iff hq0 hq1 (Nat.succ_le_succ (Nat.zero_le n))
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hiff
    rw [hiff]
    exact not_lt.2 hn
  exact pcSol_succ_of_not_idx_le f q h x₀ hnot

/-- Corrector step for `pcImplicitHorizon q < n + 1` (`0 < q < 1`): uses the already-determined
delayed interpolation `pcDelay f q h x₀ (n + 1)`. -/
theorem pcSol_succ_of_gt_horizon {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) {n : ℕ} (hn : pcImplicitHorizon q < n + 1) :
    pcSol f q h x₀ (n + 1) =
      pcSol f q h x₀ n +
        (h / 2) *
          (f (gridTime h (n + 1)) (pcPred f q h x₀ n) (pcDelay f q h x₀ (n + 1)) +
            f (gridTime h n) (pcSol f q h x₀ n) (pcDelay f q h x₀ n)) := by
  have hidx : delayIndex q (n + 1) + 1 ≤ n := by
    have hiff := delayIndex_succ_le_pred_iff hq0 hq1 (Nat.succ_le_succ (Nat.zero_le n))
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hiff
    exact hiff.2 hn
  exact pcSol_succ_of_idx_le f q h x₀ hidx

/-- Initial forward Euler predictor `x_1^p = x₀ + h * f 0 x₀ x₀`. -/
theorem pcPred_zero_eq (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) :
    pcPred f q h x₀ 0 = x₀ + h * f 0 x₀ x₀ := by
  rw [pcPred_eq, gridTime_apply, Nat.cast_zero, zero_mul, pcSol_zero, pcDelay_zero]

/-- Initial delayed predictor `μ_1^p = (1 - q) * x₀ + q * x_1^p` for `0 < q < 1`. -/
theorem pcDelayPred_zero_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) : pcDelayPred f q h x₀ 0 = (1 - q) * x₀ + q * pcPred f q h x₀ 0 := by
  rw [pcDelayPred_eq, Nat.zero_add, delayFrac_one_eq hq0 hq1, pcSol_zero]

/-- First corrector step `x_1` (`0 < q < 1`). -/
theorem pcSol_one_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcSol f q h x₀ 1 =
      x₀ + (h / 2) * (f h (pcPred f q h x₀ 0) (pcDelayPred f q h x₀ 0) + f 0 x₀ x₀) := by
  have h1 : (1 : ℕ) ≤ pcImplicitHorizon q := one_le_pcImplicitHorizon hq0.le hq1
  rw [pcSol_succ_of_le_horizon hq0 hq1 f h x₀ h1, gridTime_apply, gridTime_apply,
    Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, pcSol_zero, pcDelay_zero]

/-- First delayed update `μ_1 = (1 - q) * x₀ + q * x_1` (`0 < q < 1`). -/
theorem pcDelay_one_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcDelay f q h x₀ 1 = (1 - q) * x₀ + q * pcSol f q h x₀ 1 := by
  rw [pcDelay_eq_delayInterp hq0.le hq1, delayInterp_one_eq hq0 hq1, pcSol_zero]

/-- Second forward Euler predictor `x_2^p = x_1 + h * f h x_1 μ_1`. -/
theorem pcPred_one_eq (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) :
    pcPred f q h x₀ 1 =
      pcSol f q h x₀ 1 + h * f h (pcSol f q h x₀ 1) (pcDelay f q h x₀ 1) := by
  rw [pcPred_eq, gridTime_apply, Nat.cast_one, one_mul]

/-- When `0 < q < 1/2`, `μ_2 = (1 - 2 * q) * x₀ + (2 * q) * x_1`. -/
theorem pcDelay_two_eq_of_lt_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) :
    pcDelay f q h x₀ 2 = (1 - 2 * q) * x₀ + (2 * q) * pcSol f q h x₀ 1 := by
  rw [pcDelay_eq_delayInterp hq0.le (by linarith), delayInterp_two_eq_of_lt_half hq0 hq1,
    pcSol_zero]

/-- When `0 < q < 1/2`, `x_2` uses the known delayed value `μ_2`. -/
theorem pcSol_two_eq_of_lt_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) :
    pcSol f q h x₀ 2 =
      pcSol f q h x₀ 1 +
        (h / 2) *
          (f (2 * h) (pcPred f q h x₀ 1) (pcDelay f q h x₀ 2) +
            f h (pcSol f q h x₀ 1) (pcDelay f q h x₀ 1)) := by
  have hidx : delayIndex q 2 + 1 ≤ 1 := by
    rw [delayIndex_two_eq_zero hq0 hq1]
  simpa [gridTime_apply] using pcSol_succ_of_idx_le f q h x₀ hidx

/-- When `1/2 ≤ q < 1`, the delayed predictor is
`μ_2^p = (2 - 2 * q) * x_1 + (2 * q - 1) * x_2^p`. -/
theorem pcDelayPred_one_eq_of_half_le {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1)
    (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcDelayPred f q h x₀ 1 =
      (2 - 2 * q) * pcSol f q h x₀ 1 + (2 * q - 1) * pcPred f q h x₀ 1 := by
  rw [pcDelayPred_eq, show (1 : ℕ) + 1 = 2 from rfl, delayFrac_two_eq_of_half_le hq0 hq1]
  ring

/-- When `1/2 ≤ q < 1`, `x_2` uses the delayed predictor `μ_2^p`. -/
theorem pcSol_two_eq_of_half_le {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) :
    pcSol f q h x₀ 2 =
      pcSol f q h x₀ 1 +
        (h / 2) *
          (f (2 * h) (pcPred f q h x₀ 1) (pcDelayPred f q h x₀ 1) +
            f h (pcSol f q h x₀ 1) (pcDelay f q h x₀ 1)) := by
  have hnot : ¬ delayIndex q 2 + 1 ≤ 1 := by
    rw [delayIndex_two_eq_one hq0 hq1]
    omega
  simpa [gridTime_apply] using pcSol_succ_of_not_idx_le f q h x₀ hnot

/-- When `1/2 ≤ q < 1`, `μ_2 = (2 - 2 * q) * x_1 + (2 * q - 1) * x_2`. -/
theorem pcDelay_two_eq_of_half_le {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) :
    pcDelay f q h x₀ 2 = (2 - 2 * q) * pcSol f q h x₀ 1 + (2 * q - 1) * pcSol f q h x₀ 2 := by
  rw [pcDelay_eq_delayInterp (by linarith) hq1, delayInterp_two_eq_of_half_le hq0 hq1]

/-- Third forward Euler predictor `x_3^p = x_2 + h * f (2 * h) x_2 μ_2`. -/
theorem pcPred_two_eq (f : ℝ → ℝ → ℝ → ℝ) (q h x₀ : ℝ) :
    pcPred f q h x₀ 2 =
      pcSol f q h x₀ 2 + h * f (2 * h) (pcSol f q h x₀ 2) (pcDelay f q h x₀ 2) := by
  rw [pcPred_eq, gridTime_apply]
  norm_num

/-- When `0 < q < 1/3`, `μ_3 = (1 - 3 * q) * x₀ + (3 * q) * x_1`. -/
theorem pcDelay_three_eq_of_lt_third {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3)
    (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcDelay f q h x₀ 3 = (1 - 3 * q) * x₀ + (3 * q) * pcSol f q h x₀ 1 := by
  rw [pcDelay_eq_delayInterp hq0.le (by linarith), delayInterp_three_eq_of_lt_third hq0 hq1,
    pcSol_zero]

/-- When `1/3 ≤ q < 2/3`, `μ_3 = (2 - 3 * q) * x_1 + (3 * q - 1) * x_2`. -/
theorem pcDelay_three_eq_of_third_le {q : ℝ} (hq0 : 1 / 3 ≤ q) (hq1 : q < 2 / 3)
    (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcDelay f q h x₀ 3 = (2 - 3 * q) * pcSol f q h x₀ 1 + (3 * q - 1) * pcSol f q h x₀ 2 := by
  rw [pcDelay_eq_delayInterp (by linarith) (by linarith), delayInterp_three_eq_of_third_le hq0 hq1]

/-- When `2/3 ≤ q < 1`, the delayed predictor is
`μ_3^p = (3 - 3 * q) * x_2 + (3 * q - 2) * x_3^p`. -/
theorem pcDelayPred_two_eq_of_two_thirds_le {q : ℝ} (hq0 : 2 / 3 ≤ q) (hq1 : q < 1)
    (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcDelayPred f q h x₀ 2 =
      (3 - 3 * q) * pcSol f q h x₀ 2 + (3 * q - 2) * pcPred f q h x₀ 2 := by
  rw [pcDelayPred_eq, show (2 : ℕ) + 1 = 3 from rfl, delayFrac_three_eq_of_two_thirds_le hq0 hq1]
  ring

/-- When `2/3 ≤ q < 1`, `μ_3 = (3 - 3 * q) * x_2 + (3 * q - 2) * x_3`. -/
theorem pcDelay_three_eq_of_two_thirds_le {q : ℝ} (hq0 : 2 / 3 ≤ q) (hq1 : q < 1)
    (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcDelay f q h x₀ 3 = (3 - 3 * q) * pcSol f q h x₀ 2 + (3 * q - 2) * pcSol f q h x₀ 3 := by
  rw [pcDelay_eq_delayInterp (by linarith) hq1, delayInterp_three_eq_of_two_thirds_le hq0 hq1]

/-- When `0 < q < 1/3`, `x_3` uses the known delayed value `μ_3`. -/
theorem pcSol_three_eq_of_lt_third {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) (f : ℝ → ℝ → ℝ → ℝ)
    (h x₀ : ℝ) :
    pcSol f q h x₀ 3 =
      pcSol f q h x₀ 2 +
        (h / 2) *
          (f (3 * h) (pcPred f q h x₀ 2) (pcDelay f q h x₀ 3) +
            f (2 * h) (pcSol f q h x₀ 2) (pcDelay f q h x₀ 2)) := by
  have hidx : delayIndex q 3 + 1 ≤ 2 := by
    rw [delayIndex_three_eq_zero hq0 hq1]
    decide
  simpa [gridTime_apply] using pcSol_succ_of_idx_le f q h x₀ hidx

/-- When `1/3 ≤ q < 2/3`, `x_3` uses the known delayed value `μ_3`. -/
theorem pcSol_three_eq_of_third_le {q : ℝ} (hq0 : 1 / 3 ≤ q) (hq1 : q < 2 / 3)
    (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcSol f q h x₀ 3 =
      pcSol f q h x₀ 2 +
        (h / 2) *
          (f (3 * h) (pcPred f q h x₀ 2) (pcDelay f q h x₀ 3) +
            f (2 * h) (pcSol f q h x₀ 2) (pcDelay f q h x₀ 2)) := by
  have hidx : delayIndex q 3 + 1 ≤ 2 := by
    rw [delayIndex_three_eq_one hq0 hq1]
  simpa [gridTime_apply] using pcSol_succ_of_idx_le f q h x₀ hidx

/-- When `2/3 ≤ q < 1`, `x_3` uses the delayed predictor `μ_3^p`. -/
theorem pcSol_three_eq_of_two_thirds_le {q : ℝ} (hq0 : 2 / 3 ≤ q) (hq1 : q < 1)
    (f : ℝ → ℝ → ℝ → ℝ) (h x₀ : ℝ) :
    pcSol f q h x₀ 3 =
      pcSol f q h x₀ 2 +
        (h / 2) *
          (f (3 * h) (pcPred f q h x₀ 2) (pcDelayPred f q h x₀ 2) +
            f (2 * h) (pcSol f q h x₀ 2) (pcDelay f q h x₀ 2)) := by
  have hnot : ¬ delayIndex q 3 + 1 ≤ 2 := by
    rw [delayIndex_three_eq_two hq0 hq1]
    omega
  simpa [gridTime_apply] using pcSol_succ_of_not_idx_le f q h x₀ hnot

/-! ### Error estimates and `O(h)` convergence -/

/-- A function `x : ℝ → ℝ` is a solution to the general pantograph initial-value problem
`x'(t) = f(t, x(t), x(q * t))` on `[0, T]` if it has derivative `f t (x t) (x (q * t))` within
`Set.Icc 0 T` at every `t ∈ Set.Icc 0 T`. -/
def IsGeneralPantographSolOn (f : ℝ → ℝ → ℝ → ℝ) (q T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f t (x t) (x (q * t))) (Set.Icc 0 T) t

@[simp, grind =]
theorem isGeneralPantographSolOn_iff (f : ℝ → ℝ → ℝ → ℝ) (q T : ℝ) (x : ℝ → ℝ) :
    IsGeneralPantographSolOn f q T x ↔
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f t (x t) (x (q * t))) (Set.Icc 0 T) t :=
  Iff.rfl

private lemma hasDerivWithinAt_sub_const_mul {x x' : ℝ → ℝ} {T c : ℝ}
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (x' s) (Set.Icc 0 T) s)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun y ↦ x y - c * y) (x' s - c) (Set.Icc 0 T) s := by
  have hid : HasDerivWithinAt (fun y : ℝ ↦ c * y) c (Set.Icc 0 T) s := by
    simpa using (hasDerivWithinAt_id s (Set.Icc 0 T)).const_mul c
  exact (hx s hs).sub hid

/-- Linear interpolation error bound on `[0, T]`: if `x` has `M₂`-Lipschitz derivative `x'` on
`[0, T]` and `a ≤ b` lie in `[0, T]`, then for every convex parameter `δ ∈ [0, 1]`,
`|(1 - δ) * x a + δ * x b - x ((1 - δ) * a + δ * b)| ≤ (1 / 4) * M₂ * (b - a) ^ 2`. -/
theorem linear_interp_error_le {x x' : ℝ → ℝ} {T M₂ a b δ : ℝ}
    (hM₂ : 0 ≤ M₂) (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (x' s) (Set.Icc 0 T) s)
    (hx' : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T, |x' u - x' v| ≤ M₂ * |u - v|) :
    |(1 - δ) * x a + δ * x b - x ((1 - δ) * a + δ * b)| ≤ (1 / 4) * M₂ * (b - a) ^ 2 := by
  set t := (1 - δ) * a + δ * b
  have hat : a ≤ t := by nlinarith
  have htb : t ≤ b := by nlinarith
  have ht : t ∈ Set.Icc 0 T := ⟨ha.1.trans hat, htb.trans hb.2⟩
  let g : ℝ → ℝ := fun s ↦ x s - x' t * s
  have hg : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g (x' s - x' t) (Set.Icc 0 T) s :=
    fun s hs ↦ hasDerivWithinAt_sub_const_mul hx hs
  have hg_at : |g a - g t| ≤ δ ^ 2 * M₂ * (b - a) ^ 2 := by
    have hsub : Set.Icc a t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha.1 (htb.trans hb.2)
    have hbound : ∀ s ∈ Set.Icc a t, ‖x' s - x' t‖ ≤ M₂ * (t - a) := by
      intro s hs
      rw [Real.norm_eq_abs]
      calc |x' s - x' t| ≤ M₂ * |s - t| := hx' s (hsub hs) t ht
        _ = M₂ * (t - s) := by rw [abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
        _ ≤ M₂ * (t - a) := by gcongr; exact hs.1
    have hmv := (convex_Icc a t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg s (hsub hs)).mono hsub) hbound (Set.right_mem_Icc.2 hat)
      (Set.left_mem_Icc.2 hat)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hat), neg_sub] at hmv
    have hta : t - a = δ * (b - a) := by simp [t]; ring
    calc |g a - g t| ≤ M₂ * (t - a) * (t - a) := hmv
      _ = δ ^ 2 * M₂ * (b - a) ^ 2 := by rw [hta]; ring
  have hg_tb : |g b - g t| ≤ (1 - δ) ^ 2 * M₂ * (b - a) ^ 2 := by
    have hsub : Set.Icc t b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc (ha.1.trans hat) hb.2
    have hbound : ∀ s ∈ Set.Icc t b, ‖x' s - x' t‖ ≤ M₂ * (b - t) := by
      intro s hs
      rw [Real.norm_eq_abs]
      calc |x' s - x' t| ≤ M₂ * |s - t| := hx' s (hsub hs) t ht
        _ = M₂ * (s - t) := by rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
        _ ≤ M₂ * (b - t) := by gcongr; exact hs.2
    have hmv := (convex_Icc t b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg s (hsub hs)).mono hsub) hbound (Set.left_mem_Icc.2 htb)
      (Set.right_mem_Icc.2 htb)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htb)] at hmv
    have hbt : b - t = (1 - δ) * (b - a) := by simp [t]; ring
    calc |g b - g t| ≤ M₂ * (b - t) * (b - t) := hmv
      _ = (1 - δ) ^ 2 * M₂ * (b - a) ^ 2 := by rw [hbt]; ring
  have hcomb : (1 - δ) * x a + δ * x b - x t = (1 - δ) * (g a - g t) + δ * (g b - g t) := by
    simp only [g, t]
    ring
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  have hquad : δ * (1 - δ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * δ - 1)]
  calc |(1 - δ) * x a + δ * x b - x t|
      = |(1 - δ) * (g a - g t) + δ * (g b - g t)| := by rw [hcomb]
    _ ≤ |(1 - δ) * (g a - g t)| + |δ * (g b - g t)| := abs_add_le _ _
    _ = (1 - δ) * |g a - g t| + δ * |g b - g t| := by
        rw [abs_mul, abs_of_nonneg h1δ, abs_mul, abs_of_nonneg hδ0]
    _ ≤ (1 - δ) * (δ ^ 2 * M₂ * (b - a) ^ 2) + δ * ((1 - δ) ^ 2 * M₂ * (b - a) ^ 2) := by
        gcongr
    _ = δ * (1 - δ) * (M₂ * (b - a) ^ 2) := by ring
    _ ≤ (1 / 4) * (M₂ * (b - a) ^ 2) :=
        mul_le_mul_of_nonneg_right hquad (mul_nonneg hM₂ (sq_nonneg _))
    _ = (1 / 4) * M₂ * (b - a) ^ 2 := by ring

/-- Delayed linear interpolation error bound for grid samples `j ↦ x (gridTime h j)` on
`[0, T]`: `|delayInterp q (fun j ↦ x (gridTime h j)) n - x (q * gridTime h n)| ≤ (1/4) * M₂ * h^2`.
-/
theorem delayInterp_error_le {q T M₂ h : ℝ} {x x' : ℝ → ℝ} {n : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hh : 0 < h) (hM₂ : 0 ≤ M₂) (hn : (n : ℝ) * h ≤ T)
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (x' s) (Set.Icc 0 T) s)
    (hx' : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T, |x' u - x' v| ≤ M₂ * |u - v|) :
    |delayInterp q (fun j ↦ x (gridTime h j)) n - x (q * gridTime h n)| ≤
      (1 / 4) * M₂ * h ^ 2 := by
  cases n with
  | zero =>
    simp only [delayInterp_zero, gridTime_apply, Nat.cast_zero, zero_mul, mul_zero, sub_self,
      abs_zero]
    positivity
  | succ k =>
    set m := delayIndex q (k + 1)
    set δ := delayFrac q (k + 1)
    have hsucc_le : m + 1 ≤ k + 1 := delayIndex_succ_le hq0.le hq1 (Nat.succ_pos k)
    have ha : gridTime h m ∈ Set.Icc 0 T := by
      rw [gridTime_apply]
      refine ⟨mul_nonneg (Nat.cast_nonneg m) hh.le, ?_⟩
      calc (m : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
            gcongr; exact_mod_cast Nat.le_of_succ_le hsucc_le
        _ ≤ T := hn
    have hb : gridTime h (m + 1) ∈ Set.Icc 0 T := by
      rw [gridTime_apply]
      refine ⟨mul_nonneg (Nat.cast_nonneg (m + 1)) hh.le, ?_⟩
      calc ((m + 1 : ℕ) : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by gcongr
        _ ≤ T := hn
    have hab : gridTime h m ≤ gridTime h (m + 1) := by
      rw [gridTime_apply, gridTime_apply]
      gcongr
      exact_mod_cast Nat.le_succ m
    have hdiff : gridTime h (m + 1) - gridTime h m = h := by
      rw [gridTime_apply, gridTime_apply, Nat.cast_add, Nat.cast_one]
      ring
    have hpt : (1 - δ) * gridTime h m + δ * gridTime h (m + 1) = q * gridTime h (k + 1) := by
      simp only [δ, delayFrac_apply, m, gridTime_apply, Nat.cast_add, Nat.cast_one]
      ring
    have hlin := linear_interp_error_le hM₂ ha hb hab (delayFrac_nonneg hq0.le (k + 1))
      (delayFrac_lt_one hq0.le (k + 1)).le hx hx'
    rw [delayInterp_succ]
    change _ ≤ _ at hlin
    rw [show (1 - delayFrac q (k + 1)) * gridTime h m + delayFrac q (k + 1) * gridTime h (m + 1) =
      q * gridTime h (k + 1) from hpt, hdiff] at hlin
    exact hlin

/-- Forward Euler local step error bound when `x'` is `M₂`-Lipschitz on `[0, T]`:
`|x b - x a - (b - a) * x' a| ≤ M₂ * (b - a) ^ 2`. -/
theorem euler_step_error_le {x x' : ℝ → ℝ} {T M₂ a b : ℝ}
    (hM₂ : 0 ≤ M₂) (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b)
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (x' s) (Set.Icc 0 T) s)
    (hx' : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T, |x' u - x' v| ≤ M₂ * |u - v|) :
    |x b - x a - (b - a) * x' a| ≤ M₂ * (b - a) ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ x s - x' a * s
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha.1 hb.2
  have hbound : ∀ s ∈ Set.Icc a b, ‖x' s - x' a‖ ≤ M₂ * (b - a) := by
    intro s hs
    rw [Real.norm_eq_abs]
    calc |x' s - x' a| ≤ M₂ * |s - a| := hx' s (hsub hs) a ha
      _ = M₂ * (s - a) := by rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
      _ ≤ M₂ * (b - a) := by gcongr; exact hs.2
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hasDerivWithinAt_sub_const_mul hx (hsub hs)).mono hsub)
    hbound (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at hmv
  have hg_eq : g b - g a = x b - x a - (b - a) * x' a := by simp only [g]; ring
  calc |x b - x a - (b - a) * x' a| = |g b - g a| := by rw [hg_eq]
    _ ≤ M₂ * (b - a) * (b - a) := hmv
    _ = M₂ * (b - a) ^ 2 := by ring

/-- Trapezoidal quadrature error bound when `x'` is `M₂`-Lipschitz on `[0, T]`:
`|x b - x a - ((b - a) / 2) * (x' b + x' a)| ≤ (1 / 2) * M₂ * (b - a) ^ 2`. -/
theorem trapezoidal_step_error_le {x x' : ℝ → ℝ} {T M₂ a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b)
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (x' s) (Set.Icc 0 T) s)
    (hx' : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T, |x' u - x' v| ≤ M₂ * |u - v|) :
    |x b - x a - ((b - a) / 2) * (x' b + x' a)| ≤ (1 / 2) * M₂ * (b - a) ^ 2 := by
  let c := (x' b + x' a) / 2
  let g : ℝ → ℝ := fun s ↦ x s - c * s
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha.1 hb.2
  have hbound : ∀ s ∈ Set.Icc a b, ‖x' s - c‖ ≤ (1 / 2) * M₂ * (b - a) := by
    intro s hs
    have hsp : x' s - c = ((x' s - x' a) + (x' s - x' b)) / 2 := by simp only [c]; ring
    rw [Real.norm_eq_abs, hsp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |x' s - x' a| ≤ M₂ * (s - a) := by
      calc |x' s - x' a| ≤ M₂ * |s - a| := hx' s (hsub hs) a ha
        _ = M₂ * (s - a) := by rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
    have h2 : |x' s - x' b| ≤ M₂ * (b - s) := by
      calc |x' s - x' b| ≤ M₂ * |s - b| := hx' s (hsub hs) b hb
        _ = M₂ * (b - s) := by rw [abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
    calc |(x' s - x' a) + (x' s - x' b)| / 2
        ≤ (|x' s - x' a| + |x' s - x' b|) / 2 := by
          gcongr; exact abs_add_le _ _
      _ ≤ (M₂ * (s - a) + M₂ * (b - s)) / 2 := by gcongr
      _ = (1 / 2) * M₂ * (b - a) := by ring
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hasDerivWithinAt_sub_const_mul hx (hsub hs)).mono hsub)
    hbound (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at hmv
  have hg_eq : g b - g a = x b - x a - ((b - a) / 2) * (x' b + x' a) := by
    simp only [g, c]
    ring
  calc |x b - x a - ((b - a) / 2) * (x' b + x' a)| = |g b - g a| := by rw [hg_eq]
    _ ≤ (1 / 2) * M₂ * (b - a) * (b - a) := hmv
    _ = (1 / 2) * M₂ * (b - a) ^ 2 := by ring

private lemma abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| :=
  (abs_sub (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma convex_combo_sub_le_same {δ a₀ b₀ E : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha : |a₀| ≤ E) (hb : |b₀| ≤ E) :
    |(1 - δ) * a₀ + δ * b₀| ≤ E := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  calc |(1 - δ) * a₀ + δ * b₀|
      ≤ |(1 - δ) * a₀| + |δ * b₀| := abs_add_le _ _
    _ = (1 - δ) * |a₀| + δ * |b₀| := by
        rw [abs_mul, abs_of_nonneg h1δ, abs_mul, abs_of_nonneg hδ0]
    _ ≤ (1 - δ) * E + δ * E := by gcongr
    _ = E := by ring

private lemma discrete_gronwall_max_bound {e : ℕ → ℝ} {c K h : ℝ} {N : ℕ}
    (hc : 0 < c) (hK : 0 ≤ K) (hh : 0 ≤ h) (he0 : e 0 = 0)
    (hstep : ∀ n < N, ∀ E : ℝ, 0 ≤ E → (∀ j ≤ n, e j ≤ E) →
      e (n + 1) ≤ (1 + c * h) * E + K * h ^ 2) :
    ∀ n ≤ N, e n ≤ (K / c) * ((1 + c * h) ^ n - 1) * h := by
  let M : ℕ → ℝ := fun n ↦ (K / c) * ((1 + c * h) ^ n - 1) * h
  have h1ch : 1 ≤ 1 + c * h := le_add_of_nonneg_right (mul_nonneg hc.le hh)
  have hM_nonneg : ∀ n, 0 ≤ M n := fun n ↦
    mul_nonneg (mul_nonneg (div_nonneg hK hc.le) (sub_nonneg.2 (one_le_pow₀ h1ch))) hh
  have hM_mono : ∀ n, M n ≤ M (n + 1) := fun n ↦ by
    simp only [M]
    gcongr
    exact Nat.le_succ n
  have hM_rec : ∀ n, (1 + c * h) * M n + K * h ^ 2 = M (n + 1) := fun n ↦ by
    simp only [M]
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hmain : ∀ n ≤ N, ∀ j ≤ n, e j ≤ M n := by
    intro n
    induction n with
    | zero =>
      intro _ j hj
      have hj0 : j = 0 := Nat.le_zero.1 hj
      subst hj0
      simp only [M, pow_zero, sub_self, mul_zero, zero_mul, he0, le_rfl]
    | succ n ih =>
      intro hnN j hj
      have hn_lt : n < N := Nat.lt_of_succ_le hnN
      have hn_le : n ≤ N := hn_lt.le
      rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
      · exact (ih hn_le j (Nat.lt_succ_iff.1 hj_lt)).trans (hM_mono n)
      · exact (hstep n hn_lt (M n) (hM_nonneg n) (ih hn_le)).trans_eq (hM_rec n)
  intro n hn
  exact hmain n hn n le_rfl

private lemma pcSol_one_step_error {f : ℝ → ℝ → ℝ → ℝ} {q h T L M₂ : ℝ} {x : ℝ → ℝ} {n : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hh : 0 < h) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂)
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ v₁ v₂,
      |f t u₁ v₁ - f t u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|))
    (hsol : IsGeneralPantographSolOn f q T x)
    (hx'_lip : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T,
      |f u (x u) (x (q * u)) - f v (x v) (x (q * v))| ≤ M₂ * |u - v|)
    (hn1 : ((n + 1 : ℕ) : ℝ) * h ≤ T)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ j ≤ n, |pcSol f q h (x 0) j - x (gridTime h j)| ≤ E) :
    |pcSol f q h (x 0) (n + 1) - x (gridTime h (n + 1))| ≤
      (1 + (2 * L * (1 + L * T) + 1) * h) * E + M₂ * (1 + L * T) ^ 2 * h ^ 2 := by
  let x' : ℝ → ℝ := fun t ↦ f t (x t) (x (q * t))
  have hhT : h ≤ T := by
    have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc h = 1 * h := (one_mul h).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right h1n hh.le
      _ ≤ T := hn1
  have hT : 0 ≤ T := hh.le.trans hhT
  have htn : gridTime h n ∈ Set.Icc 0 T := by
    rw [gridTime_apply]
    refine ⟨mul_nonneg (Nat.cast_nonneg n) hh.le, ?_⟩
    calc (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := by gcongr; exact_mod_cast Nat.le_succ n
      _ ≤ T := hn1
  have htn1 : gridTime h (n + 1) ∈ Set.Icc 0 T := by
    rw [gridTime_apply]
    exact ⟨mul_nonneg (Nat.cast_nonneg (n + 1)) hh.le, hn1⟩
  have htn_le : gridTime h n ≤ gridTime h (n + 1) := by
    rw [gridTime_apply, gridTime_apply]
    gcongr
    exact_mod_cast Nat.le_succ n
  have hdiff : gridTime h (n + 1) - gridTime h n = h := by
    rw [gridTime_apply, gridTime_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hdelay_bound : ∀ j ≤ n, |pcDelay f q h (x 0) j - x (q * gridTime h j)| ≤
      E + (1 / 4) * M₂ * h ^ 2 := by
    intro j hj
    have hjT : (j : ℝ) * h ≤ T := by
      calc (j : ℝ) * h ≤ (n : ℝ) * h := by gcongr
        _ ≤ T := htn.2
    have h_interp := delayInterp_error_le hq0 hq1 hh hM₂ hjT hsol hx'_lip
    rw [pcDelay_eq_delayInterp hq0.le hq1]
    have h_diff_interp :
        |delayInterp q (pcSol f q h (x 0)) j - delayInterp q (fun i ↦ x (gridTime h i)) j| ≤
          E := by
      cases j with
      | zero =>
        simp only [delayInterp_zero, pcSol_zero, gridTime_apply, Nat.cast_zero, zero_mul,
          sub_self, abs_zero]
        exact hE0
      | succ m =>
        rw [delayInterp_succ, delayInterp_succ]
        have hidx_le : delayIndex q (m + 1) + 1 ≤ m + 1 :=
          delayIndex_succ_le hq0.le hq1 (Nat.succ_pos m)
        have h0 : |pcSol f q h (x 0) (delayIndex q (m + 1)) -
            x (gridTime h (delayIndex q (m + 1)))| ≤ E :=
          hE _ (le_trans (Nat.le_of_succ_le hidx_le) hj)
        have h1 : |pcSol f q h (x 0) (delayIndex q (m + 1) + 1) -
            x (gridTime h (delayIndex q (m + 1) + 1))| ≤ E :=
          hE _ (le_trans hidx_le hj)
        have hcomb :
            ((1 - delayFrac q (m + 1)) * pcSol f q h (x 0) (delayIndex q (m + 1)) +
                delayFrac q (m + 1) * pcSol f q h (x 0) (delayIndex q (m + 1) + 1)) -
              ((1 - delayFrac q (m + 1)) * x (gridTime h (delayIndex q (m + 1))) +
                delayFrac q (m + 1) * x (gridTime h (delayIndex q (m + 1) + 1))) =
              (1 - delayFrac q (m + 1)) *
                  (pcSol f q h (x 0) (delayIndex q (m + 1)) -
                    x (gridTime h (delayIndex q (m + 1)))) +
                delayFrac q (m + 1) *
                  (pcSol f q h (x 0) (delayIndex q (m + 1) + 1) -
                    x (gridTime h (delayIndex q (m + 1) + 1))) := by ring
        rw [hcomb]
        exact convex_combo_sub_le_same (delayFrac_nonneg hq0.le (m + 1))
          (delayFrac_lt_one hq0.le (m + 1)).le h0 h1
    calc |delayInterp q (pcSol f q h (x 0)) j - x (q * gridTime h j)|
        = |(delayInterp q (pcSol f q h (x 0)) j -
              delayInterp q (fun i ↦ x (gridTime h i)) j) +
            (delayInterp q (fun i ↦ x (gridTime h i)) j - x (q * gridTime h j))| := by
          congr 1; ring
      _ ≤ |delayInterp q (pcSol f q h (x 0)) j - delayInterp q (fun i ↦ x (gridTime h i)) j| +
            |delayInterp q (fun i ↦ x (gridTime h i)) j - x (q * gridTime h j)| := abs_add_le _ _
      _ ≤ E + (1 / 4) * M₂ * h ^ 2 := add_le_add h_diff_interp h_interp
  have hpred_bound : |pcPred f q h (x 0) n - x (gridTime h (n + 1))| ≤
      (1 + 2 * L * h) * E + M₂ * (1 + (1 / 4) * L * T) * h ^ 2 := by
    have heul := euler_step_error_le hM₂ htn htn1 htn_le hsol hx'_lip
    rw [hdiff] at heul
    have hf_diff :
        |f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) - x' (gridTime h n)| ≤
          L * (2 * E + (1 / 4) * M₂ * h ^ 2) := by
      calc |f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) -
              f (gridTime h n) (x (gridTime h n)) (x (q * gridTime h n))|
          ≤ L * (|pcSol f q h (x 0) n - x (gridTime h n)| +
              |pcDelay f q h (x 0) n - x (q * gridTime h n)|) :=
            hf_lip (gridTime h n) htn _ _ _ _
        _ ≤ L * (E + (E + (1 / 4) * M₂ * h ^ 2)) := by
            gcongr
            · exact hE n le_rfl
            · exact hdelay_bound n le_rfl
        _ = L * (2 * E + (1 / 4) * M₂ * h ^ 2) := by ring
    have hsplit : pcPred f q h (x 0) n - x (gridTime h (n + 1)) =
        (pcSol f q h (x 0) n - x (gridTime h n)) +
          h * (f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) - x' (gridTime h n)) -
          (x (gridTime h (n + 1)) - x (gridTime h n) - h * x' (gridTime h n)) := by
      rw [pcPred_eq]
      ring
    calc |pcPred f q h (x 0) n - x (gridTime h (n + 1))|
        ≤ |pcSol f q h (x 0) n - x (gridTime h n)| +
            |h * (f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) -
              x' (gridTime h n))| +
            |x (gridTime h (n + 1)) - x (gridTime h n) - h * x' (gridTime h n)| := by
          rw [hsplit]
          exact abs_add_sub_le _ _ _
      _ = |pcSol f q h (x 0) n - x (gridTime h n)| +
            h * |f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) -
              x' (gridTime h n)| +
            |x (gridTime h (n + 1)) - x (gridTime h n) - h * x' (gridTime h n)| := by
          rw [abs_mul, abs_of_pos hh]
      _ ≤ E + h * (L * (2 * E + (1 / 4) * M₂ * h ^ 2)) + M₂ * h ^ 2 := by
          gcongr
          exact hE n le_rfl
      _ = (1 + 2 * L * h) * E + (M₂ + (1 / 4) * L * M₂ * h) * h ^ 2 := by ring
      _ ≤ (1 + 2 * L * h) * E + M₂ * (1 + (1 / 4) * L * T) * h ^ 2 := by
          have hrem : (M₂ + (1 / 4) * L * M₂ * h) * h ^ 2 ≤
              M₂ * (1 + (1 / 4) * L * T) * h ^ 2 := by
            have hh_bound : (1 / 4) * L * M₂ * h ≤ (1 / 4) * L * M₂ * T := by gcongr
            nlinarith [sq_nonneg h]
          linarith
  have hmup_bound :
      ∀ (mup : ℝ),
        (delayIndex q (n + 1) + 1 ≤ n → mup = pcDelay f q h (x 0) (n + 1)) →
        (¬ delayIndex q (n + 1) + 1 ≤ n → mup = pcDelayPred f q h (x 0) n) →
        |mup - x (q * gridTime h (n + 1))| ≤
          (1 + 2 * L * h) * E + M₂ * (5 / 4 + (1 / 4) * L * T) * h ^ 2 := by
    intro mup hmup_gt hmup_le
    have h_interp := delayInterp_error_le hq0 hq1 hh hM₂ hn1 hsol hx'_lip
    have hδ0 : 0 ≤ delayFrac q (n + 1) := delayFrac_nonneg hq0.le _
    have hδ1 : delayFrac q (n + 1) ≤ 1 := (delayFrac_lt_one hq0.le _).le
    by_cases hidx : delayIndex q (n + 1) + 1 ≤ n
    · have hmup_eq : mup = delayInterp q (pcSol f q h (x 0)) (n + 1) := by
        rw [hmup_gt hidx, pcDelay_eq_delayInterp hq0.le hq1]
      have h_diff :
          |mup - delayInterp q (fun i ↦ x (gridTime h i)) (n + 1)| ≤ E := by
        rw [hmup_eq, delayInterp_succ, delayInterp_succ]
        have h0 : |pcSol f q h (x 0) (delayIndex q (n + 1)) -
            x (gridTime h (delayIndex q (n + 1)))| ≤ E :=
          hE _ (Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.le_of_succ_le hidx)))
        have h1 : |pcSol f q h (x 0) (delayIndex q (n + 1) + 1) -
            x (gridTime h (delayIndex q (n + 1) + 1))| ≤ E :=
          hE _ hidx
        have hcomb :
            ((1 - delayFrac q (n + 1)) * pcSol f q h (x 0) (delayIndex q (n + 1)) +
                delayFrac q (n + 1) * pcSol f q h (x 0) (delayIndex q (n + 1) + 1)) -
              ((1 - delayFrac q (n + 1)) * x (gridTime h (delayIndex q (n + 1))) +
                delayFrac q (n + 1) * x (gridTime h (delayIndex q (n + 1) + 1))) =
              (1 - delayFrac q (n + 1)) *
                  (pcSol f q h (x 0) (delayIndex q (n + 1)) -
                    x (gridTime h (delayIndex q (n + 1)))) +
                delayFrac q (n + 1) *
                  (pcSol f q h (x 0) (delayIndex q (n + 1) + 1) -
                    x (gridTime h (delayIndex q (n + 1) + 1))) := by ring
        rw [hcomb]
        exact convex_combo_sub_le_same hδ0 hδ1 h0 h1
      have hE_grow : E ≤ (1 + 2 * L * h) * E := by
        nlinarith [mul_nonneg (mul_nonneg hL hh.le) hE0]
      have hM_grow : (1 / 4) * M₂ * h ^ 2 ≤ M₂ * (5 / 4 + (1 / 4) * L * T) * h ^ 2 := by
        have hLT : 0 ≤ L * T := mul_nonneg hL hT
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg h)
      calc |mup - x (q * gridTime h (n + 1))|
          ≤ |mup - delayInterp q (fun i ↦ x (gridTime h i)) (n + 1)| +
              |delayInterp q (fun i ↦ x (gridTime h i)) (n + 1) - x (q * gridTime h (n + 1))| := by
            calc |mup - x (q * gridTime h (n + 1))|
                = |(mup - delayInterp q (fun i ↦ x (gridTime h i)) (n + 1)) +
                    (delayInterp q (fun i ↦ x (gridTime h i)) (n + 1) -
                      x (q * gridTime h (n + 1)))| := by congr 1; ring
              _ ≤ _ := abs_add_le _ _
        _ ≤ E + (1 / 4) * M₂ * h ^ 2 := add_le_add h_diff h_interp
        _ ≤ (1 + 2 * L * h) * E + M₂ * (5 / 4 + (1 / 4) * L * T) * h ^ 2 := by
            linarith [hE_grow, hM_grow]
    · have hidx_eq : delayIndex q (n + 1) = n := by
        have hle := delayIndex_succ_le hq0.le hq1 (Nat.pos_of_ne_zero (Nat.add_one_ne_zero n))
        omega
      have hmup_eq : mup = pcDelayPred f q h (x 0) n := hmup_le hidx
      have h_diff :
          |mup - delayInterp q (fun i ↦ x (gridTime h i)) (n + 1)| ≤
            (1 + 2 * L * h) * E + M₂ * (1 + (1 / 4) * L * T) * h ^ 2 := by
        rw [hmup_eq, pcDelayPred_eq, delayInterp_succ, hidx_eq]
        have hcomb :
            ((1 - delayFrac q (n + 1)) * pcSol f q h (x 0) n +
                delayFrac q (n + 1) * pcPred f q h (x 0) n) -
              ((1 - delayFrac q (n + 1)) * x (gridTime h n) +
                delayFrac q (n + 1) * x (gridTime h (n + 1))) =
              (1 - delayFrac q (n + 1)) * (pcSol f q h (x 0) n - x (gridTime h n)) +
                delayFrac q (n + 1) * (pcPred f q h (x 0) n - x (gridTime h (n + 1))) := by
          ring
        have h0 : |pcSol f q h (x 0) n - x (gridTime h n)| ≤ E := hE n le_rfl
        have h0_grow : E ≤ (1 + 2 * L * h) * E + M₂ * (1 + (1 / 4) * L * T) * h ^ 2 := by
          have h1 : 0 ≤ 2 * L * h * E := mul_nonneg (mul_nonneg (by positivity) hh.le) hE0
          have h2 : 0 ≤ M₂ * (1 + (1 / 4) * L * T) * h ^ 2 :=
            mul_nonneg (mul_nonneg hM₂ (by nlinarith [mul_nonneg hL hT])) (sq_nonneg h)
          linarith
        rw [hcomb]
        exact convex_combo_sub_le_same hδ0 hδ1 (h0.trans h0_grow) hpred_bound
      calc |mup - x (q * gridTime h (n + 1))|
          ≤ |mup - delayInterp q (fun i ↦ x (gridTime h i)) (n + 1)| +
              |delayInterp q (fun i ↦ x (gridTime h i)) (n + 1) - x (q * gridTime h (n + 1))| := by
            calc |mup - x (q * gridTime h (n + 1))|
                = |(mup - delayInterp q (fun i ↦ x (gridTime h i)) (n + 1)) +
                    (delayInterp q (fun i ↦ x (gridTime h i)) (n + 1) -
                      x (q * gridTime h (n + 1)))| := by congr 1; ring
              _ ≤ _ := abs_add_le _ _
        _ ≤ ((1 + 2 * L * h) * E + M₂ * (1 + (1 / 4) * L * T) * h ^ 2) +
              (1 / 4) * M₂ * h ^ 2 := add_le_add h_diff h_interp
        _ = (1 + 2 * L * h) * E + M₂ * (5 / 4 + (1 / 4) * L * T) * h ^ 2 := by ring
  let mup :=
    if delayIndex q (n + 1) + 1 ≤ n then pcDelay f q h (x 0) (n + 1)
    else pcDelayPred f q h (x 0) n
  have hpc_eq : pcSol f q h (x 0) (n + 1) =
      pcSol f q h (x 0) n +
        (h / 2) *
          (f (gridTime h (n + 1)) (pcPred f q h (x 0) n) mup +
            f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n)) := by
    dsimp only [mup]
    split_ifs with hidx
    · exact pcSol_succ_of_idx_le f q h (x 0) hidx
    · exact pcSol_succ_of_not_idx_le f q h (x 0) hidx
  have hmup : |mup - x (q * gridTime h (n + 1))| ≤
      (1 + 2 * L * h) * E + M₂ * (5 / 4 + (1 / 4) * L * T) * h ^ 2 := by
    apply hmup_bound
    · intro hidx; dsimp only [mup]; split_ifs; rfl
    · intro hidx; dsimp only [mup]; split_ifs; rfl
  have hf_n :
      |f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) - x' (gridTime h n)| ≤
        L * (2 * E + (1 / 4) * M₂ * h ^ 2) := by
    calc |f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) -
            f (gridTime h n) (x (gridTime h n)) (x (q * gridTime h n))|
        ≤ L * (|pcSol f q h (x 0) n - x (gridTime h n)| +
            |pcDelay f q h (x 0) n - x (q * gridTime h n)|) :=
          hf_lip (gridTime h n) htn _ _ _ _
      _ ≤ L * (E + (E + (1 / 4) * M₂ * h ^ 2)) := by
          gcongr
          · exact hE n le_rfl
          · exact hdelay_bound n le_rfl
      _ = L * (2 * E + (1 / 4) * M₂ * h ^ 2) := by ring
  have hf_n1 :
      |f (gridTime h (n + 1)) (pcPred f q h (x 0) n) mup - x' (gridTime h (n + 1))| ≤
        L * (2 * (1 + 2 * L * h) * E + M₂ * (9 / 4 + (1 / 2) * L * T) * h ^ 2) := by
    calc |f (gridTime h (n + 1)) (pcPred f q h (x 0) n) mup -
            f (gridTime h (n + 1)) (x (gridTime h (n + 1))) (x (q * gridTime h (n + 1)))|
        ≤ L * (|pcPred f q h (x 0) n - x (gridTime h (n + 1))| +
            |mup - x (q * gridTime h (n + 1))|) :=
          hf_lip (gridTime h (n + 1)) htn1 _ _ _ _
      _ ≤ L * (((1 + 2 * L * h) * E + M₂ * (1 + (1 / 4) * L * T) * h ^ 2) +
            ((1 + 2 * L * h) * E + M₂ * (5 / 4 + (1 / 4) * L * T) * h ^ 2)) := by gcongr
      _ = L * (2 * (1 + 2 * L * h) * E + M₂ * (9 / 4 + (1 / 2) * L * T) * h ^ 2) := by ring
  have htrap := trapezoidal_step_error_le htn htn1 htn_le hsol hx'_lip
  rw [hdiff] at htrap
  have hsplit : pcSol f q h (x 0) (n + 1) - x (gridTime h (n + 1)) =
      (pcSol f q h (x 0) n - x (gridTime h n)) +
        (h / 2) *
          ((f (gridTime h (n + 1)) (pcPred f q h (x 0) n) mup - x' (gridTime h (n + 1))) +
            (f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) - x' (gridTime h n))) -
        (x (gridTime h (n + 1)) - x (gridTime h n) -
          (h / 2) * (x' (gridTime h (n + 1)) + x' (gridTime h n))) := by
    rw [hpc_eq]
    ring
  have h_abs_split :
      |pcSol f q h (x 0) (n + 1) - x (gridTime h (n + 1))| ≤
        E +
          (h / 2) *
            (L * (2 * (1 + 2 * L * h) * E + M₂ * (9 / 4 + (1 / 2) * L * T) * h ^ 2) +
              L * (2 * E + (1 / 4) * M₂ * h ^ 2)) +
          (1 / 2) * M₂ * h ^ 2 := by
    have h1 : |pcSol f q h (x 0) n - x (gridTime h n)| ≤ E := hE n le_rfl
    have h2 :
        |(h / 2) *
          ((f (gridTime h (n + 1)) (pcPred f q h (x 0) n) mup - x' (gridTime h (n + 1))) +
            (f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) - x' (gridTime h n)))| ≤
          (h / 2) *
            (L * (2 * (1 + 2 * L * h) * E + M₂ * (9 / 4 + (1 / 2) * L * T) * h ^ 2) +
              L * (2 * E + (1 / 4) * M₂ * h ^ 2)) := by
      rw [abs_mul, abs_of_pos (half_pos hh)]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add hf_n1 hf_n)
    calc |pcSol f q h (x 0) (n + 1) - x (gridTime h (n + 1))|
        ≤ |pcSol f q h (x 0) n - x (gridTime h n)| +
            |(h / 2) *
              ((f (gridTime h (n + 1)) (pcPred f q h (x 0) n) mup - x' (gridTime h (n + 1))) +
                (f (gridTime h n) (pcSol f q h (x 0) n) (pcDelay f q h (x 0) n) -
                  x' (gridTime h n)))| +
            |x (gridTime h (n + 1)) - x (gridTime h n) -
              (h / 2) * (x' (gridTime h (n + 1)) + x' (gridTime h n))| := by
          rw [hsplit]
          exact abs_add_sub_le _ _ _
      _ ≤ _ := add_le_add (add_le_add h1 h2) htrap
  have h_coeff_E : (1 + (2 * L + 2 * L ^ 2 * h) * h) * E ≤
      (1 + (2 * L * (1 + L * T) + 1) * h) * E := by
    have hL2 : 2 * L + 2 * L ^ 2 * h ≤ 2 * L * (1 + L * T) + 1 := by
      have hhL2 : L ^ 2 * h ≤ L ^ 2 * T := mul_le_mul_of_nonneg_left hhT (sq_nonneg L)
      linarith
    gcongr
  have h_coeff_h2 :
      (1 / 2 + (5 / 4) * L * h + (1 / 4) * L ^ 2 * T * h) * M₂ * h ^ 2 ≤
        M₂ * (1 + L * T) ^ 2 * h ^ 2 := by
    have hLT : L * T ≥ 0 := mul_nonneg hL hT
    have h1 : (5 / 4) * L * h ≤ (5 / 4) * L * T := by gcongr
    have h2 : (1 / 4) * L ^ 2 * T * h ≤ (1 / 4) * L ^ 2 * T * T :=
      mul_le_mul_of_nonneg_left hhT (by positivity)
    have h3 : (1 / 2 : ℝ) + (5 / 4) * L * T + (1 / 4) * (L * T) ^ 2 ≤ (1 + L * T) ^ 2 := by
      nlinarith
    have h4 : (1 / 2 : ℝ) + (5 / 4) * L * h + (1 / 4) * L ^ 2 * T * h ≤ (1 + L * T) ^ 2 := by
      linarith [h1, h2, h3]
    calc (1 / 2 + (5 / 4) * L * h + (1 / 4) * L ^ 2 * T * h) * M₂ * h ^ 2
        ≤ (1 + L * T) ^ 2 * M₂ * h ^ 2 := by gcongr
      _ = M₂ * (1 + L * T) ^ 2 * h ^ 2 := by ring
  have h_alg :
      E +
          (h / 2) *
            (L * (2 * (1 + 2 * L * h) * E + M₂ * (9 / 4 + (1 / 2) * L * T) * h ^ 2) +
              L * (2 * E + (1 / 4) * M₂ * h ^ 2)) +
          (1 / 2) * M₂ * h ^ 2 =
        (1 + (2 * L + 2 * L ^ 2 * h) * h) * E +
          (1 / 2 + (5 / 4) * L * h + (1 / 4) * L ^ 2 * T * h) * M₂ * h ^ 2 := by
    ring
  linarith [h_abs_split, h_alg, h_coeff_E, h_coeff_h2]

/-- Discrete Grönwall global error bound in power form `((1 + c * h)^n - 1) * h`. -/
theorem pcSol_error_pow_le {f : ℝ → ℝ → ℝ → ℝ} {q h T L M₂ : ℝ} {x : ℝ → ℝ} {n : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hh : 0 < h) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂)
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ v₁ v₂,
      |f t u₁ v₁ - f t u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|))
    (hsol : IsGeneralPantographSolOn f q T x)
    (hx'_lip : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T,
      |f u (x u) (x (q * u)) - f v (x v) (x (q * v))| ≤ M₂ * |u - v|)
    (hn : (n : ℝ) * h ≤ T) :
    |pcSol f q h (x 0) n - x (gridTime h n)| ≤
      (M₂ * (1 + L * T) ^ 2 / (2 * L * (1 + L * T) + 1)) *
        ((1 + (2 * L * (1 + L * T) + 1) * h) ^ n - 1) * h := by
  have hT : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg n) hh.le) hn
  let c := 2 * L * (1 + L * T) + 1
  let K := M₂ * (1 + L * T) ^ 2
  have hc : 0 < c := by
    dsimp [c]
    have hLT : 0 ≤ L * T := mul_nonneg hL hT
    nlinarith
  have hK : 0 ≤ K := mul_nonneg hM₂ (sq_nonneg _)
  let e : ℕ → ℝ := fun j ↦ |pcSol f q h (x 0) j - x (gridTime h j)|
  have he0 : e 0 = 0 := by simp [e, pcSol_zero, gridTime_apply]
  have hstep : ∀ k < n, ∀ E : ℝ, 0 ≤ E → (∀ j ≤ k, e j ≤ E) →
      e (k + 1) ≤ (1 + c * h) * E + K * h ^ 2 := by
    intro k hk E hE0 hE
    have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ T := by
      calc ((k + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h := by
            gcongr; exact_mod_cast hk
        _ ≤ T := hn
    exact pcSol_one_step_error hq0 hq1 hh hL hM₂ hf_lip hsol hx'_lip hk1 hE0 hE
  exact discrete_gronwall_max_bound hc hK hh.le he0 hstep n le_rfl

/-- Explicit `O(h)` global error bound for the predictor-corrector solution `pcSol` when `x'` is
`M₂`-Lipschitz on `[0, T]` and `f` is `L`-Lipschitz in `(u, v)`. -/
theorem pcSol_error_le {f : ℝ → ℝ → ℝ → ℝ} {q h T L M₂ : ℝ} {x : ℝ → ℝ} {n : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hh : 0 < h) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂)
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ v₁ v₂,
      |f t u₁ v₁ - f t u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|))
    (hsol : IsGeneralPantographSolOn f q T x)
    (hx'_lip : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T,
      |f u (x u) (x (q * u)) - f v (x v) (x (q * v))| ≤ M₂ * |u - v|)
    (hn : (n : ℝ) * h ≤ T) :
    |pcSol f q h (x 0) n - x (gridTime h n)| ≤
      (M₂ * (1 + L * T) ^ 2 / (2 * L * (1 + L * T) + 1)) *
        Real.exp ((2 * L * (1 + L * T) + 1) * T) * h := by
  have hT : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg n) hh.le) hn
  let c := 2 * L * (1 + L * T) + 1
  have hc : 0 < c := by
    dsimp [c]
    have hLT : 0 ≤ L * T := mul_nonneg hL hT
    nlinarith
  have hpow : (1 + c * h) ^ n - 1 ≤ Real.exp (c * T) := by
    have h1ch_nonneg : 0 ≤ 1 + c * h := add_nonneg zero_le_one (mul_nonneg hc.le hh.le)
    have hexp_step : 1 + c * h ≤ Real.exp (c * h) := by
      linarith [Real.add_one_le_exp (c * h)]
    have hpow_exp : (1 + c * h) ^ n ≤ Real.exp (c * T) := by
      calc (1 + c * h) ^ n ≤ Real.exp (c * h) ^ n := pow_le_pow_left₀ h1ch_nonneg hexp_step n
        _ = Real.exp ((n : ℝ) * (c * h)) := (Real.exp_nat_mul (c * h) n).symm
        _ = Real.exp (c * ((n : ℝ) * h)) := by ring_nf
        _ ≤ Real.exp (c * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hn hc.le)
    linarith
  have hpref_nonneg : 0 ≤ M₂ * (1 + L * T) ^ 2 / c :=
    div_nonneg (mul_nonneg hM₂ (sq_nonneg _)) hc.le
  calc |pcSol f q h (x 0) n - x (gridTime h n)|
      ≤ (M₂ * (1 + L * T) ^ 2 / c) * ((1 + c * h) ^ n - 1) * h :=
        pcSol_error_pow_le hq0 hq1 hh hL hM₂ hf_lip hsol hx'_lip hn
    _ ≤ (M₂ * (1 + L * T) ^ 2 / c) * Real.exp (c * T) * h := by
        gcongr

/-- Uniform `O(h)` convergence theorem for `\label{1}`: whenever `0 < q < 1`, `0 ≤ T`,
`f` is `L`-Lipschitz in `(u, v)` and `L_t`-Lipschitz in `t`, and `x` is a solution on `[0, T]`,
there exists a uniform constant `C ≥ 0` (independent of `h` and `n`) such that
`|pcSol f q h (x 0) n - x (gridTime h n)| ≤ C * h` for all `h > 0` and `(n : ℝ) * h ≤ T`. -/
theorem pcSol_converges_of_lipschitz {f : ℝ → ℝ → ℝ → ℝ} {q T L L_t : ℝ} {x : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 ≤ T) (hL : 0 ≤ L) (hLt : 0 ≤ L_t)
    (hf_uv : ∀ t ∈ Set.Icc 0 T, ∀ u₁ u₂ v₁ v₂,
      |f t u₁ v₁ - f t u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|))
    (hf_t : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, ∀ u v,
      |f t₁ u v - f t₂ u v| ≤ L_t * |t₁ - t₂|)
    (hsol : IsGeneralPantographSolOn f q T x) :
    ∃ C ≥ 0, ∀ {h : ℝ}, 0 < h → ∀ n : ℕ, (n : ℝ) * h ≤ T →
      |pcSol f q h (x 0) n - x (gridTime h n)| ≤ C * h := by
  let x' : ℝ → ℝ := fun t ↦ f t (x t) (x (q * t))
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦ (hsol t ht).continuousWithinAt
  have hqt_mem : ∀ t ∈ Set.Icc 0 T, q * t ∈ Set.Icc 0 T := fun t ht ↦
    ⟨mul_nonneg hq0.le ht.1,
      (mul_le_of_le_one_left ht.1 hq1.le).trans ht.2⟩
  have hqt_cont : ContinuousOn (fun t ↦ x (q * t)) (Set.Icc 0 T) :=
    hx_cont.comp (continuous_const.mul continuous_id).continuousOn hqt_mem
  have hx'_cont : ContinuousOn (fun t ↦ |x' t|) (Set.Icc 0 T) := by
    refine ContinuousOn.abs ?_
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hx_t := (Metric.continuousWithinAt_iff.1 (hx_cont t ht))
    have hqt_t := (Metric.continuousWithinAt_iff.1 (hqt_cont t ht))
    set δ₀ := ε / (3 * (L_t + 1))
    set δ₁ := ε / (3 * (L + 1))
    obtain ⟨d₁, hd₁_pos, hd₁⟩ := hx_t δ₁ (by positivity)
    obtain ⟨d₂, hd₂_pos, hd₂⟩ := hqt_t δ₁ (by positivity)
    refine ⟨min δ₀ (min d₁ d₂), lt_min (by positivity) (lt_min hd₁_pos hd₂_pos), ?_⟩
    intro s hs hdist
    rw [Real.dist_eq] at hdist ⊢
    have hst : |s - t| < δ₀ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hxs : |x s - x t| < δ₁ := by
      simpa [Real.dist_eq] using hd₁ hs (lt_of_lt_of_le hdist
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hqts : |x (q * s) - x (q * t)| < δ₁ := by
      simpa [Real.dist_eq] using hd₂ hs (lt_of_lt_of_le hdist
        ((min_le_right _ _).trans (min_le_right _ _)))
    have hsplit : |x' s - x' t| ≤
        |f s (x s) (x (q * s)) - f s (x t) (x (q * t))| +
          |f s (x t) (x (q * t)) - f t (x t) (x (q * t))| := by
      calc |x' s - x' t|
          = |(f s (x s) (x (q * s)) - f s (x t) (x (q * t))) +
              (f s (x t) (x (q * t)) - f t (x t) (x (q * t)))| := by
            simp only [x']; ring_nf
        _ ≤ _ := abs_add_le _ _
    have huv := hf_uv s hs (x s) (x t) (x (q * s)) (x (q * t))
    have ht_b := hf_t s hs t ht (x t) (x (q * t))
    have h1 : L * (|x s - x t| + |x (q * s) - x (q * t)|) < 2 * (ε / 3) := by
      have hL_le : L * (|x s - x t| + |x (q * s) - x (q * t)|) ≤ L * (2 * δ₁) := by
        calc L * (|x s - x t| + |x (q * s) - x (q * t)|)
            ≤ L * (δ₁ + δ₁) := by gcongr
          _ = L * (2 * δ₁) := by ring
      have hL_lt : L * (2 * δ₁) < 2 * (ε / 3) := by
        have hpos : 0 < L + 1 := by linarith
        calc L * (2 * δ₁) = 2 * (L / (L + 1)) * (ε / 3) := by
              simp only [δ₁]; field_simp
          _ < 2 * 1 * (ε / 3) := by
              gcongr
              rw [div_lt_one hpos]
              linarith
          _ = 2 * (ε / 3) := by ring
      exact lt_of_le_of_lt hL_le hL_lt
    have h2 : L_t * |s - t| < ε / 3 := by
      have hLt_le : L_t * |s - t| ≤ L_t * δ₀ := by gcongr
      have hLt_lt : L_t * δ₀ < ε / 3 := by
        have hpos : 0 < L_t + 1 := by linarith
        calc L_t * δ₀ = (L_t / (L_t + 1)) * (ε / 3) := by
              simp only [δ₀]; field_simp
          _ < 1 * (ε / 3) := by
              gcongr
              rw [div_lt_one hpos]
              linarith
          _ = ε / 3 := one_mul _
      exact lt_of_le_of_lt hLt_le hLt_lt
    linarith [hsplit, huv, ht_b]
  obtain ⟨M₁_raw, hM₁_raw⟩ := isCompact_Icc.bddAbove_image hx'_cont
  let M₁ := max M₁_raw 0
  have hM₁_nonneg : 0 ≤ M₁ := le_max_right _ _
  have hM₁_bound : ∀ t ∈ Set.Icc 0 T, |x' t| ≤ M₁ := fun t ht ↦
    (hM₁_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hx_lip : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T, |x u - x v| ≤ M₁ * |u - v| := by
    intro u hu v hv
    have hmv := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hsol
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hM₁_bound s hs) hv hu
    simpa [Real.norm_eq_abs] using hmv
  let M₂ := L_t + L * M₁ * (1 + q)
  have hM₂_nonneg : 0 ≤ M₂ := by positivity
  have hx'_lip : ∀ u ∈ Set.Icc 0 T, ∀ v ∈ Set.Icc 0 T, |x' u - x' v| ≤ M₂ * |u - v| := by
    intro u hu v hv
    have hsplit : |x' u - x' v| ≤
        |f u (x u) (x (q * u)) - f v (x u) (x (q * u))| +
          |f v (x u) (x (q * u)) - f v (x v) (x (q * v))| := by
      calc |x' u - x' v|
          = |(f u (x u) (x (q * u)) - f v (x u) (x (q * u))) +
              (f v (x u) (x (q * u)) - f v (x v) (x (q * v)))| := by
            simp only [x']; ring_nf
        _ ≤ _ := abs_add_le _ _
    have ht_b := hf_t u hu v hv (x u) (x (q * u))
    have huv_b := hf_uv v hv (x u) (x v) (x (q * u)) (x (q * v))
    have hx_uv : |x u - x v| ≤ M₁ * |u - v| := hx_lip u hu v hv
    have hxq_uv : |x (q * u) - x (q * v)| ≤ M₁ * (q * |u - v|) := by
      calc |x (q * u) - x (q * v)| ≤ M₁ * |q * u - q * v| :=
            hx_lip (q * u) (hqt_mem u hu) (q * v) (hqt_mem v hv)
        _ = M₁ * (q * |u - v|) := by
            rw [← mul_sub, abs_mul, abs_of_pos hq0]
    calc |x' u - x' v|
        ≤ L_t * |u - v| + L * (|x u - x v| + |x (q * u) - x (q * v)|) :=
          hsplit.trans (add_le_add ht_b huv_b)
      _ ≤ L_t * |u - v| + L * (M₁ * |u - v| + M₁ * (q * |u - v|)) := by gcongr
      _ = M₂ * |u - v| := by simp only [M₂]; ring
  let C := (M₂ * (1 + L * T) ^ 2 / (2 * L * (1 + L * T) + 1)) *
    Real.exp ((2 * L * (1 + L * T) + 1) * T)
  have hC_nonneg : 0 ≤ C := by
    have hc : 0 < 2 * L * (1 + L * T) + 1 := by
      have hLT : 0 ≤ L * T := mul_nonneg hL hT
      nlinarith
    exact mul_nonneg (div_nonneg (mul_nonneg hM₂_nonneg (sq_nonneg _)) hc.le)
      (Real.exp_nonneg _)
  refine ⟨C, hC_nonneg, fun {h} hh n hn ↦ ?_⟩
  exact pcSol_error_le hq0 hq1 hh hL hM₂_nonneg hf_uv hsol hx'_lip hn

end Pantograph
