module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Maclaurin Coefficients on `TauCeti.taylorSeries`

This module wraps `TauCeti.taylorSeries φ 0` into a canonical `taylorCoeff φ k` API for the
Maclaurin series expansions used throughout the formalization of `arXiv:2610.04873v1`.

## Main declarations

* `Papers.«arxiv-2610.04873».taylorCoeff`: the `k`-th Maclaurin coefficient at `0`.
* `Papers.«arxiv-2610.04873».taylorCoeff_add`, `taylorCoeff_sub`, `taylorCoeff_smul`,
  `taylorCoeff_mul`, `taylorCoeff_pow`, `taylorCoeff_dslope`, `taylorCoeff_comp_neg`.
* `Papers.«arxiv-2610.04873».hasFPowerSeriesOnBall_hasSum_taylorCoeff`,
  `Papers.«arxiv-2610.04873».analyticAt_hasSum_taylorCoeff`,
  `Papers.«arxiv-2610.04873».coeff_norm_eq_formalMultilinearSeries_norm`.

## Source correspondence

* `root.tex`, Section 2 (`\label{sec:problem}`):
  Maclaurin series notation `\eqref{eqn:taylorAssumption}` and `\eqref{costfunction.expansion}`.

## Formalization notes

None.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2610_04873

section TaylorCoeff

/-- The `k`-th Maclaurin coefficient of `φ : ℝ → ℝ` at the origin, defined canonically via
`TauCeti.taylorSeries φ 0`. -/
noncomputable def taylorCoeff (φ : ℝ → ℝ) (k : ℕ) : ℝ :=
  PowerSeries.coeff k (TauCeti.taylorSeries φ 0)

theorem taylorCoeff_def (φ : ℝ → ℝ) (k : ℕ) :
    taylorCoeff φ k = PowerSeries.coeff k (TauCeti.taylorSeries φ 0) :=
  (rfl)

@[simp]
theorem taylorCoeff_zero (φ : ℝ → ℝ) : taylorCoeff φ 0 = φ 0 := by
  simp [taylorCoeff_def]

@[simp]
theorem taylorCoeff_one (φ : ℝ → ℝ) : taylorCoeff φ 1 = deriv φ 0 := by
  simp [taylorCoeff_def, dslope_same]

@[simp]
theorem taylorCoeff_const (c : ℝ) (k : ℕ) :
    taylorCoeff (fun _ ↦ c) k = if k = 0 then c else 0 := by
  simp [taylorCoeff_def, PowerSeries.coeff_C]

theorem taylorCoeff_congr {φ ψ : ℝ → ℝ} (h : φ =ᶠ[𝓝 0] ψ) (k : ℕ) :
    taylorCoeff φ k = taylorCoeff ψ k := by
  simp [taylorCoeff_def, TauCeti.taylorSeries_congr h]

theorem taylorCoeff_add {φ ψ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (hψ : AnalyticAt ℝ ψ 0)
    (k : ℕ) :
    taylorCoeff (fun x ↦ φ x + ψ x) k = taylorCoeff φ k + taylorCoeff ψ k := by
  change PowerSeries.coeff k (TauCeti.taylorSeries (φ + ψ) 0) = _
  rw [TauCeti.taylorSeries_add hφ hψ, map_add]
  rfl

theorem taylorCoeff_smul {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (c : ℝ) (k : ℕ) :
    taylorCoeff (fun x ↦ c * φ x) k = c * taylorCoeff φ k := by
  change PowerSeries.coeff k (TauCeti.taylorSeries ((fun _ ↦ c) * φ) 0) = _
  rw [TauCeti.taylorSeries_mul analyticAt_const hφ, TauCeti.taylorSeries_const,
    PowerSeries.coeff_C_mul]
  rfl

theorem taylorCoeff_sub {φ ψ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (hψ : AnalyticAt ℝ ψ 0)
    (k : ℕ) :
    taylorCoeff (fun x ↦ φ x - ψ x) k = taylorCoeff φ k - taylorCoeff ψ k := by
  have heq : (fun x ↦ φ x - ψ x) = fun x ↦ φ x + (-1 : ℝ) * ψ x := by ext x; ring
  have hneg : AnalyticAt ℝ (fun x ↦ (-1 : ℝ) * ψ x) 0 := analyticAt_const.mul hψ
  rw [heq, taylorCoeff_add hφ hneg, taylorCoeff_smul hψ (-1)]
  ring

theorem taylorCoeff_mul {φ ψ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (hψ : AnalyticAt ℝ ψ 0)
    (k : ℕ) :
    taylorCoeff (fun x ↦ φ x * ψ x) k =
      ∑ j ∈ Finset.range (k + 1), taylorCoeff φ j * taylorCoeff ψ (k - j) := by
  change PowerSeries.coeff k (TauCeti.taylorSeries (φ * ψ) 0) = _
  rw [TauCeti.taylorSeries_mul hφ hψ, PowerSeries.coeff_mul]
  change ∑ p ∈ Finset.antidiagonal k, taylorCoeff φ p.1 * taylorCoeff ψ p.2 = _
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ taylorCoeff φ i * taylorCoeff ψ j) k

theorem taylorCoeff_pow {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (n k : ℕ) :
    taylorCoeff (fun x ↦ φ x ^ n) k =
      PowerSeries.coeff k (TauCeti.taylorSeries φ 0 ^ n) := by
  change PowerSeries.coeff k (TauCeti.taylorSeries (φ ^ n) 0) = _
  rw [TauCeti.taylorSeries_pow hφ n]

theorem taylorCoeff_dslope {φ : ℝ → ℝ} (k : ℕ) :
    taylorCoeff (dslope φ 0) k = taylorCoeff φ (k + 1) := by
  rw [taylorCoeff_def, taylorCoeff_def, TauCeti.coeff_taylorSeries, TauCeti.coeff_taylorSeries,
    Function.iterate_succ_apply]

private lemma dslope_comp_neg (ψ : ℝ → ℝ) :
    dslope (fun x ↦ ψ (-x)) 0 = fun x ↦ -dslope ψ 0 (-x) := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp [dslope_same, deriv_comp_neg]
  · simp [dslope_of_ne, hx, neg_ne_zero.2 hx, slope_def_field]
    ring

private lemma dslope_neg_fun (ψ : ℝ → ℝ) :
    dslope (fun x ↦ -ψ x) 0 = fun x ↦ -dslope ψ 0 x := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp [dslope_same]
  · simp [dslope_of_ne, hx, slope_def_field]
    ring

private lemma iterate_dslope_comp_neg (k : ℕ) (ψ : ℝ → ℝ) (x : ℝ) :
    (dslope · 0)^[k] (fun y ↦ ψ (-y)) x = (-1 : ℝ) ^ k * (dslope · 0)^[k] ψ (-x) := by
  induction k generalizing ψ x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dslope_comp_neg]
    have hsm : ∀ (φ : ℝ → ℝ),
        (dslope · 0)^[k] (fun y ↦ -φ y) x = -(dslope · 0)^[k] φ x := by
      clear ih ψ
      induction k generalizing x with
      | zero => intro φ; simp
      | succ m ihm =>
        intro φ
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dslope_neg_fun]
        exact ihm x (dslope φ 0)
    rw [hsm (fun y ↦ dslope ψ 0 (-y)), ih (dslope ψ 0)]
    ring

/-- Maclaurin coefficients under sign reflection: `taylorCoeff (fun x ↦ φ (-x)) k = (-1)^k *
taylorCoeff φ k`. -/
theorem taylorCoeff_comp_neg (φ : ℝ → ℝ) (k : ℕ) :
    taylorCoeff (fun x ↦ φ (-x)) k = (-1 : ℝ) ^ k * taylorCoeff φ k := by
  rw [taylorCoeff_def, taylorCoeff_def, TauCeti.coeff_taylorSeries, TauCeti.coeff_taylorSeries]
  simpa using iterate_dslope_comp_neg k φ 0

theorem taylorCoeff_eq_of_hasFPowerSeriesAt {φ : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hp : HasFPowerSeriesAt φ p 0) (k : ℕ) :
    taylorCoeff φ k = p.coeff k := by
  rw [taylorCoeff_def, hp.coeff_taylorSeries]

theorem hasFPowerSeriesOnBall_hasSum_taylorCoeff {φ : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall φ p 0 R) {x : ℝ} (hx : ‖x‖ₑ < R) :
    HasSum (fun k ↦ taylorCoeff φ k * x ^ k) (φ x) := by
  have hs := hp.hasSum (y := x) (by simpa [sub_zero] using hx)
  rw [zero_add] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [taylorCoeff_def, hp.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff,
    show (fun _ : Fin k ↦ x) = fun _ ↦ x • (1 : ℝ) by ext; simp,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
    smul_eq_mul, mul_comm]
  rfl

theorem analyticAt_hasSum_taylorCoeff {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) :
    ∃ R : ℝ≥0∞, 0 < R ∧
      ∀ x : ℝ, ‖x‖ₑ < R → HasSum (fun k ↦ taylorCoeff φ k * x ^ k) (φ x) := by
  obtain ⟨p, R, hp⟩ := hφ
  exact ⟨R, hp.r_pos, fun x hx ↦ hasFPowerSeriesOnBall_hasSum_taylorCoeff hp hx⟩

theorem coeff_norm_eq_formalMultilinearSeries_norm
    (p : FormalMultilinearSeries ℝ ℝ ℝ) (k : ℕ) :
    |p.coeff k| = ‖p k‖ := by
  apply le_antisymm
  · rw [FormalMultilinearSeries.coeff, ← Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.le_opNorm (p k) 1).trans_eq (by simp)
  · refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun m ↦ ?_
    have hm : (p k) m = (∏ i, m i) * p.coeff k := by
      conv_lhs =>
        rw [show m = fun i ↦ m i • (1 : ℝ) by ext i; simp,
          ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
      rfl
    rw [hm, Real.norm_eq_abs, abs_mul, Finset.abs_prod, mul_comm]
    simp only [Real.norm_eq_abs, le_refl]

end TaylorCoeff

end Papers.arxiv_2610_04873
