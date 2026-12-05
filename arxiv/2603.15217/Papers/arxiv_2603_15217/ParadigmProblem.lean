module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.ODE.Compartmental
import PaperLib.NumericalAnalysis.FiniteDifference.CenteredTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Section 2 (Part I): Discrete Paradigm Problem, Infinite Taylor Series & Continuum PDE

This module formalizes the first half of Section 2 ("A paradigm problem") of `arXiv:2603.15217v3`
(Agostinelli, Chambers, Byrne, and Dalwadi, 2026), analyzing a constant-coefficient discrete
advection-diffusion boundary-value ODE system on `N + 1` structured classes `0, 1, ..., N`
(`ε = N⁻¹`):

1. **Discrete paradigm advection-diffusion ODE**: the affine vector field `paradigmField` on
   `EuclideanSpace ℝ (Fin (N + 1))` with Dirichlet boundary conditions `x_0 = 0`, `x_N = 1`, its
   global Lipschitz continuity (`lipschitzWith_paradigmField`), boundary conservation
   (`paradigmDiscreteSol_boundary`), and global existence and uniqueness on `[0, T]`
   (`existsUnique_paradigmDiscreteSol`) via `ODE.existsUnique_sol_on_Icc_of_lipschitz`.
2. **Formal infinite-order Taylor expansion, first-order inconsistency, and second-order
   continuum approximation**: the exact convergent power-series representation
   `hasSum_paradigm_infinite_taylor_series` / `paradigm_infinite_taylor_series` of the discrete
   operator via `NumericalAnalysis.hasSum_centeredAdvDiff_of_hasFPowerSeriesOnBall`, impossibility
   of satisfying both Dirichlet boundary conditions for the truncated first-order steady ODE
   `a * x'(s) = 0` (`paradigm_firstOrder_steady_two_bcs_impossible`), and the smooth steady-state
   solution `paradigmContinuumSteady` of the second-order truncated advection-diffusion ODE
   (`paradigmContinuumSteady_solves_ode`).

## Main declarations

* `Papers.«arxiv-2603.15217».paradigmField`, `Papers.«arxiv-2603.15217».paradigmField_def`,
  `Papers.«arxiv-2603.15217».paradigmField_zero`, `Papers.«arxiv-2603.15217».paradigmField_last`,
  `Papers.«arxiv-2603.15217».paradigmField_interior`,
  `Papers.«arxiv-2603.15217».lipschitzWith_paradigmField`.
* `Papers.«arxiv-2603.15217».IsParadigmDiscreteSol`,
  `Papers.«arxiv-2603.15217».isParadigmDiscreteSol_def`,
  `Papers.«arxiv-2603.15217».paradigmDiscreteSol_boundary`,
  `Papers.«arxiv-2603.15217».existsUnique_paradigmDiscreteSol`.
* `Papers.«arxiv-2603.15217».hasSum_paradigm_infinite_taylor_series`,
  `Papers.«arxiv-2603.15217».paradigm_infinite_taylor_series`,
  `Papers.«arxiv-2603.15217».paradigm_firstOrder_steady_two_bcs_impossible`,
  `Papers.«arxiv-2603.15217».paradigmContinuumSteady`,
  `Papers.«arxiv-2603.15217».paradigmContinuumSteady_def`,
  `Papers.«arxiv-2603.15217».paradigmContinuumSteady_zero`,
  `Papers.«arxiv-2603.15217».paradigmContinuumSteady_one`,
  `Papers.«arxiv-2603.15217».paradigmContinuumSteady_solves_ode`.

## Source correspondence

* Section 2 ("A paradigm problem") of `arXiv:2603.15217v3`:
  - `\label{eq:toy problem equation}` (`\label{eq:toy problem 0}`–`\label{eq:toy problem N}`):
    `paradigmField`, `IsParadigmDiscreteSol`, `paradigmDiscreteSol_boundary`,
    `existsUnique_paradigmDiscreteSol`.
  - `\label{eq:toy problem outer PDE}`, `\label{eq: 2nd order PDE toy}`,
    `\label{eq:toy problem continuum solution}`: `hasSum_paradigm_infinite_taylor_series`,
    `paradigm_infinite_taylor_series`, `paradigm_firstOrder_steady_two_bcs_impossible`,
    `paradigmContinuumSteady`, `paradigmContinuumSteady_solves_ode`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Function Metric Real Set
open scoped Nat NNReal Topology

noncomputable section

/-! ### 1. Discrete Paradigm Advection-Diffusion System -/

section DiscreteSystem

/-- Discrete advection-diffusion vector field on `EuclideanSpace ℝ (Fin (N + 1))` with zero
time-derivative at the boundary indices `0` and `Fin.last N` and centered finite-difference
advection-diffusion `(N : ℝ) * (a * ((x_{n+1} - x_{n-1}) / 2) + b * (x_{n+1} - 2 * x_n + x_{n-1}))`
at interior indices `0 < n.val < N`. -/
def paradigmField (N : ℕ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun n : Fin (N + 1) ↦
    if h0 : n.val = 0 then 0
    else if hN : n.val = N then 0
    else
      have hlt : n.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp n.isLt) hN
      let xp := x ⟨n.val + 1, Nat.succ_lt_succ hlt⟩
      let xm := x ⟨n.val - 1, Nat.lt_trans (Nat.pred_lt h0) n.isLt⟩
      (N : ℝ) * (a * ((xp - xm) / 2) + b * (xp - 2 * x n + xm))

/-- Defining equality for `paradigmField`. -/
theorem paradigmField_def (N : ℕ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    paradigmField N a b x =
      WithLp.toLp 2 fun n : Fin (N + 1) ↦
        if h0 : n.val = 0 then 0
        else if hN : n.val = N then 0
        else
          have hlt : n.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp n.isLt) hN
          let xp := x ⟨n.val + 1, Nat.succ_lt_succ hlt⟩
          let xm := x ⟨n.val - 1, Nat.lt_trans (Nat.pred_lt h0) n.isLt⟩
          (N : ℝ) * (a * ((xp - xm) / 2) + b * (xp - 2 * x n + xm)) := by rfl

private lemma paradigmField_apply (N : ℕ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (n : Fin (N + 1)) :
    paradigmField N a b x n =
      if h0 : n.val = 0 then 0
      else if hN : n.val = N then 0
      else
        have hlt : n.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp n.isLt) hN
        let xp := x ⟨n.val + 1, Nat.succ_lt_succ hlt⟩
        let xm := x ⟨n.val - 1, Nat.lt_trans (Nat.pred_lt h0) n.isLt⟩
        (N : ℝ) * (a * ((xp - xm) / 2) + b * (xp - 2 * x n + xm)) := by rfl

/-- Boundary evaluation of `paradigmField` at the left endpoint `0`. -/
@[simp, grind =]
theorem paradigmField_zero (N : ℕ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    paradigmField N a b x 0 = 0 := by
  simp [paradigmField_def]

/-- Boundary evaluation of `paradigmField` at the right endpoint `Fin.last N`. -/
@[simp, grind =]
theorem paradigmField_last (N : ℕ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    paradigmField N a b x (Fin.last N) = 0 := by
  by_cases hN : N = 0
  · subst hN; simp [paradigmField_def]
  · simp [paradigmField_def, hN]

/-- Interior evaluation of `paradigmField` at `n : Fin (N + 1)` with `0 < n.val` and
`n.val < N`. -/
@[simp, grind =]
theorem paradigmField_interior {N : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    {n : Fin (N + 1)} (hn0 : 0 < n.val) (hnN : n.val < N) :
    paradigmField N a b x n =
      (N : ℝ) *
        (a * ((x ⟨n.val + 1, Nat.succ_lt_succ hnN⟩ -
            x ⟨n.val - 1, Nat.lt_trans (Nat.pred_lt hn0.ne') n.isLt⟩) / 2) +
          b * (x ⟨n.val + 1, Nat.succ_lt_succ hnN⟩ - 2 * x n +
            x ⟨n.val - 1, Nat.lt_trans (Nat.pred_lt hn0.ne') n.isLt⟩)) := by
  rw [paradigmField_apply, dite_eq_right hn0.ne', dite_eq_right hnN.ne]

private lemma abs_paradigmField_sub_le (N : ℕ) (a b : ℝ)
    (x y : EuclideanSpace ℝ (Fin (N + 1))) (n : Fin (N + 1)) :
    |paradigmField N a b x n - paradigmField N a b y n| ≤
      (N : ℝ) * (|a / 2 + b| + 2 * |b| + |b - a / 2|) * ‖x - y‖ := by
  set M : ℝ := (N : ℝ) * (|a / 2 + b| + 2 * |b| + |b - a / 2|)
  have hM : 0 ≤ M := by positivity
  by_cases h0 : n.val = 0
  · rw [paradigmField_apply, dite_eq_left h0, paradigmField_apply, dite_eq_left h0,
      sub_self, abs_zero]
    exact mul_nonneg hM (norm_nonneg _)
  · by_cases hN : n.val = N
    · rw [paradigmField_apply, dite_eq_right h0, dite_eq_left hN,
        paradigmField_apply, dite_eq_right h0, dite_eq_left hN, sub_self, abs_zero]
      exact mul_nonneg hM (norm_nonneg _)
    · have hn0 : 0 < n.val := Nat.pos_of_ne_zero h0
      have hnN : n.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp n.isLt) hN
      set np : Fin (N + 1) := ⟨n.val + 1, Nat.succ_lt_succ hnN⟩
      set nm : Fin (N + 1) := ⟨n.val - 1, Nat.lt_trans (Nat.pred_lt h0) n.isLt⟩
      rw [paradigmField_interior a b x hn0 hnN, paradigmField_interior a b y hn0 hnN]
      have hrew :
          (N : ℝ) * (a * ((x np - x nm) / 2) + b * (x np - 2 * x n + x nm)) -
            (N : ℝ) * (a * ((y np - y nm) / 2) + b * (y np - 2 * y n + y nm)) =
            (N : ℝ) * ((a / 2 + b) * (x np - y np) + (-2 * b) * (x n - y n) +
              (b - a / 2) * (x nm - y nm)) := by
        ring
      rw [hrew, abs_mul, Nat.abs_cast]
      have htri :
          |(a / 2 + b) * (x np - y np) + (-2 * b) * (x n - y n) +
              (b - a / 2) * (x nm - y nm)| ≤
            |a / 2 + b| * |x np - y np| + 2 * |b| * |x n - y n| +
              |b - a / 2| * |x nm - y nm| := by
        refine (abs_add_le _ _).trans ?_
        have h1 : |(a / 2 + b) * (x np - y np) + (-2 * b) * (x n - y n)| ≤
            |a / 2 + b| * |x np - y np| + 2 * |b| * |x n - y n| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, show |-2 * b| = 2 * |b| by rw [abs_mul, abs_neg, abs_two]]
        linarith [abs_mul (b - a / 2) (x nm - y nm)]
      have hcoord : ∀ k : Fin (N + 1), |x k - y k| ≤ ‖x - y‖ := fun k ↦ by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k
      calc (N : ℝ) * |(a / 2 + b) * (x np - y np) + (-2 * b) * (x n - y n) +
            (b - a / 2) * (x nm - y nm)|
        _ ≤ (N : ℝ) * (|a / 2 + b| * |x np - y np| + 2 * |b| * |x n - y n| +
            |b - a / 2| * |x nm - y nm|) :=
          mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg N)
        _ ≤ (N : ℝ) * (|a / 2 + b| * ‖x - y‖ + 2 * |b| * ‖x - y‖ +
            |b - a / 2| * ‖x - y‖) := by
          gcongr <;> exact hcoord _
        _ = M * ‖x - y‖ := by simp only [M]; ring

/-- Global Lipschitz continuity of `paradigmField N a b` on `EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem lipschitzWith_paradigmField (N : ℕ) (a b : ℝ) :
    LipschitzWith
      ⟨Real.sqrt (N + 1 : ℝ) * ((N : ℝ) * (|a / 2 + b| + 2 * |b| + |b - a / 2|)),
        by positivity⟩
      (paradigmField N a b) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
  set M : ℝ := (N : ℝ) * (|a / 2 + b| + 2 * |b| + |b - a / 2|)
  have hM : 0 ≤ M := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  have hsum :
      ∑ n : Fin (N + 1), ((paradigmField N a b x - paradigmField N a b y) n) ^ 2 ≤
        (N + 1 : ℝ) * (M * ‖x - y‖) ^ 2 := by
    calc ∑ n : Fin (N + 1), ((paradigmField N a b x - paradigmField N a b y) n) ^ 2
      _ = ∑ n : Fin (N + 1), |paradigmField N a b x n - paradigmField N a b y n| ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [PiLp.sub_apply, sq_abs]
      _ ≤ ∑ _n : Fin (N + 1), (M * ‖x - y‖) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ sq_le_sq'
            (by linarith [abs_nonneg (paradigmField N a b x n - paradigmField N a b y n),
              abs_paradigmField_sub_le N a b x y n])
            (abs_paradigmField_sub_le N a b x y n)
      _ = (N + 1 : ℝ) * (M * ‖x - y‖) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ n : Fin (N + 1), ((paradigmField N a b x - paradigmField N a b y) n) ^ 2)
    _ ≤ Real.sqrt ((N + 1 : ℝ) * (M * ‖x - y‖) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (N + 1 : ℝ) * (M * ‖x - y‖) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hM (norm_nonneg _))]
    _ = (Real.sqrt (N + 1 : ℝ) * M) * ‖x - y‖ := by ring

/-- Predicate characterizing a solution `x : ℝ → EuclideanSpace ℝ (Fin (N + 1))` on `[0, T]` to
the discrete paradigm advection-diffusion initial-boundary-value problem: continuity on `[0, T]`,
initial data `x 0 0 = 0`, `x 0 (Fin.last N) = 1`, `x 0 n = 1` at all interior nodes
`0 < n.val < N`, and `HasDerivAt x (paradigmField N a b (x t)) t` on `(0, T)`. -/
def IsParadigmDiscreteSol (N : ℕ) (a b T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (N + 1))) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
    x 0 0 = 0 ∧
    x 0 (Fin.last N) = 1 ∧
    (∀ n : Fin (N + 1), 0 < n.val → n.val < N → x 0 n = 1) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt x (paradigmField N a b (x t)) t

/-- Definitional characterization of `IsParadigmDiscreteSol`. -/
theorem isParadigmDiscreteSol_def (N : ℕ) (a b T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (N + 1))) :
    IsParadigmDiscreteSol N a b T x ↔
      ContinuousOn x (Icc 0 T) ∧
        x 0 0 = 0 ∧
        x 0 (Fin.last N) = 1 ∧
        (∀ n : Fin (N + 1), 0 < n.val → n.val < N → x 0 n = 1) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt x (paradigmField N a b (x t)) t := by rfl

private lemma eq_zero_val_of_continuousOn_hasDerivAt_zero {f : ℝ → ℝ} {T : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t = f 0 := by
  by_cases ht0 : t = 0
  · rw [ht0]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht_pos
      (hf_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hf_deriv s (Ioo_subset_Ioo_right ht.2 hs))
    have ht_ne : t - 0 ≠ 0 := sub_ne_zero.mpr ht0
    have hsub : f t - f 0 = 0 := by
      have h := hc.symm
      rw [div_eq_zero_iff] at h
      exact h.resolve_right ht_ne
    exact sub_eq_zero.mp hsub

private lemma hasDerivAt_coord {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin (N + 1))}
    {v : EuclideanSpace ℝ (Fin (N + 1))} {s : ℝ} (h : HasDerivAt x v s) (i : Fin (N + 1)) :
    HasDerivAt (fun t ↦ x t i) (v i) s := by
  simpa [Function.comp_def] using ((PiLp.proj 2 (fun _ : Fin (N + 1) ↦ ℝ) i :
    EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ).hasFDerivAt.comp s h).hasDerivAt

/-- Any solution `x` satisfying `IsParadigmDiscreteSol N a b T x` preserves the Dirichlet boundary
conditions `x t 0 = 0` and `x t (Fin.last N) = 1` for all `t ∈ Icc 0 T`. -/
theorem paradigmDiscreteSol_boundary {N : ℕ} {a b T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (N + 1))} (hx : IsParadigmDiscreteSol N a b T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 0 = 0 ∧ x t (Fin.last N) = 1 := by
  obtain ⟨hx_cont, hx0, hxN, _, hx_deriv⟩ := hx
  have hcoord : ∀ i : Fin (N + 1), ContinuousOn (fun s ↦ x s i) (Icc 0 T) := fun i ↦
    (PiLp.proj 2 (fun _ : Fin (N + 1) ↦ ℝ) i :
      EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ).continuous.comp_continuousOn hx_cont
  have h0 : x t 0 = x 0 0 :=
    eq_zero_val_of_continuousOn_hasDerivAt_zero (hcoord 0)
      (fun s hs ↦ by
        have hd := hasDerivAt_coord (hx_deriv s hs) 0
        rwa [paradigmField_zero] at hd)
      ht
  have hN : x t (Fin.last N) = x 0 (Fin.last N) :=
    eq_zero_val_of_continuousOn_hasDerivAt_zero (hcoord (Fin.last N))
      (fun s hs ↦ by
        have hd := hasDerivAt_coord (hx_deriv s hs) (Fin.last N)
        rwa [paradigmField_last] at hd)
      ht
  exact ⟨h0.trans hx0, hN.trans hxN⟩

/-- Global existence and uniqueness on `[0, T]` (`0 ≤ T`) for the discrete paradigm
advection-diffusion initial-boundary-value problem (`N ≥ 2`), together with preservation of the
Dirichlet boundary conditions `x t 0 = 0` and `x t (Fin.last N) = 1` for all `t ∈ Icc 0 T`. -/
theorem existsUnique_paradigmDiscreteSol {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin (N + 1)),
      IsParadigmDiscreteSol N a b T x ∧
      (∀ t ∈ Icc 0 T, x t 0 = 0 ∧ x t (Fin.last N) = 1) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin (N + 1)),
        IsParadigmDiscreteSol N a b T y → EqOn y x (Icc 0 T) := by
  let x₀ : EuclideanSpace ℝ (Fin (N + 1)) :=
    WithLp.toLp 2 fun n : Fin (N + 1) ↦ if n.val = 0 then 0 else 1
  obtain ⟨x, hx_cont, hx_init, _, hx_derivIoo, _, hx_uniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ ↦ paradigmField N a b) hT
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ lipschitzWith_paradigmField N a b) x₀
  have hx₀_0 : x₀ 0 = 0 := by simp [x₀]
  have hx₀_N : x₀ (Fin.last N) = 1 := by
    have hN0 : N ≠ 0 := by omega
    simp [x₀, hN0]
  have hx₀_int : ∀ n : Fin (N + 1), 0 < n.val → n.val < N → x₀ n = 1 := fun n hn0 _ ↦ by
    simp [x₀, hn0.ne']
  have hx_sol : IsParadigmDiscreteSol N a b T x :=
    ⟨hx_cont, by rw [hx_init, hx₀_0], by rw [hx_init, hx₀_N],
      fun n hn0 hnN ↦ by rw [hx_init, hx₀_int n hn0 hnN], hx_derivIoo⟩
  refine ⟨x, hx_sol, fun t ht ↦ paradigmDiscreteSol_boundary hx_sol ht, fun y hy ↦ ?_⟩
  have hy_init : y 0 = x₀ := by
    ext n
    by_cases hn0 : n.val = 0
    · have hn_eq : n = 0 := Fin.ext hn0
      rw [hn_eq, hy.2.1, hx₀_0]
    · by_cases hnN : n.val = N
      · have hn_eq : n = Fin.last N := Fin.ext hnN
        rw [hn_eq, hy.2.2.1, hx₀_N]
      · have hpos : 0 < n.val := Nat.pos_of_ne_zero hn0
        have hlt : n.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp n.isLt) hnN
        rw [hy.2.2.2.1 n hpos hlt, hx₀_int n hpos hlt]
  exact hx_uniq y hy.1 hy_init hy.2.2.2.2

end DiscreteSystem

/-! ### 2. Formal Infinite-Order Taylor Series & Truncated Continuum PDEs -/

section TaylorAndContinuum

/-- `HasSum` form of the infinite-order Taylor expansion for the constant-coefficient discrete
advection-diffusion operator on `Metric.ball s R` with step `ε = (N : ℝ)⁻¹ < R`. -/
theorem hasSum_paradigm_infinite_taylor_series {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε : ε = (N : ℝ)⁻¹) (a b s R : ℝ) {x : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hx : HasFPowerSeriesOnBall x p s (ENNReal.ofReal R)) (hεR : ε < R) :
    HasSum
      (fun k : ℕ ↦
        a * (ε ^ (2 * k) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) x s +
          2 * b * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)) *
            iteratedDeriv (2 * k + 2) x s)
      ((N : ℝ) * (a * ((x (s + ε) - x (s - ε)) / 2) +
        b * (x (s + ε) - 2 * x s + x (s - ε)))) := by
  subst hε
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have habs_pos : 0 < |(N : ℝ)⁻¹| := abs_pos.mpr hinv_pos.ne'
  have hball : ENNReal.ofReal |(N : ℝ)⁻¹| < ENNReal.ofReal R := by
    rw [abs_of_pos hinv_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hinv_pos hεR)).mpr hεR
  have hs := NumericalAnalysis.hasSum_centeredAdvDiff_of_hasFPowerSeriesOnBall
    hx habs_pos hball a b
  simpa only [inv_inv] using hs

/-- Infinite-order Taylor series identity for the discrete advection-diffusion operator: for
`0 < N`, `ε = (N : ℝ)⁻¹ < R`, and `x : ℝ → ℝ` represented by `p` on `Metric.ball s R`, the
discrete operator equals the convergent series of odd-order advective and even-order diffusive
derivatives at `s`. -/
theorem paradigm_infinite_taylor_series {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε : ε = (N : ℝ)⁻¹) (a b s R : ℝ) {x : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hx : HasFPowerSeriesOnBall x p s (ENNReal.ofReal R)) (hεR : ε < R) :
    (N : ℝ) * (a * ((x (s + ε) - x (s - ε)) / 2) +
        b * (x (s + ε) - 2 * x s + x (s - ε))) =
      ∑' k : ℕ,
        (a * (ε ^ (2 * k) / ((2 * k + 1)! : ℝ)) * iteratedDeriv (2 * k + 1) x s +
          2 * b * (ε ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)) *
            iteratedDeriv (2 * k + 2) x s) :=
  (hasSum_paradigm_infinite_taylor_series hN hε a b s R hx hεR).tsum_eq.symm

/-- First-order truncated steady-state impossibility: for any nonzero advection speed `a ≠ 0`, a
continuously differentiable profile `x : ℝ → ℝ` on `[0, 1]` satisfying the steady transport
equation `a * deriv x s = 0` on `(0, 1)` must be constant and therefore cannot satisfy both
Dirichlet boundary conditions `x 0 = 0` and `x 1 = 1`. -/
theorem paradigm_firstOrder_steady_two_bcs_impossible {a : ℝ} (ha : a ≠ 0) {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc 0 1)) (hx_diff : ∀ s ∈ Ioo 0 1, DifferentiableAt ℝ x s)
    (hx_ode : ∀ s ∈ Ioo 0 1, a * deriv x s = 0) (hx0 : x 0 = 0) (hx1 : x 1 = 1) :
    False := by
  have hderiv0 : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt x 0 s := fun s hs ↦ by
    have hmul := hx_ode s hs
    have hd : deriv x s = 0 := (mul_eq_zero.mp hmul).resolve_left ha
    rw [← hd]
    exact (hx_diff s hs).hasDerivAt
  have hconst : x 1 = x 0 :=
    eq_zero_val_of_continuousOn_hasDerivAt_zero hx_cont hderiv0 ⟨zero_le_one, le_rfl⟩
  linarith [hx0, hx1, hconst]

/-- Steady-state boundary-value solution
`(1 - Real.exp (-a * s / (ε * b))) / (1 - Real.exp (-a / (ε * b)))`
of the second-order truncated continuum advection-diffusion PDE `x_t = a * x_s + ε * b * x_{ss}`
subject to `x(0) = 0` and `x(1) = 1`. -/
def paradigmContinuumSteady (a b ε s : ℝ) : ℝ :=
  (1 - Real.exp (-a * s / (ε * b))) / (1 - Real.exp (-a / (ε * b)))

/-- Defining equality for `paradigmContinuumSteady`. -/
theorem paradigmContinuumSteady_def (a b ε s : ℝ) :
    paradigmContinuumSteady a b ε s =
      (1 - Real.exp (-a * s / (ε * b))) / (1 - Real.exp (-a / (ε * b))) := by rfl

/-- Left Dirichlet boundary value `paradigmContinuumSteady a b ε 0 = 0`. -/
@[simp, grind =]
theorem paradigmContinuumSteady_zero (a b ε : ℝ) :
    paradigmContinuumSteady a b ε 0 = 0 := by
  simp [paradigmContinuumSteady_def]

/-- Right Dirichlet boundary value `paradigmContinuumSteady a b ε 1 = 1` whenever `a ≠ 0`,
`b ≠ 0`, and `ε ≠ 0`. -/
theorem paradigmContinuumSteady_one {a b ε : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hε : ε ≠ 0) :
    paradigmContinuumSteady a b ε 1 = 1 := by
  rw [paradigmContinuumSteady_def, mul_one]
  have harg : -a / (ε * b) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) (mul_ne_zero hε hb)
  have hexp : Real.exp (-a / (ε * b)) ≠ 1 := by
    simpa only [Real.exp_zero] using Real.exp_injective.ne harg
  exact div_self (sub_ne_zero.mpr hexp.symm)

/-- Smoothness and steady-state ODE verification for the second-order truncated continuum model:
for `a > 0`, `b > 0`, and `ε > 0`, `paradigmContinuumSteady a b ε` is `ContDiff ℝ ⊤` and solves
`a * deriv (paradigmContinuumSteady a b ε) s +`
`ε * b * deriv^[2] (paradigmContinuumSteady a b ε) s = 0` for all `s : ℝ`. -/
theorem paradigmContinuumSteady_solves_ode {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ContDiff ℝ ⊤ (paradigmContinuumSteady a b ε) ∧
      ∀ s : ℝ,
        a * deriv (paradigmContinuumSteady a b ε) s +
          ε * b * deriv^[2] (paradigmContinuumSteady a b ε) s = 0 := by
  set r : ℝ := -a / (ε * b)
  set denom : ℝ := 1 - Real.exp (-a / (ε * b))
  have hfun : paradigmContinuumSteady a b ε = fun s : ℝ ↦ (1 - Real.exp (r * s)) / denom := by
    ext s
    rw [paradigmContinuumSteady_def]
    congr 2
    simp only [r, div_mul_eq_mul_div]
  have hsmooth : ContDiff ℝ ⊤ (paradigmContinuumSteady a b ε) := by
    rw [hfun]
    exact (contDiff_const.sub (contDiff_const.mul contDiff_id).exp).div_const denom
  have hd1_at : ∀ s : ℝ,
      HasDerivAt (paradigmContinuumSteady a b ε) (-r / denom * Real.exp (r * s)) s := fun s ↦ by
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ ↦ r * y) r s := by
      simpa using (hasDerivAt_id s).const_mul r
    have h2 := (h1.exp.const_sub 1).div_const denom
    convert h2 using 1
    ring
  have hd1_eq : deriv (paradigmContinuumSteady a b ε) =
      fun s : ℝ ↦ (-r / denom) * Real.exp (r * s) :=
    funext fun s ↦ (hd1_at s).deriv
  have hd2_at : ∀ s : ℝ,
      HasDerivAt (deriv (paradigmContinuumSteady a b ε))
        ((-r ^ 2 / denom) * Real.exp (r * s)) s := fun s ↦ by
    rw [hd1_eq]
    have h1 : HasDerivAt (fun y : ℝ ↦ r * y) r s := by
      simpa using (hasDerivAt_id s).const_mul r
    have h2 := h1.exp.const_mul (-r / denom)
    convert h2 using 1
    ring
  refine ⟨hsmooth, fun s ↦ ?_⟩
  change a * deriv (paradigmContinuumSteady a b ε) s +
    ε * b * deriv (deriv (paradigmContinuumSteady a b ε)) s = 0
  rw [(hd1_at s).deriv, (hd2_at s).deriv]
  have hεb : ε * b ≠ 0 := (mul_pos hε hb).ne'
  have hr_eq : ε * b * r = -a := by
    simp only [r]
    field_simp
  calc a * (-r / denom * Real.exp (r * s)) + ε * b * (-r ^ 2 / denom * Real.exp (r * s))
    _ = (-r / denom * Real.exp (r * s)) * (a + ε * b * r) := by ring
    _ = (-r / denom * Real.exp (r * s)) * (a + -a) := by rw [hr_eq]
    _ = 0 := by ring

end TaylorAndContinuum

end

end Papers.arxiv_2603_15217
