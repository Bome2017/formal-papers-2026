module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter von Schultzendorff, Jakub Wiktor
   Both, Jan Martin Nordbotten, Tor Harald Sandve, "Efficient design of continuation methods for
   hyperbolic transport problems in porous media", arXiv:2603.10730,
   https://arxiv.org/abs/2603.10730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.RootFinding.HomotopyContinuation.NewtonTraceability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fully Implicit CCFVM Discretization and Newton Convergence Analysis

This module formalizes Section 2.1 (`eq:model:discretized problem`) and Section 2.2
(`subsection:model:newton`) of von Schultzendorff, Both, Nordbotten, and Sandve
(`arXiv:2603.10730v1`) for the one-dimensional Buckley--Leverett conservation law
$\partial_t S + \partial_x f(S) = 0$.

## Main declarations

* `cellImplicitMap`, `ccfvmUpwindResidual`, `ccfvmLiteralSignResidual`: single-cell implicit update
  $g(s) = s + c f(s) - \alpha$ ($c = \tau / \Delta x$) and the coupled implicit-Euler cell-centered
  finite-volume (CCFVM) upstream-mobility residual, together with the exact algebraic relationship
  to the reversed-sign flux expression printed in Eq. (3) of `model.tex`.
* `existsUnique_root_cellImplicitMap`, `existsUnique_ccfvmUpwind_sol`: unconditional existence
  and uniqueness of `[0, 1]`-valued discrete solutions for any $\tau > 0$, $\Delta x > 0$,
  $S_{\mathrm{in}} \in [0, 1]$, and $S_{\mathrm{prev}} \in [0, 1]^N$ whenever $f$ is continuous and
  monotone on $[0, 1]$ with $f(0) = 0$ and $f(1) = 1$.
* `ccfvmUpwind_mass_conservation`, `ccfvmUpwind_comparison`: discrete global mass balance
  $\sum_k \Delta x (S_k - S_{\mathrm{prev}, k}) = \tau (f(S_{\mathrm{in}}) - f(S_{N-1}))$ and
  componentwise order preservation with respect to inlet and previous-step saturations.
* `ccfvmNewtonIncrement`, `ccfvmNewtonStep`, `ccfvmNewtonIter`: exact lower-bidiagonal Newton
  solver $\mathbf{J}(S)\Delta S = -\mathbf{F}(S)$ by forward substitution from cell $0$ to
  $N - 1$, fixed-point equivalence, and cell-$0$ agreement with `scalarNewtonStep`.
* `tendsto_perturbedScalarNewtonIter_of_convexOn`,
  `tendsto_perturbedScalarNewtonIter_of_concaveOn`, `tendsto_ccfvmNewtonIter_of_convexOn`,
  `tendsto_ccfvmNewtonIter_of_concaveOn`: unconditional global convergence of perturbed monotone
  scalar Newton iteration and of the coupled multi-cell CCFVM Newton iteration for arbitrary
  differentiable convex or concave fluxes with $f' \ge 0$ from any initial guess
  $S_0 \in \mathbb{R}^N$.
* `ccfvmNewtonIter_eq_zero_of_le`, `succ_le_of_ccfvmNewtonIter_ne_zero`: proof of the
  immobile-front one-cell-per-Newton-step propagation barrier when $S_{\mathrm{prev}} = 0$,
  $S_0 = 0$, $f(0) = 0$, and $f'(0) = 0$.
-/

public section

noncomputable section

open Filter Finset Metric Set PaperLib
open scoped BigOperators

namespace Papers.arxiv_2603_10730

/-! ### 1. Implicit Euler + CCFVM + Upstream Mobility Discretization -/

section DiscretizationDefs

/-- Single-cell implicit finite-volume update map `g(s) = s + c * f s - alpha`, where
`c = tau / dx` is the Courant ratio and `alpha = S_prev_k + c * f(S_{k-1})` aggregates the
previous cell saturation and upstream inflow flux. -/
@[expose] def cellImplicitMap (f : ℝ → ℝ) (c alpha s : ℝ) : ℝ := s + c * f s - alpha

theorem cellImplicitMap_def (f : ℝ → ℝ) (c alpha s : ℝ) :
    cellImplicitMap f c alpha s = s + c * f s - alpha := rfl

@[simp, grind =] theorem cellImplicitMap_zero (f : ℝ → ℝ) (c alpha : ℝ) :
    cellImplicitMap f c alpha 0 = c * f 0 - alpha := by simp [cellImplicitMap_def]

@[simp, grind =] theorem cellImplicitMap_one (f : ℝ → ℝ) (c alpha : ℝ) :
    cellImplicitMap f c alpha 1 = 1 + c * f 1 - alpha := by simp [cellImplicitMap_def]

theorem cellImplicitMap_sub (f : ℝ → ℝ) (c alpha₁ alpha₂ s : ℝ) :
    cellImplicitMap f c alpha₁ s = cellImplicitMap f c alpha₂ s + (alpha₂ - alpha₁) := by
  rw [cellImplicitMap_def, cellImplicitMap_def]; ring

/-- Standard upwind cell-centered finite-volume (CCFVM) + implicit Euler residual on cell
`k : Fin N` for `∂_t S + ∂_x f(S) = 0` with `f' ≥ 0` and inlet boundary state `S_in`:
`(S k - S_prev k) / tau + (f (S k) - f S_{k-1}) / dx` (where `S_{-1} = S_in`).
Note: Eq. (3) of `model.tex` prints the flux difference with reversed sign
`(f(S_{k-1}) - f(S_k)) / dx`; see `ccfvmLiteralSignResidual` and
`ccfvmUpwindResidual_sub_literalSignResidual` for the exact algebraic relation. -/
@[expose] def ccfvmUpwindResidual {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) : ℝ :=
  (S k - S_prev k) / tau +
    (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) / dx

theorem ccfvmUpwindResidual_def {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) :
    ccfvmUpwindResidual f tau dx S_in S_prev S k =
      (S k - S_prev k) / tau +
        (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) / dx := rfl

@[simp, grind =] theorem ccfvmUpwindResidual_zero {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (h0 : 0 < N) :
    ccfvmUpwindResidual f tau dx S_in S_prev S ⟨0, h0⟩ =
      (S ⟨0, h0⟩ - S_prev ⟨0, h0⟩) / tau + (f (S ⟨0, h0⟩) - f S_in) / dx := by
  simp [ccfvmUpwindResidual_def]

@[simp, grind =] theorem ccfvmUpwindResidual_succ {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (j : ℕ) (hj : j + 1 < N) :
    ccfvmUpwindResidual f tau dx S_in S_prev S ⟨j + 1, hj⟩ =
      (S ⟨j + 1, hj⟩ - S_prev ⟨j + 1, hj⟩) / tau +
        (f (S ⟨j + 1, hj⟩) - f (S ⟨j, by omega⟩)) / dx := by
  simp [ccfvmUpwindResidual_def]

/-- Literal reversed-sign flux residual printed in Eq. (3) of `model.tex`:
`(S k - S_prev k) / tau + (f S_{k-1} - f (S k)) / dx`. -/
@[expose] def ccfvmLiteralSignResidual {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) : ℝ :=
  (S k - S_prev k) / tau +
    (f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩) - f (S k)) / dx

theorem ccfvmLiteralSignResidual_def {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) :
    ccfvmLiteralSignResidual f tau dx S_in S_prev S k =
      (S k - S_prev k) / tau +
        (f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩) - f (S k)) / dx := rfl

/-- Exact algebraic difference between the standard upwind CCFVM residual and the reversed-sign
expression printed in Eq. (3) of `model.tex`. -/
theorem ccfvmUpwindResidual_sub_literalSignResidual {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) :
    ccfvmUpwindResidual f tau dx S_in S_prev S k -
        ccfvmLiteralSignResidual f tau dx S_in S_prev S k =
      2 * (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) / dx := by
  rw [ccfvmUpwindResidual_def, ccfvmLiteralSignResidual_def]; ring

/-- Reversing the flux sign in Eq. (3) matches `ccfvmUpwindResidual` identically. -/
theorem ccfvmUpwindResidual_eq_literalSignResidual_neg {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) :
    ccfvmUpwindResidual f tau dx S_in S_prev S k =
      ccfvmLiteralSignResidual (fun s ↦ -f s) tau dx S_in S_prev S k := by
  rw [ccfvmUpwindResidual_def, ccfvmLiteralSignResidual_def]; ring

/-- Compiling counterexample to the literal flux sign in Eq. (3) of `model.tex`: for `N = 1`,
`f(S) = S` (linear relative permeabilities with `M = 1`), `τ = Δx = 1`, `S_in = 0`, and
`S_prev = 1`, `ccfvmLiteralSignResidual` evaluates identically to `-1` for every `S : Fin 1 → ℝ`,
so no discrete root exists. -/
theorem ccfvmLiteralSignResidual_no_root_counterexample (S : Fin 1 → ℝ) :
    ccfvmLiteralSignResidual id 1 1 0 (fun _ ↦ 1) S 0 = -1 := by
  simp only [ccfvmLiteralSignResidual_def, Fin.val_zero, ↓reduceIte, id_eq, div_one]
  ring

/-- For `tau ≠ 0` and `dx ≠ 0`, cell residual vanishing is equivalent to `cellImplicitMap = 0`
with Courant ratio `c = tau / dx` and right-hand side `S_prev k + (tau / dx) * f(S_{k-1})`. -/
theorem ccfvmUpwindResidual_eq_zero_iff {N : ℕ} {f : ℝ → ℝ} {tau dx S_in : ℝ}
    (htau : tau ≠ 0) (hdx : dx ≠ 0) (S_prev S : Fin N → ℝ) (k : Fin N) :
    ccfvmUpwindResidual f tau dx S_in S_prev S k = 0 ↔
      cellImplicitMap f (tau / dx)
        (S_prev k + (tau / dx) *
          f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) (S k) = 0 := by
  rw [ccfvmUpwindResidual_def, cellImplicitMap_def]
  constructor
  · intro h
    have hmul : tau * ((S k - S_prev k) / tau +
        (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) / dx) = 0 := by
      rw [h, mul_zero]
    have hsimp : (S k - S_prev k) +
        (tau / dx) * (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) = 0 := by
      convert hmul using 1; field_simp [htau, hdx]
    linarith
  · intro h
    have hsimp : (S k - S_prev k) +
        (tau / dx) * (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) = 0 := by
      linarith
    have hmul : tau * ((S k - S_prev k) / tau +
        (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) / dx) = 0 := by
      convert hsimp using 1; field_simp [htau, hdx]
    exact (mul_eq_zero.mp hmul).resolve_left htau

end DiscretizationDefs

/-! ### 2. Unconditional Well-Posedness, `[0, 1]` Bounds, Mass Balance, and Comparison -/

section WellPosedness

/-- For `0 ≤ c` and `MonotoneOn f (Icc 0 1)`, `cellImplicitMap f c alpha` is strictly increasing
on `[0, 1]`. -/
theorem strictMonoOn_cellImplicitMap {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf_mono : MonotoneOn f (Icc 0 1)) (alpha : ℝ) :
    StrictMonoOn (cellImplicitMap f c alpha) (Icc 0 1) := by
  intro x hx y hy hxy
  have hfx : c * f x ≤ c * f y := mul_le_mul_of_nonneg_left (hf_mono hx hy hxy.le) hc
  rw [cellImplicitMap_def, cellImplicitMap_def]; linarith

/-- **Single-cell existence and uniqueness in `[0, 1]`**: whenever `0 ≤ c`, `f` is continuous and
monotone on `[0, 1]` with `f 0 = 0` and `f 1 = 1`, and `alpha ∈ [0, 1 + c]`, the implicit cell
equation `cellImplicitMap f c alpha s = 0` admits a unique solution `s ∈ [0, 1]`. -/
theorem existsUnique_root_cellImplicitMap {f : ℝ → ℝ} {c alpha : ℝ} (hc : 0 ≤ c)
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_mono : MonotoneOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1 + c) :
    ∃! s ∈ Icc (0 : ℝ) 1, cellImplicitMap f c alpha s = 0 := by
  have hcont : ContinuousOn (cellImplicitMap f c alpha) (Icc 0 1) :=
    (continuous_id.continuousOn.add (continuousOn_const.mul hf_cont)).sub continuousOn_const
  have hmem0 : (0 : ℝ) ∈ Set.Icc (cellImplicitMap f c alpha 0) (cellImplicitMap f c alpha 1) :=
    ⟨by rw [cellImplicitMap_zero, hf0]; linarith,
     by rw [cellImplicitMap_one, hf1]; linarith⟩
  obtain ⟨s, hs_mem, hs_root⟩ := intermediate_value_Icc zero_le_one hcont hmem0
  exact ⟨s, ⟨hs_mem, hs_root⟩, fun s' ⟨hs'_mem, hs'_root⟩ ↦
    (strictMonoOn_cellImplicitMap hc hf_mono alpha).injOn hs'_mem hs_mem
      (hs'_root.trans hs_root.symm)⟩

/-- Single-cell order comparison: if `0 ≤ c`, `MonotoneOn f (Icc 0 1)`, and `alpha₁ ≤ alpha₂`, then
the `[0, 1]` roots satisfy `s₁ ≤ s₂`. -/
theorem cellImplicitRoot_le_of_le {f : ℝ → ℝ} {c alpha₁ alpha₂ s₁ s₂ : ℝ} (hc : 0 ≤ c)
    (hf_mono : MonotoneOn f (Icc 0 1)) (halpha : alpha₁ ≤ alpha₂)
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1)
    (hr₁ : cellImplicitMap f c alpha₁ s₁ = 0) (hr₂ : cellImplicitMap f c alpha₂ s₂ = 0) :
    s₁ ≤ s₂ := by
  by_contra hlt; push Not at hlt
  have hstrict := strictMonoOn_cellImplicitMap hc hf_mono alpha₁ hs₂ hs₁ hlt
  have hge : 0 ≤ cellImplicitMap f c alpha₁ s₂ := by
    rw [cellImplicitMap_sub f c alpha₁ alpha₂ s₂, hr₂]; linarith
  linarith

private lemma upwind_snoc_castSucc {N : ℕ} (S_in : ℝ) (S' : Fin N → ℝ) (sN : ℝ) (j : Fin N) :
    (if j.castSucc.1 = 0 then S_in
      else (Fin.snoc S' sN : Fin (N + 1) → ℝ)
        ⟨j.castSucc.1 - 1, by have := j.2; simp; omega⟩) =
    (if j.1 = 0 then S_in else S' ⟨j.1 - 1, by omega⟩) := by
  have hj_lt : j.1 < N := j.2
  by_cases hj : j.1 = 0
  · simp [hj]
  · have hidx : (⟨j.castSucc.1 - 1, by simp; omega⟩ : Fin (N + 1)) =
        (⟨j.1 - 1, by omega⟩ : Fin N).castSucc := by ext; simp
    simp only [Fin.val_castSucc, hj, ↓reduceIte]
    exact (congrArg (Fin.snoc S' sN) hidx).trans (Fin.snoc_castSucc _ _ _)

private lemma upwind_snoc_last {N : ℕ} (S_in : ℝ) (S' : Fin N → ℝ) (sN : ℝ) :
    (if (Fin.last N).1 = 0 then S_in
      else (Fin.snoc S' sN : Fin (N + 1) → ℝ) ⟨(Fin.last N).1 - 1, by simp⟩) =
    (if hN : N = 0 then S_in
      else S' ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN) zero_lt_one⟩) := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hidx : (⟨(Fin.last N).1 - 1, by simp⟩ : Fin (N + 1)) =
        (⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN) zero_lt_one⟩ : Fin N).castSucc := by
      ext; simp
    simp only [Fin.val_last, hN, ↓reduceIte, ↓reduceDIte]
    exact (congrArg (Fin.snoc S' sN) hidx).trans (Fin.snoc_castSucc _ _ _)

/-- **Unconditional discrete well-posedness and `[0, 1]` maximum principle**: for any mesh size
`N`, time step `tau > 0`, cell width `dx > 0`, inlet saturation `S_in ∈ [0, 1]`, and previous state
`S_prev ∈ [0, 1]^N`, the coupled implicit CCFVM system admits a unique solution `S : Fin N → ℝ`
satisfying `S k ∈ [0, 1]` for every cell `k`. -/
theorem existsUnique_ccfvmUpwind_sol {f : ℝ → ℝ} {tau dx S_in : ℝ}
    (htau : 0 < tau) (hdx : 0 < dx)
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_mono : MonotoneOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hSin : S_in ∈ Icc (0 : ℝ) 1) :
    ∀ {N : ℕ} {S_prev : Fin N → ℝ}, (∀ k : Fin N, S_prev k ∈ Icc (0 : ℝ) 1) →
      ∃! S : Fin N → ℝ, ∀ k : Fin N,
        S k ∈ Icc (0 : ℝ) 1 ∧ ccfvmUpwindResidual f tau dx S_in S_prev S k = 0
  | 0, _, _ => ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun _ _ ↦ funext fun k ↦ Fin.elim0 k⟩
  | N + 1, S_prev, hprev => by
    obtain ⟨S', hS'_sol, hS'_uniq⟩ :=
      existsUnique_ccfvmUpwind_sol htau hdx hf_cont hf_mono hf0 hf1 hSin
        fun j : Fin N ↦ hprev j.castSucc
    let S_up : ℝ :=
      if hN : N = 0 then S_in else S' ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN) zero_lt_one⟩
    have hSup_mem : S_up ∈ Icc (0 : ℝ) 1 := by
      dsimp [S_up]; split_ifs with hN
      · exact hSin
      · exact (hS'_sol ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN) zero_lt_one⟩).1
    have hfSup_mem : f S_up ∈ Icc (0 : ℝ) 1 :=
      ⟨by rw [← hf0]; exact hf_mono ⟨le_rfl, zero_le_one⟩ hSup_mem hSup_mem.1,
       by rw [← hf1]; exact hf_mono hSup_mem ⟨zero_le_one, le_rfl⟩ hSup_mem.2⟩
    let c : ℝ := tau / dx
    have hc : 0 ≤ c := div_nonneg htau.le hdx.le
    let alpha : ℝ := S_prev (Fin.last N) + c * f S_up
    have ha0 : 0 ≤ alpha := add_nonneg (hprev (Fin.last N)).1 (mul_nonneg hc hfSup_mem.1)
    have ha1 : alpha ≤ 1 + c := by
      have hmul : c * f S_up ≤ c * 1 := mul_le_mul_of_nonneg_left hfSup_mem.2 hc
      linarith [(hprev (Fin.last N)).2]
    obtain ⟨sN, ⟨hsN_mem, hsN_root⟩, hsN_uniq⟩ :=
      existsUnique_root_cellImplicitMap hc hf_cont hf_mono hf0 hf1 ha0 ha1
    refine ⟨Fin.snoc S' sN, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · rw [Fin.snoc_last]
        refine ⟨hsN_mem, (ccfvmUpwindResidual_eq_zero_iff htau.ne' hdx.ne' S_prev _ _).mpr ?_⟩
        rw [Fin.snoc_last, upwind_snoc_last]; exact hsN_root
      · intro j
        rw [Fin.snoc_castSucc]
        refine ⟨(hS'_sol j).1, ?_⟩
        rw [ccfvmUpwindResidual_def, Fin.snoc_castSucc, upwind_snoc_castSucc]; exact (hS'_sol j).2
    · intro T hT
      have hT_init : (fun j : Fin N ↦ T j.castSucc) = S' := by
        refine hS'_uniq (fun j ↦ T j.castSucc) fun j ↦ ⟨(hT j.castSucc).1, ?_⟩
        have hj_lt : j.1 < N := j.2
        have hres := (hT j.castSucc).2
        rw [ccfvmUpwindResidual_def] at hres ⊢
        by_cases hj : j.1 = 0
        · simpa [hj] using hres
        · have hidx : (⟨j.castSucc.1 - 1, by omega⟩ : Fin (N + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin N).castSucc := by ext; simp
          simpa [hj, hidx] using hres
      have hT_last : T (Fin.last N) = sN := by
        refine hsN_uniq (T (Fin.last N)) ⟨(hT (Fin.last N)).1, ?_⟩
        have hres :=
          (ccfvmUpwindResidual_eq_zero_iff htau.ne' hdx.ne' S_prev T (Fin.last N)).mp
            (hT (Fin.last N)).2
        by_cases hN : N = 0
        · subst hN; simpa [c, alpha, S_up] using hres
        · have hNm1 : N - 1 < N := Nat.sub_lt (Nat.pos_of_ne_zero hN) zero_lt_one
          have hidx : (⟨(Fin.last N).1 - 1, by omega⟩ : Fin (N + 1)) =
              (⟨N - 1, hNm1⟩ : Fin N).castSucc := by ext; simp
          have hup : T ⟨(Fin.last N).1 - 1, by omega⟩ = S_up := by
            rw [hidx, congrFun hT_init ⟨N - 1, hNm1⟩]; simp [S_up, hN]
          rw [hup] at hres; simpa [c, alpha, hN] using hres
      ext k; refine Fin.lastCases (by simp [hT_last]) (fun j ↦ by simp [congrFun hT_init j]) k

/-- **Discrete global mass conservation**: summing `dx * (S k - S_prev k)` over all `N` control
volumes telescopes the internal upwind fluxes to `tau * (f S_in - f (S ⟨N - 1, _⟩))` for `N > 0`. -/
theorem ccfvmUpwind_mass_conservation {f : ℝ → ℝ} {tau dx S_in : ℝ}
    (htau : tau ≠ 0) (hdx : dx ≠ 0) :
    ∀ {N : ℕ} {S_prev S : Fin N → ℝ},
      (∀ k : Fin N, ccfvmUpwindResidual f tau dx S_in S_prev S k = 0) →
      ∑ k : Fin N, dx * (S k - S_prev k) =
        if h : 0 < N then tau * (f S_in - f (S ⟨N - 1, by omega⟩)) else 0
  | 0, _, _, _ => by simp
  | N + 1, S_prev, S, hsol => by
    rw [Fin.sum_univ_castSucc]
    have hcell : ∀ k : Fin (N + 1),
        dx * (S k - S_prev k) =
          tau * (f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩) - f (S k)) := fun k ↦ by
      have hres := hsol k; rw [ccfvmUpwindResidual_def] at hres
      have hmul : (tau * dx) * ((S k - S_prev k) / tau +
          (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) / dx) = 0 := by
        rw [hres, mul_zero]
      have hsimp : dx * (S k - S_prev k) +
          tau * (f (S k) - f (if k.1 = 0 then S_in else S ⟨k.1 - 1, by omega⟩)) = 0 := by
        convert hmul using 1; field_simp [htau, hdx]
      linarith
    have ih := ccfvmUpwind_mass_conservation htau hdx
      (S_prev := fun j : Fin N ↦ S_prev j.castSucc) (S := fun j : Fin N ↦ S j.castSucc)
      (fun j ↦ by
        have hj_lt : j.1 < N := j.2
        have hres := hsol j.castSucc; rw [ccfvmUpwindResidual_def] at hres ⊢
        by_cases hj : j.1 = 0
        · simpa [hj] using hres
        · have hidx : (⟨j.castSucc.1 - 1, by omega⟩ : Fin (N + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin N).castSucc := by ext; simp
          simpa [hj, hidx] using hres)
    rw [ih, hcell (Fin.last N)]
    by_cases hN : N = 0
    · subst hN; simp
    · have hpos : 0 < N := Nat.pos_of_ne_zero hN
      have hcast : (⟨N - 1, by omega⟩ : Fin N).castSucc = ⟨N - 1, by omega⟩ := rfl
      have hlast : Fin.last N = ⟨N, Nat.lt_succ_self N⟩ := rfl
      simp only [hpos, ↓reduceDIte, Nat.zero_lt_succ, hN, ↓reduceIte,
        add_tsub_cancel_right, hcast, hlast]
      ring

/-- **Componentwise comparison / monotonicity principle**: if `S_in ≤ S_in'` and
`S_prev k ≤ S_prev' k` for all `k`, then the corresponding `[0, 1]`-valued CCFVM solutions satisfy
`S k ≤ S' k` in every cell `k`. -/
theorem ccfvmUpwind_comparison {N : ℕ} {f : ℝ → ℝ} {tau dx S_in S_in' : ℝ}
    (htau : 0 < tau) (hdx : 0 < dx) (hf_mono : MonotoneOn f (Icc 0 1))
    (hSin_le : S_in ≤ S_in') (hSin : S_in ∈ Icc (0 : ℝ) 1) (hSin' : S_in' ∈ Icc (0 : ℝ) 1)
    {S_prev S_prev' S S' : Fin N → ℝ}
    (hprev_le : ∀ k : Fin N, S_prev k ≤ S_prev' k)
    (hsol : ∀ k : Fin N, S k ∈ Icc (0 : ℝ) 1 ∧ ccfvmUpwindResidual f tau dx S_in S_prev S k = 0)
    (hsol' : ∀ k : Fin N, S' k ∈ Icc (0 : ℝ) 1 ∧
      ccfvmUpwindResidual f tau dx S_in' S_prev' S' k = 0)
    (k : Fin N) : S k ≤ S' k := by
  obtain ⟨m, hm⟩ := k; revert hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let k : Fin N := ⟨m, hm⟩
    let up : ℝ := if m = 0 then S_in else S ⟨m - 1, by omega⟩
    let up' : ℝ := if m = 0 then S_in' else S' ⟨m - 1, by omega⟩
    have hup_mem : up ∈ Icc (0 : ℝ) 1 := by
      dsimp [up]; split_ifs with hm0; · exact hSin
      · exact (hsol ⟨m - 1, by omega⟩).1
    have hup'_mem : up' ∈ Icc (0 : ℝ) 1 := by
      dsimp [up']; split_ifs with hm0; · exact hSin'
      · exact (hsol' ⟨m - 1, by omega⟩).1
    have hup_le : up ≤ up' := by
      dsimp [up, up']; split_ifs with hm0; · exact hSin_le
      · exact ih (m - 1) (by omega) (by omega)
    have hc : 0 ≤ tau / dx := div_nonneg htau.le hdx.le
    exact cellImplicitRoot_le_of_le hc hf_mono
      (add_le_add (hprev_le k) (mul_le_mul_of_nonneg_left (hf_mono hup_mem hup'_mem hup_le) hc))
      (hsol k).1 (hsol' k).1
      ((ccfvmUpwindResidual_eq_zero_iff htau.ne' hdx.ne' S_prev S k).mp (hsol k).2)
      ((ccfvmUpwindResidual_eq_zero_iff htau.ne' hdx.ne' S_prev' S' k).mp (hsol' k).2)

end WellPosedness

/-! ### 3. Exact Lower-Bidiagonal Newton Step and Jacobian System -/

section BidiagonalNewton

/-- Recursive forward-substitution Newton increment `ΔS_m` (`m = 0, …, N - 1`) solving the
lower-bidiagonal Jacobian system `J(S) ΔS = -F(S)`. -/
@[expose] def ccfvmNewtonIncrement {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) : ℕ → ℝ
  | 0 =>
    if h : 0 < N then
      (-ccfvmUpwindResidual f tau dx S_in S_prev S ⟨0, h⟩) /
        (1 / tau + deriv f (S ⟨0, h⟩) / dx)
    else 0
  | m + 1 =>
    if h : m + 1 < N then
      (-ccfvmUpwindResidual f tau dx S_in S_prev S ⟨m + 1, h⟩ +
          (deriv f (S ⟨m, by omega⟩) / dx) *
            ccfvmNewtonIncrement f tau dx S_in S_prev S m) /
        (1 / tau + deriv f (S ⟨m + 1, h⟩) / dx)
    else 0

@[simp, grind =] theorem ccfvmNewtonIncrement_zero {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (h0 : 0 < N) :
    ccfvmNewtonIncrement f tau dx S_in S_prev S 0 =
      (-ccfvmUpwindResidual f tau dx S_in S_prev S ⟨0, h0⟩) /
        (1 / tau + deriv f (S ⟨0, h0⟩) / dx) := by simp [ccfvmNewtonIncrement, h0]

@[simp, grind =] theorem ccfvmNewtonIncrement_succ {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (m : ℕ) (hm : m + 1 < N) :
    ccfvmNewtonIncrement f tau dx S_in S_prev S (m + 1) =
      (-ccfvmUpwindResidual f tau dx S_in S_prev S ⟨m + 1, hm⟩ +
          (deriv f (S ⟨m, by omega⟩) / dx) *
            ccfvmNewtonIncrement f tau dx S_in S_prev S m) /
        (1 / tau + deriv f (S ⟨m + 1, hm⟩) / dx) := by simp [ccfvmNewtonIncrement, hm]

/-- Lower-bidiagonal Newton update `S ↦ S + ΔS` for the coupled CCFVM system. -/
@[expose] def ccfvmNewtonStep {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) : ℝ :=
  S k + ccfvmNewtonIncrement f tau dx S_in S_prev S k.1

theorem ccfvmNewtonStep_def {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) :
    ccfvmNewtonStep f tau dx S_in S_prev S k =
      S k + ccfvmNewtonIncrement f tau dx S_in S_prev S k.1 := rfl

/-- Sequence of coupled CCFVM Newton iterates starting from initial guess `S₀ : Fin N → ℝ`. -/
@[expose] def ccfvmNewtonIter {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S₀ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => S₀
  | m + 1 => ccfvmNewtonStep f tau dx S_in S_prev (ccfvmNewtonIter f tau dx S_in S_prev S₀ m)

@[simp, grind =] theorem ccfvmNewtonIter_zero {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S₀ : Fin N → ℝ) : ccfvmNewtonIter f tau dx S_in S_prev S₀ 0 = S₀ := rfl

@[simp, grind =] theorem ccfvmNewtonIter_succ {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S₀ : Fin N → ℝ) (m : ℕ) :
    ccfvmNewtonIter f tau dx S_in S_prev S₀ (m + 1) =
      ccfvmNewtonStep f tau dx S_in S_prev (ccfvmNewtonIter f tau dx S_in S_prev S₀ m) := rfl

/-- Verification that `ccfvmNewtonIncrement` solves the exact lower-bidiagonal linear system
`J(S) ΔS = -F(S)` row by row whenever the diagonal Jacobian entries are nonzero. -/
theorem ccfvmNewtonIncrement_spec {N : ℕ} {f : ℝ → ℝ} {tau dx S_in : ℝ}
    {S_prev S : Fin N → ℝ} (hdiag : ∀ k : Fin N, 1 / tau + deriv f (S k) / dx ≠ 0) :
    (∀ h0 : 0 < N,
      (1 / tau + deriv f (S ⟨0, h0⟩) / dx) *
          ccfvmNewtonIncrement f tau dx S_in S_prev S 0 =
        -ccfvmUpwindResidual f tau dx S_in S_prev S ⟨0, h0⟩) ∧
    (∀ (m : ℕ) (hm : m + 1 < N),
      -(deriv f (S ⟨m, by omega⟩) / dx) * ccfvmNewtonIncrement f tau dx S_in S_prev S m +
        (1 / tau + deriv f (S ⟨m + 1, hm⟩) / dx) *
          ccfvmNewtonIncrement f tau dx S_in S_prev S (m + 1) =
        -ccfvmUpwindResidual f tau dx S_in S_prev S ⟨m + 1, hm⟩) := by
  refine ⟨fun h0 ↦ ?_, fun m hm ↦ ?_⟩
  · rw [ccfvmNewtonIncrement_zero _ _ _ _ _ _ h0, mul_div_cancel₀ _ (hdiag ⟨0, h0⟩)]
  · rw [ccfvmNewtonIncrement_succ _ _ _ _ _ _ m hm, mul_div_cancel₀ _ (hdiag ⟨m + 1, hm⟩)]; ring

/-- When every diagonal Jacobian entry `1 / tau + deriv f (S k) / dx` is nonzero, `S` is a fixed
point of `ccfvmNewtonStep` if and only if `S` solves the coupled CCFVM residual system. -/
theorem ccfvmNewtonStep_eq_self_iff {N : ℕ} {f : ℝ → ℝ} {tau dx S_in : ℝ}
    {S_prev S : Fin N → ℝ} (hdiag : ∀ k : Fin N, 1 / tau + deriv f (S k) / dx ≠ 0) :
    ccfvmNewtonStep f tau dx S_in S_prev S = S ↔
      ∀ k : Fin N, ccfvmUpwindResidual f tau dx S_in S_prev S k = 0 := by
  obtain ⟨hrow0, hrowS⟩ := ccfvmNewtonIncrement_spec (S_in := S_in) (S_prev := S_prev) hdiag
  constructor
  · intro hfix
    have hinc : ∀ k : Fin N, ccfvmNewtonIncrement f tau dx S_in S_prev S k.1 = 0 := fun k ↦ by
      have hk := congrFun hfix k; rw [ccfvmNewtonStep_def, add_eq_left] at hk; exact hk
    rintro ⟨_ | m, hk⟩
    · have h0 := hrow0 hk; rw [hinc ⟨0, hk⟩, mul_zero] at h0; linarith
    · have hm := hrowS m hk
      rw [hinc ⟨m, by omega⟩, hinc ⟨m + 1, hk⟩, mul_zero, mul_zero, add_zero] at hm; linarith
  · intro hres
    have hinc : ∀ m : ℕ, ccfvmNewtonIncrement f tau dx S_in S_prev S m = 0 := by
      intro m; induction m with
      | zero =>
        by_cases h0 : 0 < N <;> simp [ccfvmNewtonIncrement, h0, hres]
      | succ m ih =>
        by_cases hm : m + 1 < N <;> simp [ccfvmNewtonIncrement, hm, hres, ih]
    ext k; rw [ccfvmNewtonStep_def, hinc k.1, add_zero]

/-- On the inlet cell `k = 0`, the coupled lower-bidiagonal Newton step coincides identically
with `NumericalAnalysis.HomotopyContinuation.scalarNewtonStep` applied to the scalar residual
`s ↦ (s - S_prev 0) / tau + (f s - f S_in) / dx`. -/
theorem ccfvmNewtonStep_zero_eq_scalarNewtonStep {N : ℕ} {f : ℝ → ℝ} (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (h0 : 0 < N) (hf : DifferentiableAt ℝ f (S ⟨0, h0⟩)) :
    ccfvmNewtonStep f tau dx S_in S_prev S ⟨0, h0⟩ =
      NumericalAnalysis.HomotopyContinuation.scalarNewtonStep
        (fun s ↦ (s - S_prev ⟨0, h0⟩) / tau + (f s - f S_in) / dx) (S ⟨0, h0⟩) := by
  let g₀ : ℝ → ℝ := fun s ↦ (s - S_prev ⟨0, h0⟩) / tau + (f s - f S_in) / dx
  have hg₀ : HasDerivAt g₀ (1 / tau + deriv f (S ⟨0, h0⟩) / dx) (S ⟨0, h0⟩) :=
    (((hasDerivAt_id' (S ⟨0, h0⟩)).sub_const _).div_const tau).add
      ((hf.hasDerivAt.sub_const _).div_const dx)
  rw [ccfvmNewtonStep_def, ccfvmNewtonIncrement_zero _ _ _ _ _ _ h0,
    ccfvmUpwindResidual_zero _ _ _ _ _ _ h0,
    NumericalAnalysis.HomotopyContinuation.scalarNewtonStep_def, hg₀.deriv]
  change S ⟨0, h0⟩ + (-g₀ (S ⟨0, h0⟩)) / (1 / tau + deriv f (S ⟨0, h0⟩) / dx) =
    S ⟨0, h0⟩ - g₀ (S ⟨0, h0⟩) / (1 / tau + deriv f (S ⟨0, h0⟩) / dx)
  ring

end BidiagonalNewton

/-! ### 4. Global Perturbed Scalar Newton and Coupled Multi-Cell Newton Convergence -/

section CoupledNewtonConvergence

private lemma deriv_pos_of_le {g : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) (x : ℝ) : 0 < deriv g x :=
  lt_of_lt_of_le hc₀ (hg_deriv x)

private lemma sub_le_mul_of_deriv_ge {g : ℝ → ℝ} {c₀ : ℝ} (hg_diff : Differentiable ℝ g)
    (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) {x y : ℝ} (hxy : x ≤ y) :
    c₀ * (y - x) ≤ g y - g x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope g hlt hg_diff.continuous.continuousOn
      hg_diff.differentiableOn
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp (hξ ▸ hg_deriv ξ)

private lemma sub_le_mul_of_deriv_le {g : ℝ → ℝ} {L : ℝ} (hg_diff : Differentiable ℝ g)
    {a b : ℝ} (hL : ∀ x ∈ Icc a b, deriv g x ≤ L) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    g y - g x ≤ L * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope g hlt hg_diff.continuous.continuousOn
      hg_diff.differentiableOn
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp
      (hξ ▸ hL ξ ⟨hx.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hy.2⟩)

private lemma existsUnique_root_of_deriv_ge {g : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hg_diff : Differentiable ℝ g) (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) :
    ∃! xStar : ℝ, g xStar = 0 := by
  let a : ℝ := min 0 (-g 0 / c₀)
  let b : ℝ := max 0 (-g 0 / c₀)
  have hga : g a ≤ 0 := by
    have h := sub_le_mul_of_deriv_ge hg_diff hg_deriv (min_le_left 0 (-g 0 / c₀))
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 0 (-g 0 / c₀) : a ≤ -g 0 / c₀) hc₀.le
    rw [mul_div_cancel₀ _ hc₀.ne'] at h1
    have hmul' : c₀ * (0 - a) = -(c₀ * a) := by ring
    linarith
  have hgb : 0 ≤ g b := by
    have h := sub_le_mul_of_deriv_ge hg_diff hg_deriv (le_max_left 0 (-g 0 / c₀))
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (-g 0 / c₀) : -g 0 / c₀ ≤ b) hc₀.le
    rw [mul_div_cancel₀ _ hc₀.ne'] at h1
    have hmul' : c₀ * (b - 0) = c₀ * b := by ring
    linarith
  obtain ⟨xStar, _, hxStar⟩ := intermediate_value_Icc
    ((min_le_left 0 (-g 0 / c₀)).trans (le_max_left 0 (-g 0 / c₀)))
    hg_diff.continuous.continuousOn ⟨hga, hgb⟩
  exact ⟨xStar, hxStar, fun y hy ↦
    (strictMono_of_deriv_pos (deriv_pos_of_le hc₀ hg_deriv)).injective (hy.trans hxStar.symm)⟩

private lemma scalarNewtonStep_sub_root_bounds_convex {g : ℝ → ℝ} {xStar c₀ L a b : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g) (hc₀ : 0 < c₀)
    (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) (hroot : g xStar = 0)
    (hab : a ≤ xStar ∧ xStar ≤ b) (hL : ∀ x ∈ Icc a b, deriv g x ≤ L) :
    (∀ y ∈ Icc xStar b,
      0 ≤ NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g y - xStar ∧
        NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g y - xStar ≤
          (1 - c₀ / L) * (y - xStar)) ∧
    (∀ y ∈ Icc a xStar,
      0 ≤ NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g y - xStar ∧
        NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g y - xStar ≤
          (L / c₀) * (xStar - y)) := by
  have hg_pos := deriv_pos_of_le hc₀ hg_deriv
  have hL_pos : 0 < L := (hc₀.trans_le (hg_deriv xStar)).trans_le (hL xStar ⟨hab.1, hab.2⟩)
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hlow := NumericalAnalysis.HomotopyContinuation.le_scalarNewtonStep_of_convexOn
      hg_conv hg_diff hg_pos hroot y
    have hgy : c₀ * (y - xStar) ≤ g y := by
      simpa [hroot] using sub_le_mul_of_deriv_ge hg_diff hg_deriv hy.1
    have hdiv : (c₀ / L) * (y - xStar) ≤ g y / deriv g y := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hL_pos (hg_pos y)]
      exact mul_le_mul hgy (hL y ⟨hab.1.trans hy.1, hy.2⟩) (hg_pos y).le
        ((mul_nonneg hc₀.le (sub_nonneg.mpr hy.1)).trans hgy)
    refine ⟨sub_nonneg.mpr hlow, ?_⟩
    rw [NumericalAnalysis.HomotopyContinuation.scalarNewtonStep_def]; linarith
  · have hlow := NumericalAnalysis.HomotopyContinuation.le_scalarNewtonStep_of_convexOn
      hg_conv hg_diff hg_pos hroot y
    have hgy : -g y ≤ L * (xStar - y) := by
      simpa [hroot] using sub_le_mul_of_deriv_le hg_diff hL ⟨hy.1, hy.2.trans hab.2⟩
        ⟨hab.1, hab.2⟩ hy.2
    have hdiv : -(g y / deriv g y) ≤ (L / c₀) * (xStar - y) := by
      rw [← neg_div, div_mul_eq_mul_div, div_le_div_iff₀ (hg_pos y) hc₀]
      exact mul_le_mul hgy (hg_deriv y) hc₀.le (mul_nonneg hL_pos.le (sub_nonneg.mpr hy.2))
    have hyx : y - xStar ≤ 0 := sub_nonpos.mpr hy.2
    refine ⟨sub_nonneg.mpr hlow, ?_⟩
    rw [NumericalAnalysis.HomotopyContinuation.scalarNewtonStep_def]; linarith

/-- **Geometric convergence of perturbed convex scalar Newton**: if `g : ℝ → ℝ` is convex and
differentiable with `0 < c₀ ≤ deriv g x` everywhere, `g xStar = 0`, and
`x (m + 1) = scalarNewtonStep g (x m) + eps m` with `|eps m| ≤ A * ρ ^ m` (`0 ≤ ρ < 1`), then
`x m → xStar` and `|x m - xStar| ≤ C * r ^ m` for some `C ≥ 0` and `0 ≤ r < 1`. -/
theorem geometric_perturbedScalarNewtonIter_of_convexOn {g : ℝ → ℝ} {xStar c₀ A ρ : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g) (hc₀ : 0 < c₀)
    (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) (hroot : g xStar = 0)
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x eps : ℕ → ℝ}
    (hstep : ∀ m : ℕ, x (m + 1) =
      NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x m) + eps m)
    (heps : ∀ m : ℕ, |eps m| ≤ A * ρ ^ m) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      (∀ m : ℕ, |x m - xStar| ≤ C * r ^ m) ∧ Tendsto x atTop (nhds xStar) := by
  have hg_pos := deriv_pos_of_le hc₀ hg_deriv
  have heps_bound : ∀ m : ℕ, |eps m| ≤ A := fun m ↦
    (heps m).trans (mul_le_of_le_one_right hA (pow_le_one₀ hρ0 hρ1.le))
  have hx_lower : ∀ m : ℕ, xStar - A ≤ x (m + 1) := fun m ↦ by
    have hN := NumericalAnalysis.HomotopyContinuation.le_scalarNewtonStep_of_convexOn
      hg_conv hg_diff hg_pos hroot (x m)
    have h1 := (abs_le.mp (heps_bound m)).1
    rw [hstep m]; linarith
  let K₀ : ℝ := max 0 (-g (xStar - A) / c₀)
  let B : ℝ := max (x 1 - xStar) K₀ + A / (1 - ρ)
  have hK₀ : 0 ≤ K₀ := le_max_left _ _
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hB_nonneg : 0 ≤ B := add_nonneg (hK₀.trans (le_max_right _ _)) (div_nonneg hA h1mρ.le)
  have hx_upper : ∀ k : ℕ, x (k + 1) - xStar ≤
      max (x 1 - xStar) K₀ + A * (1 - ρ ^ k) / (1 - ρ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hNk : NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x (k + 1)) - xStar ≤
          max (x (k + 1) - xStar) K₀ := by
        rcases le_or_gt (x (k + 1)) xStar with hle | hgt
        · have hg_nonpos : g (xStar - A) ≤ 0 := by
            rw [← hroot]; exact (strictMono_of_deriv_pos hg_pos).monotone (by linarith)
          have hgy : -g (x (k + 1)) ≤ -g (xStar - A) :=
            neg_le_neg ((strictMono_of_deriv_pos hg_pos).monotone (hx_lower k))
          have hdiv : -(g (x (k + 1)) / deriv g (x (k + 1))) ≤ -g (xStar - A) / c₀ := by
            rw [← neg_div, div_le_div_iff₀ (hg_pos _) hc₀]
            exact mul_le_mul hgy (hg_deriv _) hc₀.le (neg_nonneg.mpr hg_nonpos)
          rw [NumericalAnalysis.HomotopyContinuation.scalarNewtonStep_def]
          exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
        · have hdiv : 0 ≤ g (x (k + 1)) / deriv g (x (k + 1)) :=
            div_nonneg (hroot ▸ (strictMono_of_deriv_pos hg_pos).monotone hgt.le) (hg_pos _).le
          rw [NumericalAnalysis.HomotopyContinuation.scalarNewtonStep_def]
          exact le_trans (by linarith) (le_max_left _ _)
      have hmax_le : max (x (k + 1) - xStar) K₀ ≤
          max (x 1 - xStar) K₀ + A * (1 - ρ ^ k) / (1 - ρ) :=
        max_le ih (by
          have hgeom : 0 ≤ A * (1 - ρ ^ k) / (1 - ρ) :=
            div_nonneg (mul_nonneg hA (sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1.le))) h1mρ.le
          linarith [le_max_right (x 1 - xStar) K₀])
      have heps_k : eps (k + 1) ≤ A * ρ ^ k :=
        (abs_le.mp (heps (k + 1))).2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ k)) hA)
      have hstep_k : x (k + 2) - xStar =
          (NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x (k + 1)) - xStar) +
            eps (k + 1) := by rw [hstep (k + 1)]; ring
      have hgeom_step : A * (1 - ρ ^ k) / (1 - ρ) + A * ρ ^ k =
          A * (1 - ρ ^ (k + 1)) / (1 - ρ) := by field_simp [h1mρ.ne']; ring
      linarith
  have hx_mem_Icc : ∀ k : ℕ, x (k + 1) ∈ Icc (xStar - A) (xStar + B) := fun k ↦ by
    refine ⟨hx_lower k, ?_⟩
    have h1 := hx_upper k
    have hgeom : A * (1 - ρ ^ k) / (1 - ρ) ≤ A / (1 - ρ) := by
      rw [div_le_div_iff_of_pos_right h1mρ]
      exact (mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) (pow_nonneg hρ0 k)) hA).trans_eq
        (mul_one A)
    dsimp [B]; linarith
  let L : ℝ := deriv g (xStar + B)
  have hderiv_mono : Monotone (deriv g) :=
    monotoneOn_univ.mp (hg_conv.monotoneOn_deriv fun z _ ↦ hg_diff z)
  have hx_le_B : xStar ≤ xStar + B := by linarith
  have hAx_le_x : xStar - A ≤ xStar := by linarith
  have hL_pos : 0 < L := (hc₀.trans_le (hg_deriv xStar)).trans_le (hderiv_mono hx_le_B)
  obtain ⟨hright, hleft⟩ := scalarNewtonStep_sub_root_bounds_convex hg_conv hg_diff hc₀ hg_deriv
    hroot ⟨hAx_le_x, hx_le_B⟩ (fun _ hz ↦ hderiv_mono hz.2)
  let q : ℝ := 1 - c₀ / L
  have hq0 : 0 ≤ q :=
    sub_nonneg.mpr ((div_le_one hL_pos).mpr ((hg_deriv xStar).trans (hderiv_mono hx_le_B)))
  have hq1 : q < 1 := sub_lt_self _ (div_pos hc₀ hL_pos)
  let r : ℝ := (1 + max q ρ) / 2
  have hmax_lt : max q ρ < 1 := max_lt hq1 hρ1
  have hr_pos : 0 < r := by
    have : 0 ≤ max q ρ := le_trans hq0 (le_max_left _ _); dsimp [r]; linarith
  have hqr : q < r := by have : q ≤ max q ρ := le_max_left _ _; dsimp [r]; linarith
  have hρr : ρ ≤ r := by have : ρ ≤ max q ρ := le_max_right _ _; dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hN_bound : ∀ k : ℕ,
      NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x (k + 1)) - xStar ≤
        q * |x (k + 1) - xStar| + (L / c₀) * A * ρ ^ k := fun k ↦ by
    rcases le_or_gt (x (k + 1)) xStar with hle | hgt
    · obtain ⟨_, hle_bound⟩ := hleft (x (k + 1)) ⟨(hx_mem_Icc k).1, hle⟩
      have hx_le : xStar - x (k + 1) ≤ A * ρ ^ k := by
        have h1 := (abs_le.mp (heps k)).1
        have hN := NumericalAnalysis.HomotopyContinuation.le_scalarNewtonStep_of_convexOn
          hg_conv hg_diff hg_pos hroot (x k)
        rw [hstep k]; linarith
      have hmul : (L / c₀) * (xStar - x (k + 1)) ≤ (L / c₀) * A * ρ ^ k := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx_le (div_nonneg hL_pos.le hc₀.le)
      have hq_nonneg : 0 ≤ q * |x (k + 1) - xStar| := mul_nonneg hq0 (abs_nonneg _)
      linarith
    · obtain ⟨_, hge_bound⟩ := hright (x (k + 1)) ⟨hgt.le, (hx_mem_Icc k).2⟩
      have habs_eq : |x (k + 1) - xStar| = x (k + 1) - xStar := abs_of_pos (sub_pos.mpr hgt)
      rw [habs_eq]
      have hnonneg : 0 ≤ (L / c₀) * A * ρ ^ k :=
        mul_nonneg (mul_nonneg (div_nonneg hL_pos.le hc₀.le) hA) (pow_nonneg hρ0 k)
      linarith
  let M_const : ℝ := ((L / c₀) * A + A) / (r - q)
  have hM_nonneg : 0 ≤ M_const :=
    div_nonneg (add_nonneg (mul_nonneg (div_nonneg hL_pos.le hc₀.le) hA) hA) (sub_pos.mpr hqr).le
  let B₁ : ℝ := |x 1 - xStar| + M_const
  have hbound_succ : ∀ k : ℕ, |x (k + 1) - xStar| ≤ B₁ * r ^ k := by
    intro k; induction k with
    | zero => simp [B₁, hM_nonneg]
    | succ k ih =>
      have hN0 := NumericalAnalysis.HomotopyContinuation.le_scalarNewtonStep_of_convexOn
        hg_conv hg_diff hg_pos hroot (x (k + 1))
      have habs : |x (k + 2) - xStar| ≤
          (NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x (k + 1)) - xStar) +
            |eps (k + 1)| := by
        calc
          |x (k + 2) - xStar|
              = |(NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x (k + 1)) - xStar) +
                  eps (k + 1)| := by rw [hstep (k + 1)]; ring_nf
          _ ≤ |NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x (k + 1)) - xStar| +
                |eps (k + 1)| := abs_add_le _ _
          _ = (NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x (k + 1)) - xStar) +
                |eps (k + 1)| := by rw [abs_of_nonneg (sub_nonneg.mpr hN0)]
      have heps_k : |eps (k + 1)| ≤ A * ρ ^ k :=
        (heps (k + 1)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ k)) hA)
      have hρ_le_r : ρ ^ k ≤ r ^ k := pow_le_pow_left₀ hρ0 hρr k
      have hM_step : q * B₁ + ((L / c₀) * A + A) ≤ B₁ * r := by
        have h1 : q * M_const + ((L / c₀) * A + A) = M_const * r := by
          dsimp [M_const]; field_simp [(sub_pos.mpr hqr).ne']; ring
        have h2 : q * |x 1 - xStar| ≤ |x 1 - xStar| * r := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hqr.le (abs_nonneg _)
        dsimp [B₁]; linarith
      calc
        |x (k + 2) - xStar|
            ≤ q * |x (k + 1) - xStar| + ((L / c₀) * A + A) * ρ ^ k := by linarith [hN_bound k]
        _ ≤ q * (B₁ * r ^ k) + ((L / c₀) * A + A) * r ^ k := by gcongr
        _ = (q * B₁ + ((L / c₀) * A + A)) * r ^ k := by ring
        _ ≤ (B₁ * r) * r ^ k := mul_le_mul_of_nonneg_right hM_step (pow_nonneg hr_pos.le k)
        _ = B₁ * r ^ (k + 1) := by ring
  let C : ℝ := max (|x 0 - xStar|) (B₁ / r)
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmain : ∀ m : ℕ, |x m - xStar| ≤ C * r ^ m := by
    intro m; rcases m with _ | j
    · simp [C]
    · calc
        |x (j + 1) - xStar| ≤ B₁ * r ^ j := hbound_succ j
        _ = (B₁ / r) * r ^ (j + 1) := by
            rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hr_pos.ne']
        _ ≤ C * r ^ (j + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le (j + 1))
  refine ⟨C, r, hC_nonneg, hr_pos.le, hr1, hmain, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by simpa [Real.norm_eq_abs] using hmain m)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr1).const_mul C)

/-- Convergence corollary for perturbed convex scalar Newton iteration. -/
theorem tendsto_perturbedScalarNewtonIter_of_convexOn {g : ℝ → ℝ} {xStar c₀ A ρ : ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g) (hc₀ : 0 < c₀)
    (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) (hroot : g xStar = 0)
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x eps : ℕ → ℝ}
    (hstep : ∀ m : ℕ, x (m + 1) =
      NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x m) + eps m)
    (heps : ∀ m : ℕ, |eps m| ≤ A * ρ ^ m) :
    Tendsto x atTop (nhds xStar) := by
  obtain ⟨_, _, _, _, _, _, ht⟩ :=
    geometric_perturbedScalarNewtonIter_of_convexOn hg_conv hg_diff hc₀ hg_deriv hroot
      hA hρ0 hρ1 hstep heps
  exact ht

private lemma hasDerivAt_dual_neg {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g) (x : ℝ) :
    HasDerivAt (fun y ↦ -g (-y)) (deriv g (-x)) x := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := by convert (hasDerivAt_id' x).neg using 1
  have hcomp : HasDerivAt (fun y ↦ g (-y)) (deriv g (-x) * (-1)) x :=
    (hg_diff (-x)).hasDerivAt.comp x hneg
  convert hcomp.neg using 1; ring

private lemma concave_dual_convex_ge {g : ℝ → ℝ} {c₀ : ℝ} (hg_conc : ConcaveOn ℝ univ g)
    (hg_diff : Differentiable ℝ g) (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) :
    ConvexOn ℝ univ (fun y ↦ -g (-y)) ∧ Differentiable ℝ (fun y ↦ -g (-y)) ∧
      (∀ y : ℝ, c₀ ≤ deriv (fun z ↦ -g (-z)) y) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun x ↦ (hasDerivAt_dual_neg hg_diff x).differentiableAt,
    fun x ↦ by rw [(hasDerivAt_dual_neg hg_diff x).deriv]; exact hg_deriv (-x)⟩
  have h := hg_conc.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [show -(a * x + b * y) = a * (-x) + b * (-y) by ring]; linarith

private lemma scalarNewtonStep_dual_neg {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g) (x : ℝ) :
    NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g x =
      -NumericalAnalysis.HomotopyContinuation.scalarNewtonStep (fun y ↦ -g (-y)) (-x) := by
  rw [NumericalAnalysis.HomotopyContinuation.scalarNewtonStep_def,
    NumericalAnalysis.HomotopyContinuation.scalarNewtonStep_def,
    (hasDerivAt_dual_neg hg_diff (-x)).deriv]
  simp only [neg_neg]; ring

/-- **Geometric convergence of perturbed concave scalar Newton**: dual to
`geometric_perturbedScalarNewtonIter_of_convexOn` under `y ↦ -g(-y)`. -/
theorem geometric_perturbedScalarNewtonIter_of_concaveOn {g : ℝ → ℝ} {xStar c₀ A ρ : ℝ}
    (hg_conc : ConcaveOn ℝ univ g) (hg_diff : Differentiable ℝ g) (hc₀ : 0 < c₀)
    (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) (hroot : g xStar = 0)
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x eps : ℕ → ℝ}
    (hstep : ∀ m : ℕ, x (m + 1) =
      NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x m) + eps m)
    (heps : ∀ m : ℕ, |eps m| ≤ A * ρ ^ m) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      (∀ m : ℕ, |x m - xStar| ≤ C * r ^ m) ∧ Tendsto x atTop (nhds xStar) := by
  obtain ⟨hconv, hdiff', hderiv'⟩ := concave_dual_convex_ge hg_conc hg_diff hg_deriv
  have hstep' : ∀ m : ℕ, (-x (m + 1)) =
      NumericalAnalysis.HomotopyContinuation.scalarNewtonStep (fun y ↦ -g (-y)) (-x m) +
        (-eps m) := fun m ↦ by
    rw [hstep m, scalarNewtonStep_dual_neg hg_diff (x m)]; ring
  obtain ⟨C, r, hC, hr0, hr1, hbound, ht⟩ :=
    geometric_perturbedScalarNewtonIter_of_convexOn hconv hdiff' hc₀ hderiv'
      (xStar := -xStar) (by simp [hroot]) hA hρ0 hρ1
      (x := fun m ↦ -x m) (eps := fun m ↦ -eps m) hstep' (fun m ↦ by simpa using heps m)
  refine ⟨C, r, hC, hr0, hr1, fun m ↦ ?_, ?_⟩
  · have hb := hbound m
    rwa [show -x m - -xStar = -(x m - xStar) by ring, abs_neg] at hb
  · simpa only [neg_neg] using ht.neg

/-- Convergence corollary for perturbed concave scalar Newton iteration. -/
theorem tendsto_perturbedScalarNewtonIter_of_concaveOn {g : ℝ → ℝ} {xStar c₀ A ρ : ℝ}
    (hg_conc : ConcaveOn ℝ univ g) (hg_diff : Differentiable ℝ g) (hc₀ : 0 < c₀)
    (hg_deriv : ∀ x : ℝ, c₀ ≤ deriv g x) (hroot : g xStar = 0)
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x eps : ℕ → ℝ}
    (hstep : ∀ m : ℕ, x (m + 1) =
      NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x m) + eps m)
    (heps : ∀ m : ℕ, |eps m| ≤ A * ρ ^ m) :
    Tendsto x atTop (nhds xStar) := by
  obtain ⟨_, _, _, _, _, _, ht⟩ :=
    geometric_perturbedScalarNewtonIter_of_concaveOn hg_conc hg_diff hc₀ hg_deriv hroot
      hA hρ0 hρ1 hstep heps
  exact ht

/-- **Global existence and uniqueness of discrete CCFVM solution on `ℝ^N`** for any
differentiable flux `f : ℝ → ℝ` with `0 ≤ deriv f x` everywhere and any `tau, dx > 0`. -/
theorem existsUnique_global_ccfvmUpwind_sol {f : ℝ → ℝ} {tau dx S_in : ℝ}
    (htau : 0 < tau) (hdx : 0 < dx) (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, 0 ≤ deriv f x) :
    ∀ {N : ℕ} (S_prev : Fin N → ℝ),
      ∃! SStar : Fin N → ℝ, ∀ k : Fin N, ccfvmUpwindResidual f tau dx S_in S_prev SStar k = 0
  | 0, _ => ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun _ _ ↦ funext fun k ↦ Fin.elim0 k⟩
  | N + 1, S_prev => by
    obtain ⟨S', hS'_sol, hS'_uniq⟩ :=
      existsUnique_global_ccfvmUpwind_sol htau hdx hf_diff hf_deriv
        (fun j : Fin N ↦ S_prev j.castSucc)
    let S_up : ℝ :=
      if hN : N = 0 then S_in else S' ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hN) zero_lt_one⟩
    let gN : ℝ → ℝ := fun s ↦ (s - S_prev (Fin.last N)) / tau + (f s - f S_up) / dx
    have hgN_diff : Differentiable ℝ gN :=
      ((differentiable_id.sub_const _).div_const tau).add ((hf_diff.sub_const _).div_const dx)
    have hgN_deriv : ∀ s : ℝ, 1 / tau ≤ deriv gN s := fun s ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - S_prev (Fin.last N)) / tau) (1 / tau) s :=
        ((hasDerivAt_id' s).sub_const _).div_const tau
      have h2 : HasDerivAt (fun y : ℝ ↦ (f y - f S_up) / dx) (deriv f s / dx) s :=
        ((hf_diff s).hasDerivAt.sub_const _).div_const dx
      rw [show deriv gN s = 1 / tau + deriv f s / dx from (h1.add h2).deriv]
      have hnonneg : 0 ≤ deriv f s / dx := div_nonneg (hf_deriv s) hdx.le
      linarith
    obtain ⟨sN, hsN_root, hsN_uniq⟩ :=
      existsUnique_root_of_deriv_ge (div_pos zero_lt_one htau) hgN_diff hgN_deriv
    refine ⟨Fin.snoc S' sN, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · rw [ccfvmUpwindResidual_def, Fin.snoc_last, upwind_snoc_last]; exact hsN_root
      · intro j
        rw [ccfvmUpwindResidual_def, Fin.snoc_castSucc, upwind_snoc_castSucc]; exact hS'_sol j
    · intro T hT
      have hT_init : (fun j : Fin N ↦ T j.castSucc) = S' := by
        refine hS'_uniq (fun j ↦ T j.castSucc) fun j ↦ ?_
        have hj_lt : j.1 < N := j.2
        have hres := hT j.castSucc; rw [ccfvmUpwindResidual_def] at hres ⊢
        by_cases hj : j.1 = 0
        · simpa [hj] using hres
        · have hidx : (⟨j.castSucc.1 - 1, by omega⟩ : Fin (N + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin N).castSucc := by ext; simp
          simpa [hj, hidx] using hres
      have hT_last : T (Fin.last N) = sN := by
        refine hsN_uniq (T (Fin.last N)) ?_
        have hres := hT (Fin.last N); rw [ccfvmUpwindResidual_def] at hres
        by_cases hN : N = 0
        · subst hN; simpa [gN, S_up] using hres
        · have hNm1 : N - 1 < N := Nat.sub_lt (Nat.pos_of_ne_zero hN) zero_lt_one
          have hidx : (⟨(Fin.last N).1 - 1, by omega⟩ : Fin (N + 1)) =
              (⟨N - 1, hNm1⟩ : Fin N).castSucc := by ext; simp
          have hup : T ⟨(Fin.last N).1 - 1, by omega⟩ = S_up := by
            rw [hidx, congrFun hT_init ⟨N - 1, hNm1⟩]; simp [S_up, hN]
          rw [hup] at hres; simpa [gN, hN] using hres
      ext k; refine Fin.lastCases (by simp [hT_last]) (fun j ↦ by simp [congrFun hT_init j]) k

private lemma convexOn_cellResidual {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {tau dx : ℝ} (hdx : 0 < dx) (s_prev f_up : ℝ) :
    ConvexOn ℝ univ (fun s : ℝ ↦ (s - s_prev) / tau + (f s - f_up) / dx) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hf := hf_conv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hf ⊢
  have hlin : (a * x + b * y - s_prev) / tau =
      a * ((x - s_prev) / tau) + b * ((y - s_prev) / tau) := by
    calc (a * x + b * y - s_prev) / tau = (a * x + b * y - (a + b) * s_prev) / tau := by
          rw [hab, one_mul]
      _ = a * ((x - s_prev) / tau) + b * ((y - s_prev) / tau) := by ring
  have hflux : (f (a * x + b * y) - f_up) / dx ≤
      a * ((f x - f_up) / dx) + b * ((f y - f_up) / dx) := by
    rw [div_le_iff₀ hdx]
    calc f (a * x + b * y) - f_up ≤ (a * f x + b * f y) - (a + b) * f_up := by
          rw [hab, one_mul]; linarith
      _ = (a * ((f x - f_up) / dx) + b * ((f y - f_up) / dx)) * dx := by
          field_simp [hdx.ne']; ring
  linarith

private lemma abs_sub_le_of_convex_deriv_nonneg {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) (hf_deriv : ∀ x : ℝ, 0 ≤ deriv f x)
    {yStar Cj y : ℝ} (hyStar : yStar ∈ Icc (yStar - Cj) (yStar + Cj))
    (hy : y ∈ Icc (yStar - Cj) (yStar + Cj)) :
    |f y - f yStar| ≤ deriv f (yStar + Cj) * |y - yStar| := by
  have hL_Icc : ∀ z ∈ Icc (yStar - Cj) (yStar + Cj), deriv f z ≤ deriv f (yStar + Cj) :=
    fun _ hz ↦ (monotoneOn_univ.mp (hf_conv.monotoneOn_deriv fun z _ ↦ hf_diff z)) hz.2
  rcases le_or_gt y yStar with hle | hgt
  · have hsub := sub_le_mul_of_deriv_le hf_diff hL_Icc hy hyStar hle
    have hnonpos : f y - f yStar ≤ 0 :=
      sub_nonpos.mpr ((monotone_of_deriv_nonneg hf_diff hf_deriv) hle)
    rw [abs_of_nonpos hnonpos, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  · have hsub := sub_le_mul_of_deriv_le hf_diff hL_Icc hyStar hy hgt.le
    have hnonneg : 0 ≤ f y - f yStar :=
      sub_nonneg.mpr ((monotone_of_deriv_nonneg hf_diff hf_deriv) hgt.le)
    rw [abs_of_nonneg hnonneg, abs_of_pos (sub_pos.mpr hgt)]
    exact hsub

/-- **Unconditional coupled multi-cell Newton convergence (convex flux)**: for any `N`, any
`tau, dx > 0`, and any differentiable convex flux `f : ℝ → ℝ` with `0 ≤ deriv f x` everywhere,
the lower-bidiagonal Newton iterates `ccfvmNewtonIter f tau dx S_in S_prev S₀ m k` converge
geometrically to the exact discrete solution `SStar k` in every cell `k` from any initial guess
`S₀ : Fin N → ℝ`. -/
theorem tendsto_ccfvmNewtonIter_of_convexOn {N : ℕ} {f : ℝ → ℝ} {tau dx S_in : ℝ}
    (htau : 0 < tau) (hdx : 0 < dx) (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, 0 ≤ deriv f x) (S_prev S₀ SStar : Fin N → ℝ)
    (hsol : ∀ k : Fin N, ccfvmUpwindResidual f tau dx S_in S_prev SStar k = 0) (k : Fin N) :
    Tendsto (fun m : ℕ ↦ ccfvmNewtonIter f tau dx S_in S_prev S₀ m k) atTop (nhds (SStar k)) := by
  suffices hgeom : ∀ (j : ℕ) (hj : j < N), ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      (∀ m : ℕ, |ccfvmNewtonIter f tau dx S_in S_prev S₀ m ⟨j, hj⟩ - SStar ⟨j, hj⟩| ≤ C * r ^ m) ∧
      Tendsto (fun m : ℕ ↦ ccfvmNewtonIter f tau dx S_in S_prev S₀ m ⟨j, hj⟩) atTop
        (nhds (SStar ⟨j, hj⟩)) by
    obtain ⟨_, _, _, _, _, _, ht⟩ := hgeom k.1 k.2; exact ht
  intro j; induction j with
  | zero =>
    intro h0
    let g₀ : ℝ → ℝ := fun s ↦ (s - S_prev ⟨0, h0⟩) / tau + (f s - f S_in) / dx
    have hg₀_diff : Differentiable ℝ g₀ :=
      ((differentiable_id.sub_const _).div_const tau).add ((hf_diff.sub_const _).div_const dx)
    have hg₀_deriv : ∀ s : ℝ, 1 / tau ≤ deriv g₀ s := fun s ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - S_prev ⟨0, h0⟩) / tau) (1 / tau) s :=
        ((hasDerivAt_id' s).sub_const _).div_const tau
      have h2 : HasDerivAt (fun y : ℝ ↦ (f y - f S_in) / dx) (deriv f s / dx) s :=
        ((hf_diff s).hasDerivAt.sub_const _).div_const dx
      rw [show deriv g₀ s = 1 / tau + deriv f s / dx from (h1.add h2).deriv]
      have := div_nonneg (hf_deriv s) hdx.le; linarith
    refine geometric_perturbedScalarNewtonIter_of_convexOn
      (convexOn_cellResidual hf_conv hdx _ _) hg₀_diff
      (div_pos zero_lt_one htau) hg₀_deriv (by simpa [g₀] using hsol ⟨0, h0⟩)
      le_rfl le_rfl zero_lt_one (eps := fun _ ↦ 0) (fun m ↦ ?_) (fun _ ↦ by simp)
    rw [ccfvmNewtonIter_succ, ccfvmNewtonStep_zero_eq_scalarNewtonStep tau dx S_in S_prev _ h0
      (hf_diff _), add_zero]
  | succ j ih =>
    intro hj'
    have hj : j < N := by omega
    obtain ⟨Cj, rj, hCj0, hrj0, hrj1, hbound_j, _⟩ := ih hj
    let y : ℕ → ℝ := fun m ↦ ccfvmNewtonIter f tau dx S_in S_prev S₀ m ⟨j, hj⟩
    let x : ℕ → ℝ := fun m ↦ ccfvmNewtonIter f tau dx S_in S_prev S₀ m ⟨j + 1, hj'⟩
    let yStar : ℝ := SStar ⟨j, hj⟩
    let xStar : ℝ := SStar ⟨j + 1, hj'⟩
    let g : ℝ → ℝ := fun s ↦ (s - S_prev ⟨j + 1, hj'⟩) / tau + (f s - f yStar) / dx
    have hg_diff : Differentiable ℝ g :=
      ((differentiable_id.sub_const _).div_const tau).add ((hf_diff.sub_const _).div_const dx)
    have hg_deriv : ∀ s : ℝ, 1 / tau ≤ deriv g s := fun s ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - S_prev ⟨j + 1, hj'⟩) / tau) (1 / tau) s :=
        ((hasDerivAt_id' s).sub_const _).div_const tau
      have h2 : HasDerivAt (fun y : ℝ ↦ (f y - f yStar) / dx) (deriv f s / dx) s :=
        ((hf_diff s).hasDerivAt.sub_const _).div_const dx
      rw [show deriv g s = 1 / tau + deriv f s / dx from (h1.add h2).deriv]
      have := div_nonneg (hf_deriv s) hdx.le; linarith
    let eps : ℕ → ℝ := fun m ↦
      x (m + 1) - NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g (x m)
    have hderiv_f_mono : Monotone (deriv f) :=
      monotoneOn_univ.mp (hf_conv.monotoneOn_deriv fun z _ ↦ hf_diff z)
    let Lf : ℝ := deriv f (yStar + Cj)
    have hLf_nonneg : 0 ≤ Lf := hf_deriv _
    let A : ℝ := tau * ((Lf / dx) * Cj + (Lf / dx) * (2 * Cj))
    have hA_nonneg : 0 ≤ A :=
      mul_nonneg htau.le (add_nonneg (mul_nonneg (div_nonneg hLf_nonneg hdx.le) hCj0)
        (mul_nonneg (div_nonneg hLf_nonneg hdx.le) (by linarith)))
    have heps : ∀ m : ℕ, |eps m| ≤ A * rj ^ m := by
      intro m
      let D : ℝ := 1 / tau + deriv f (x m) / dx
      have hD_ge : 1 / tau ≤ D := by
        dsimp [D]; have := div_nonneg (hf_deriv (x m)) hdx.le; linarith
      have hD_pos : 0 < D := lt_of_lt_of_le (div_pos zero_lt_one htau) hD_ge
      have hderiv_g_xm : deriv g (x m) = D := by
        have h1 : HasDerivAt (fun z : ℝ ↦ (z - S_prev ⟨j + 1, hj'⟩) / tau) (1 / tau) (x m) :=
          ((hasDerivAt_id' (x m)).sub_const _).div_const tau
        have h2 : HasDerivAt (fun z : ℝ ↦ (f z - f yStar) / dx) (deriv f (x m) / dx) (x m) :=
          ((hf_diff (x m)).hasDerivAt.sub_const _).div_const dx
        exact (h1.add h2).deriv
      have heps_eq : eps m =
          ((f (y m) - f yStar) / dx +
            (deriv f (y m) / dx) *
              ccfvmNewtonIncrement f tau dx S_in S_prev
                (ccfvmNewtonIter f tau dx S_in S_prev S₀ m) j) / D := by
        change ccfvmNewtonStep f tau dx S_in S_prev
            (ccfvmNewtonIter f tau dx S_in S_prev S₀ m) ⟨j + 1, hj'⟩ -
          NumericalAnalysis.HomotopyContinuation.scalarNewtonStep g
            (ccfvmNewtonIter f tau dx S_in S_prev S₀ m ⟨j + 1, hj'⟩) = _
        rw [ccfvmNewtonStep_def, ccfvmNewtonIncrement_succ _ _ _ _ _ _ j hj',
          ccfvmUpwindResidual_succ _ _ _ _ _ _ j hj',
          NumericalAnalysis.HomotopyContinuation.scalarNewtonStep_def, hderiv_g_xm]
        dsimp [g, y, yStar, D]; field_simp [hD_pos.ne', hdx.ne']; ring
      have hym_dist : |y m - yStar| ≤ Cj * rj ^ m := hbound_j m
      have hym_le_Cj : |y m - yStar| ≤ Cj :=
        hym_dist.trans (mul_le_of_le_one_right hCj0 (pow_le_one₀ hrj0 hrj1.le))
      have hym_mem : y m ∈ Icc (yStar - Cj) (yStar + Cj) := by
        have h1 := abs_le.mp hym_le_Cj; exact ⟨by linarith, by linarith⟩
      have hdy_le : deriv f (y m) ≤ Lf := hderiv_f_mono hym_mem.2
      have hf_diff_bound : |f (y m) - f yStar| ≤ Lf * (Cj * rj ^ m) :=
        (abs_sub_le_of_convex_deriv_nonneg hf_conv hf_diff hf_deriv
          ⟨by linarith, by linarith⟩ hym_mem).trans
          (mul_le_mul_of_nonneg_left hym_dist hLf_nonneg)
      have hinc_eq : ccfvmNewtonIncrement f tau dx S_in S_prev
          (ccfvmNewtonIter f tau dx S_in S_prev S₀ m) j = y (m + 1) - y m := by
        have hstep_j : y (m + 1) = y m + ccfvmNewtonIncrement f tau dx S_in S_prev
            (ccfvmNewtonIter f tau dx S_in S_prev S₀ m) j := rfl
        linarith
      have hinc_bound : |ccfvmNewtonIncrement f tau dx S_in S_prev
          (ccfvmNewtonIter f tau dx S_in S_prev S₀ m) j| ≤ 2 * (Cj * rj ^ m) := by
        rw [hinc_eq, show y (m + 1) - y m = (y (m + 1) - yStar) - (y m - yStar) by ring]
        have h1 : |y (m + 1) - yStar| ≤ Cj * rj ^ m :=
          (hbound_j (m + 1)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hrj0 hrj1.le (Nat.le_succ m)) hCj0)
        calc |(y (m + 1) - yStar) - (y m - yStar)|
              ≤ |y (m + 1) - yStar| + |y m - yStar| := abs_sub _ _
          _ ≤ Cj * rj ^ m + Cj * rj ^ m := add_le_add h1 hym_dist
          _ = 2 * (Cj * rj ^ m) := by ring
      rw [heps_eq, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
      calc |(f (y m) - f yStar) / dx +
            (deriv f (y m) / dx) *
              ccfvmNewtonIncrement f tau dx S_in S_prev
                (ccfvmNewtonIter f tau dx S_in S_prev S₀ m) j|
            ≤ |f (y m) - f yStar| / dx +
                (deriv f (y m) / dx) *
                  |ccfvmNewtonIncrement f tau dx S_in S_prev
                    (ccfvmNewtonIter f tau dx S_in S_prev S₀ m) j| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_div, abs_of_pos hdx, abs_mul,
                abs_of_nonneg (div_nonneg (hf_deriv (y m)) hdx.le)]
        _ ≤ (Lf * (Cj * rj ^ m)) / dx + (Lf / dx) * (2 * (Cj * rj ^ m)) := by gcongr
        _ = (A * rj ^ m) * (1 / tau) := by dsimp [A]; field_simp [htau.ne']
        _ ≤ (A * rj ^ m) * D :=
            mul_le_mul_of_nonneg_left hD_ge (mul_nonneg hA_nonneg (pow_nonneg hrj0 m))
    exact geometric_perturbedScalarNewtonIter_of_convexOn
      (convexOn_cellResidual hf_conv hdx _ _) hg_diff
      (div_pos zero_lt_one htau) hg_deriv (by simpa [g, xStar, yStar] using hsol ⟨j + 1, hj'⟩)
      hA_nonneg hrj0 hrj1 (eps := eps)
      (fun m ↦ by dsimp only [eps, x, g, yStar]; ring) heps

private lemma ccfvmUpwindResidual_dual_neg {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (k : Fin N) :
    ccfvmUpwindResidual (fun s ↦ -f (-s)) tau dx (-S_in) (-S_prev) (-S) k =
      -ccfvmUpwindResidual f tau dx S_in S_prev S k := by
  rw [ccfvmUpwindResidual_def, ccfvmUpwindResidual_def]
  by_cases hk : k.1 = 0 <;> simp [hk] <;> ring

private lemma ccfvmNewtonIncrement_dual_neg {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (hf_diff : Differentiable ℝ f) (S_prev S : Fin N → ℝ) (m : ℕ) :
    ccfvmNewtonIncrement (fun s ↦ -f (-s)) tau dx (-S_in) (-S_prev) (-S) m =
      -ccfvmNewtonIncrement f tau dx S_in S_prev S m := by
  induction m with
  | zero =>
    by_cases h0 : 0 < N
    · simp only [ccfvmNewtonIncrement_zero _ _ _ _ _ _ h0, ccfvmUpwindResidual_dual_neg,
        Pi.neg_apply, (hasDerivAt_dual_neg hf_diff _).deriv, neg_neg]; ring
    · simp [ccfvmNewtonIncrement, h0]
  | succ m ih =>
    by_cases hm : m + 1 < N
    · simp only [ccfvmNewtonIncrement_succ _ _ _ _ _ _ m hm, ccfvmUpwindResidual_dual_neg,
        Pi.neg_apply, (hasDerivAt_dual_neg hf_diff _).deriv, neg_neg, ih]; ring
    · simp [ccfvmNewtonIncrement, hm]

private lemma ccfvmNewtonIter_dual_neg {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (hf_diff : Differentiable ℝ f) (S_prev S₀ : Fin N → ℝ) (m : ℕ) :
    ccfvmNewtonIter (fun s ↦ -f (-s)) tau dx (-S_in) (-S_prev) (-S₀) m =
      -ccfvmNewtonIter f tau dx S_in S_prev S₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext k; simp only [ccfvmNewtonIter_succ, ccfvmNewtonStep_def, ih,
      ccfvmNewtonIncrement_dual_neg f tau dx S_in hf_diff, Pi.neg_apply]; ring

/-- **Unconditional coupled multi-cell Newton convergence (concave flux)**: for any `N`, any
`tau, dx > 0`, and any differentiable concave flux `f : ℝ → ℝ` with `0 ≤ deriv f x` everywhere,
the lower-bidiagonal Newton iterates `ccfvmNewtonIter f tau dx S_in S_prev S₀ m k` converge to the
exact discrete solution `SStar k` in every cell `k` from any initial guess `S₀ : Fin N → ℝ`. -/
theorem tendsto_ccfvmNewtonIter_of_concaveOn {N : ℕ} {f : ℝ → ℝ} {tau dx S_in : ℝ}
    (htau : 0 < tau) (hdx : 0 < dx) (hf_conc : ConcaveOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, 0 ≤ deriv f x) (S_prev S₀ SStar : Fin N → ℝ)
    (hsol : ∀ k : Fin N, ccfvmUpwindResidual f tau dx S_in S_prev SStar k = 0) (k : Fin N) :
    Tendsto (fun m : ℕ ↦ ccfvmNewtonIter f tau dx S_in S_prev S₀ m k) atTop (nhds (SStar k)) := by
  obtain ⟨hconv, hdiff', hderiv'⟩ := concave_dual_convex_ge hf_conc hf_diff hf_deriv
  have hsol' : ∀ j : Fin N,
      ccfvmUpwindResidual (fun s ↦ -f (-s)) tau dx (-S_in) (-S_prev) (-SStar) j = 0 := fun j ↦ by
    rw [ccfvmUpwindResidual_dual_neg, hsol j, neg_zero]
  have ht := tendsto_ccfvmNewtonIter_of_convexOn htau hdx hconv hdiff' hderiv'
    (-S_prev) (-S₀) (-SStar) hsol' k
  have hneg : Tendsto (fun m : ℕ ↦
      -(ccfvmNewtonIter (fun s ↦ -f (-s)) tau dx (-S_in) (-S_prev) (-S₀) m k))
      atTop (nhds (-(-SStar) k)) := ht.neg
  refine (hneg.congr fun m ↦ ?_).trans (by simp)
  rw [ccfvmNewtonIter_dual_neg f tau dx S_in hf_diff, Pi.neg_apply, neg_neg]

end CoupledNewtonConvergence

/-! ### 5. Immobile-Front One-Cell-Per-Newton-Step Propagation Barrier -/

section ImmobileFrontBarrier

/-- **Immobile-front propagation barrier (Section 2.2, citing Jiang & Tchelepi 2018)**: when the
initial state is immobile (`S_prev = 0`), Newton starts from `S₀ = 0`, and the fractional flow has
degenerate slope `f 0 = 0` and `deriv f 0 = 0` at `S = 0`, after `m` Newton iterations the
saturation remains identically `0` in every cell `k` with `m ≤ k.1`. -/
theorem ccfvmNewtonIter_eq_zero_of_le {N : ℕ} {f : ℝ → ℝ} (tau dx S_in : ℝ)
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 0) (m : ℕ) (k : Fin N) (hmk : m ≤ k.1) :
    ccfvmNewtonIter f tau dx S_in (fun _ ↦ 0) (fun _ ↦ 0) m k = 0 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    let S_m : Fin N → ℝ := ccfvmNewtonIter f tau dx S_in (fun _ ↦ 0) (fun _ ↦ 0) m
    have hSm : ∀ (r : ℕ) (hr : r < N), m ≤ r → S_m ⟨r, hr⟩ = 0 := fun r hr hmr ↦ ih ⟨r, hr⟩ hmr
    have hinc : ∀ (d : ℕ) (hd : m + 1 + d < N),
        ccfvmNewtonIncrement f tau dx S_in (fun _ ↦ 0) S_m (m + 1 + d) = 0 := by
      intro d; induction d with
      | zero =>
        intro hm1
        have hm1' : m + 1 < N := Nat.add_zero (m + 1) ▸ hm1
        have hm_lt : m < N := Nat.lt_of_succ_lt hm1'
        rw [Nat.add_zero, ccfvmNewtonIncrement_succ _ _ _ _ _ _ m hm1',
          ccfvmUpwindResidual_succ _ _ _ _ _ _ m hm1',
          hSm (m + 1) hm1' (Nat.le_succ m), hSm m hm_lt le_rfl, hf0, hf'0]
        simp
      | succ d _ =>
        intro hmd
        have h1 : m + 1 + (d + 1) = (m + 1 + d) + 1 := Nat.add_assoc (m + 1) d 1
        have hmd' : (m + 1 + d) + 1 < N := h1 ▸ hmd
        have hmd0 : m + 1 + d < N := Nat.lt_of_succ_lt hmd'
        rw [h1, ccfvmNewtonIncrement_succ _ _ _ _ _ _ (m + 1 + d) hmd',
          ccfvmUpwindResidual_succ _ _ _ _ _ _ (m + 1 + d) hmd',
          hSm ((m + 1 + d) + 1) hmd' (by omega), hSm (m + 1 + d) hmd0 (by omega), hf0, hf'0]
        simp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
    have hk_eq : k.1 = m + 1 + d := hd
    have hSmk : S_m k = 0 := ih k (Nat.le_of_succ_le hmk)
    rw [ccfvmNewtonIter_succ, ccfvmNewtonStep_def]
    change S_m k + ccfvmNewtonIncrement f tau dx S_in (fun _ ↦ 0) S_m k.1 = 0
    rw [hSmk, zero_add, hk_eq]
    exact hinc d (hk_eq ▸ k.2)

/-- Reaching cell `k : Fin N` from the immobile state `S_prev = 0, S₀ = 0` when `f 0 = 0` and
`deriv f 0 = 0` requires at least `k.1 + 1` Newton iterations. -/
theorem succ_le_of_ccfvmNewtonIter_ne_zero {N : ℕ} {f : ℝ → ℝ} {tau dx S_in : ℝ}
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 0) {m : ℕ} {k : Fin N}
    (hne : ccfvmNewtonIter f tau dx S_in (fun _ ↦ 0) (fun _ ↦ 0) m k ≠ 0) :
    k.1 + 1 ≤ m := by
  by_contra hlt; push Not at hlt
  exact hne (ccfvmNewtonIter_eq_zero_of_le tau dx S_in hf0 hf'0 m k (by omega))

end ImmobileFrontBarrier

end Papers.arxiv_2603_10730
