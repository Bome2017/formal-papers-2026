module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Fountoulakis, David Martínez-Rubio,
   "Complexity of Classical Acceleration for $\ell_1$-Regularized PageRank",
   arXiv:2602.21138 (v2), https://arxiv.org/abs/2602.21138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_21138.FistaRate
public import Papers.arxiv_2602_21138.Objective

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# KKT Margin, Two-Tier Split, and Over-Regularized FISTA Work Bound

This module formalizes under standard Lean axioms the degree-weighted work analysis of
cold-start FISTA on the over-regularized $\ell_1$-regularized personalized PageRank (RPPR)
objective `F_{2ρ}`:

- Specialization of cold-start FISTA (`rpprFistaX`, `rpprFistaPrevX`, `rpprFistaY`) to RPPR,
  including coordinatewise soft-thresholding updates, objective convergence rate, and uniform
  extrapolated-iterate distance bounds `‖y_k - x*‖ ≤ √20`.
- Degree-weighted work model (`iterWork`, `rpprFistaIterWork`, `rpprFistaTotalWork`) and
  work decomposition into core support `S_A = supp(x*(ρ))` and spurious activations
  `\widetilde{A}_k = supp(x_{k+1}) \ S_A`.
- Degree-normalized KKT slack `kktSlack` and over-regularized margin `marginB`, spurious
  activation set `spuriousActiveSet`, forward-gradient jump lower bound (`coord_jump`), and the
  two-tier inactive partition (`two_tier_split`: `inactiveSmallB ⊆ S_A`).
- Summable spurious-work bound (`sum_vol_spuriousStepSet_le`) and total degree-weighted
  complexity bound (`double_reg_work` and `double_reg_work_all_eps`) at stopping horizon
  `rpprTargetIter`. For `double_reg_work`, `rpprTargetIter α ε` yields the bound with
  `Real.log (α / ε)` directly whenever `0 < ε ≤ α` (using `Δ₀ ≤ α / 2`, so `ε < α / 2` gives
  `Real.log (α / ε) > Real.log 2 > 1 / 2`), and `double_reg_work_all_eps` extends this to all
  `0 < ε` using `max (Real.log (α / ε)) 0`.

## Main declarations

- **RPPR FISTA iterates and specialization**: `rpprFistaX`, `rpprFistaPrevX`, `rpprFistaY`,
  `rpprFistaX_succ`, `rpprFistaX_succ_apply`, `rpprFistaX_succ_apply_eq_sign_mul_max`,
  `rppr_fista_rate_gap`, `rppr_fista_rate`, `norm_rpprFistaY_zero_sub_sq_le`,
  `norm_rpprFistaY_sub_sq_le`, `norm_rpprFistaY_sub_le_sqrt_twenty`.
- **Degree-weighted work model**: `iterWork`, `rpprFistaIterWork`, `rpprFistaTotalWork`,
  `rpprFistaTotalWork_le`.
- **KKT slack, margin, and spurious sets**: `kktSlack`, `kktSlack_nonneg`, `kktSlack_eq_add_div`,
  `kktSlack_eq_add`, `marginB`, `spuriousActiveSet`, `spuriousStepSet`, `coord_jump`,
  `inactiveSmallB`, `inactiveLargeB`, `two_tier_split`, `spuriousStepSet_subset_inactiveLargeB`.
- **Over-regularized FISTA work bound**: `sum_vol_spuriousStepSet_le`,
  `summable_vol_spuriousStepSet`, `tsum_vol_spuriousStepSet_le`, `rpprTargetIter`,
  `double_reg_work`, `double_reg_work_all_eps`.

## Source correspondence

Corresponds to `main.tex` (lines 333–479 and 890–1048):
- , : `rpprFistaX`, `rpprFistaPrevX`,
  `rpprFistaY`, `rpprFistaX_succ`, `rpprFistaX_succ_apply`,
  `rpprFistaX_succ_apply_eq_sign_mul_max`.
- : `iterWork`, `rpprFistaIterWork`, `rpprFistaTotalWork`.
- : `rpprFistaTotalWork_le`.
- , : `kktSlack`, `kktSlack_nonneg`,
  `kktSlack_eq_add_div`, `kktSlack_eq_add`, `marginB`.
- : `spuriousActiveSet`, `coord_jump`.
- : `inactiveSmallB`, `inactiveLargeB`, `two_tier_split`.
- , : `sum_vol_spuriousStepSet_le`,
  `summable_vol_spuriousStepSet`, `tsum_vol_spuriousStepSet_le`, `rpprTargetIter`,
  `double_reg_work`, `double_reg_work_all_eps`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_21138

/-! ### 1. RPPR Cold-Start FISTA Iterates, Rate, and Degree-Weighted Work Model -/

section RpprFistaIterates

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Primal iterate `x_k` of cold-start FISTA initialized at `0` with unit step size and
momentum `fistaMomentum 1 α` on `rpprObj G α ρ s`. -/
noncomputable def rpprFistaX (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) : EuclideanSpace ℝ V :=
  fistaX (pagerankGrad G α s) (pagerankErealReg G α ρ) 1 (fistaMomentum 1 α) 0 k

/-- Definitional expansion of `rpprFistaX`. -/
theorem rpprFistaX_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprFistaX G α ρ s k =
      fistaX (pagerankGrad G α s) (pagerankErealReg G α ρ) 1 (fistaMomentum 1 α) 0 k := rfl

/-- Lagged primal iterate `x_{k-1}` of cold-start FISTA on `rpprObj G α ρ s`. -/
noncomputable def rpprFistaPrevX (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    EuclideanSpace ℝ V :=
  fistaPrevX (pagerankGrad G α s) (pagerankErealReg G α ρ) 1 (fistaMomentum 1 α) 0 k

/-- Definitional expansion of `rpprFistaPrevX`. -/
theorem rpprFistaPrevX_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprFistaPrevX G α ρ s k =
      fistaPrevX (pagerankGrad G α s) (pagerankErealReg G α ρ) 1 (fistaMomentum 1 α) 0 k := rfl

/-- Extrapolated iterate `y_k` of cold-start FISTA on `rpprObj G α ρ s`. -/
noncomputable def rpprFistaY (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) : EuclideanSpace ℝ V :=
  fistaY (pagerankGrad G α s) (pagerankErealReg G α ρ) 1 (fistaMomentum 1 α) 0 k

/-- Definitional expansion of `rpprFistaY`. -/
theorem rpprFistaY_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprFistaY G α ρ s k =
      fistaY (pagerankGrad G α s) (pagerankErealReg G α ρ) 1 (fistaMomentum 1 α) 0 k := rfl

/-- Cold-start initialization `rpprFistaX G α ρ s 0 = 0`. -/
@[simp, grind =]
theorem rpprFistaX_zero (α ρ : ℝ) (s : EuclideanSpace ℝ V) : rpprFistaX G α ρ s 0 = 0 := by
  rw [rpprFistaX_def, fistaX_zero]

/-- Cold-start lagged initialization `rpprFistaPrevX G α ρ s 0 = 0`. -/
@[simp, grind =]
theorem rpprFistaPrevX_zero (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    rpprFistaPrevX G α ρ s 0 = 0 := by
  rw [rpprFistaPrevX_def, fistaPrevX_zero]

/-- Lagged step relation `rpprFistaPrevX G α ρ s (k + 1) = rpprFistaX G α ρ s k`. -/
@[simp, grind =]
theorem rpprFistaPrevX_succ (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprFistaPrevX G α ρ s (k + 1) = rpprFistaX G α ρ s k := by
  rw [rpprFistaPrevX_def, rpprFistaX_def, fistaPrevX_succ]

/-- Cold-start extrapolated initialization `rpprFistaY G α ρ s 0 = 0`. -/
@[simp, grind =]
theorem rpprFistaY_zero (α ρ : ℝ) (s : EuclideanSpace ℝ V) : rpprFistaY G α ρ s 0 = 0 := by
  rw [rpprFistaY_def, fistaY_zero]

/-- Extrapolation identity `y_k = x_k + β • (x_k - x_{k-1})` for RPPR FISTA. -/
theorem rpprFistaY_eq (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprFistaY G α ρ s k =
      rpprFistaX G α ρ s k +
        fistaMomentum 1 α • (rpprFistaX G α ρ s k - rpprFistaPrevX G α ρ s k) := by
  rw [rpprFistaY_def, fistaY_def, rpprFistaX_def, rpprFistaPrevX_def]

/-- Successor extrapolation identity `y_{k+1} = x_{k+1} + β • (x_{k+1} - x_k)` for RPPR FISTA. -/
theorem rpprFistaY_succ (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprFistaY G α ρ s (k + 1) =
      rpprFistaX G α ρ s (k + 1) +
        fistaMomentum 1 α • (rpprFistaX G α ρ s (k + 1) - rpprFistaX G α ρ s k) := by
  rw [rpprFistaY_eq, rpprFistaPrevX_succ]

/-- Proximal-gradient primal update `x_{k+1} = T_{α,ρ}(y_k)` for RPPR cold-start FISTA when
`0 ≤ α` and `0 ≤ ρ`. -/
@[simp]
theorem rpprFistaX_succ {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprFistaX G α ρ s (k + 1) = rpprProxGrad G α ρ s (rpprFistaY G α ρ s k) := by
  rw [rpprFistaX_def, fistaX_succ, proxGradStep_pagerank G zero_lt_one hα hρ, one_mul,
    ← rpprProxGrad_def, ← rpprFistaY_def]

/-- Coordinatewise soft-thresholding update for RPPR cold-start FISTA when `0 ≤ α` and
`0 ≤ ρ`. -/
theorem rpprFistaX_succ_apply {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (s : EuclideanSpace ℝ V)
    (k : ℕ) (i : V) :
    rpprFistaX G α ρ s (k + 1) i =
      softThreshold (α * ρ * Real.sqrt (G.degree i))
        (rpprFistaY G α ρ s k i - pagerankGrad G α s (rpprFistaY G α ρ s k) i) := by
  rw [rpprFistaX_succ G hα hρ s k, rpprProxGrad_apply]

/-- Coordinatewise signed soft-thresholding update
`sign(y_{k,i} - ∇_i f(y_k)) * max(|y_{k,i} - ∇_i f(y_k)| - α * ρ * √(d_i), 0)` for RPPR
cold-start FISTA when `0 ≤ α` and `0 ≤ ρ`. -/
theorem rpprFistaX_succ_apply_eq_sign_mul_max {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) (k : ℕ) (i : V) :
    rpprFistaX G α ρ s (k + 1) i =
      Real.sign (rpprFistaY G α ρ s k i - pagerankGrad G α s (rpprFistaY G α ρ s k) i) *
        max (|rpprFistaY G α ρ s k i - pagerankGrad G α s (rpprFistaY G α ρ s k) i| -
          α * ρ * Real.sqrt (G.degree i)) 0 := by
  rw [rpprFistaX_succ G hα hρ s k, rpprProxGrad_def,
    rpprProx_apply_eq_sign_mul_max G (mul_nonneg hα hρ), rpprForward_apply, one_mul]

omit [DecidableEq V] in
private lemma pagerankErealReg_eq_coe (α ρ : ℝ) :
    (fun x : EuclideanSpace ℝ V ↦ (pagerankReg G α ρ x : EReal)) =
      pagerankErealReg G α ρ :=
  funext fun x ↦ (pagerankErealReg_def G α ρ x).symm

/-- General objective convergence rate for cold-start FISTA on `rpprObj G α ρ s` in terms of
the initial suboptimality gap `F_ρ(0) - F_ρ(x*(ρ))`. -/
theorem rppr_fista_rate_gap {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprObj G α ρ s (rpprFistaX G α ρ s k) - rpprObj G α ρ s (rpprOpt G α ρ s) ≤
      2 * (rpprObj G α ρ s 0 - rpprObj G α ρ s (rpprOpt G α ρ s)) * (1 - Real.sqrt α) ^ k := by
  have h := fista_rate_real hα0 hα1 (hasLipschitzGrad_pagerankSmooth G hα0.le hα1 s)
    (strongConvexOn_pagerankSmooth G hα1 s) (continuous_pagerankReg G α ρ)
    (convexOn_pagerankReg G hα0.le hρ)
    (by simpa only [← rpprObj_def] using isMinOn_rpprOpt G hα0 hα1 hρ s) 0 k
  rw [one_div_one, div_one, pagerankErealReg_eq_coe] at h
  simpa only [← rpprFistaX_def, ← rpprObj_def] using h

/-- RPPR objective convergence rate `F_ρ(x_k) - F_ρ(x*(ρ)) ≤ α * (1 - √α)^k` for the seed
`s = seedVec v` with `0 < G.degree v`. -/
theorem rppr_fista_rate {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ) {v : V}
    (hv : 0 < G.degree v) (k : ℕ) :
    rpprObj G α ρ (seedVec v) (rpprFistaX G α ρ (seedVec v) k) -
        rpprObj G α ρ (seedVec v) (rpprOpt G α ρ (seedVec v)) ≤
      α * (1 - Real.sqrt α) ^ k := by
  have hrate := rppr_fista_rate_gap G hα0 hα1 hρ (seedVec v) k
  have hgap := initial_gap_le_half G hα0 hα1 hρ hv
  have hpow : 0 ≤ (1 - Real.sqrt α) ^ k :=
    pow_nonneg (sub_nonneg.2 (Real.sqrt_le_one.2 hα1)) k
  nlinarith

/-- Initial extrapolated distance bound `‖y_0 - x*(ρ)‖^2 ≤ 2` for `s = seedVec v` when
`0 < G.degree v`. -/
theorem norm_rpprFistaY_zero_sub_sq_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {v : V} (hv : 0 < G.degree v) :
    ‖rpprFistaY G α ρ (seedVec v) 0 - rpprOpt G α ρ (seedVec v)‖ ^ 2 ≤ 2 := by
  have h := norm_fistaY_zero_sub_sq_le_real hα0 hα1
    (hasLipschitzGrad_pagerankSmooth G hα0.le hα1 (seedVec v))
    (strongConvexOn_pagerankSmooth G hα1 (seedVec v)) (continuous_pagerankReg G α ρ)
    (convexOn_pagerankReg G hα0.le hρ)
    (by simpa only [← rpprObj_def] using isMinOn_rpprOpt G hα0 hα1 hρ (seedVec v)) 0
  rw [one_div_one, pagerankErealReg_eq_coe] at h
  simp only [← rpprFistaY_def, ← rpprObj_def] at h
  have hgap := initial_gap_le_half G hα0 hα1 hρ hv
  have h4 : 4 * (rpprObj G α ρ (seedVec v) 0 -
      rpprObj G α ρ (seedVec v) (rpprOpt G α ρ (seedVec v))) / α ≤ 2 := by
    rw [div_le_iff₀ hα0]; linarith
  exact h.trans h4

/-- Extrapolated squared distance contraction `‖y_k - x*(ρ)‖^2 ≤ 20 * (1 - √α)^(k - 1)` for
all `k ≥ 1` and `s = seedVec v` when `0 < G.degree v`. -/
theorem norm_rpprFistaY_sub_sq_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ) {v : V}
    (hv : 0 < G.degree v) (k : ℕ) (hk : 1 ≤ k) :
    ‖rpprFistaY G α ρ (seedVec v) k - rpprOpt G α ρ (seedVec v)‖ ^ 2 ≤
      20 * (1 - Real.sqrt α) ^ (k - 1) := by
  have h := norm_fistaY_sub_sq_le_real hα0 hα1
    (hasLipschitzGrad_pagerankSmooth G hα0.le hα1 (seedVec v))
    (strongConvexOn_pagerankSmooth G hα1 (seedVec v)) (continuous_pagerankReg G α ρ)
    (convexOn_pagerankReg G hα0.le hρ)
    (by simpa only [← rpprObj_def] using isMinOn_rpprOpt G hα0 hα1 hρ (seedVec v)) 0 k hk
  rw [one_div_one, div_one, pagerankErealReg_eq_coe] at h
  simp only [← rpprFistaY_def, ← rpprObj_def] at h
  have hΔ0 : 0 ≤ rpprObj G α ρ (seedVec v) 0 -
      rpprObj G α ρ (seedVec v) (rpprOpt G α ρ (seedVec v)) :=
    sub_nonneg.2 (isMinOn_iff.1 (isMinOn_rpprOpt G hα0 hα1 hρ (seedVec v)) 0 (Set.mem_univ 0))
  have h20 := fistaDistConst_le_twenty hα0 hα1 hΔ0 (initial_gap_le_half G hα0 hα1 hρ hv)
  have hpow : 0 ≤ (1 - Real.sqrt α) ^ (k - 1) :=
    pow_nonneg (sub_nonneg.2 (Real.sqrt_le_one.2 hα1)) (k - 1)
  exact h.trans (mul_le_mul_of_nonneg_right h20 hpow)

/-- Uniform RPPR extrapolated distance bound `‖y_k - x*(ρ)‖ ≤ √20` for all `k : ℕ` when
`s = seedVec v` and `0 < G.degree v`. -/
theorem norm_rpprFistaY_sub_le_sqrt_twenty {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {v : V} (hv : 0 < G.degree v) (k : ℕ) :
    ‖rpprFistaY G α ρ (seedVec v) k - rpprOpt G α ρ (seedVec v)‖ ≤ Real.sqrt 20 := by
  have h := norm_fistaY_sub_le_sqrt_twenty_real hα0 hα1
    (hasLipschitzGrad_pagerankSmooth G hα0.le hα1 (seedVec v))
    (strongConvexOn_pagerankSmooth G hα1 (seedVec v)) (continuous_pagerankReg G α ρ)
    (convexOn_pagerankReg G hα0.le hρ)
    (by simpa only [← rpprObj_def] using isMinOn_rpprOpt G hα0 hα1 hρ (seedVec v))
    (by simpa only [← rpprObj_def] using initial_gap_le_half G hα0 hα1 hρ hv) k
  rw [pagerankErealReg_eq_coe] at h
  simpa only [← rpprFistaY_def] using h

end RpprFistaIterates

section WorkModel

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Per-iteration degree-weighted work `vol(supp(y)) + vol(supp(xNext))` for an iterate pair
`(y, xNext)`. -/
noncomputable def iterWork (y xNext : EuclideanSpace ℝ V) : ℕ :=
  G.vol (supportFinset y) + G.vol (supportFinset xNext)

/-- Definitional expansion of `iterWork`. -/
theorem iterWork_def (y xNext : EuclideanSpace ℝ V) :
    iterWork G y xNext = G.vol (supportFinset y) + G.vol (supportFinset xNext) := rfl

/-- Degree-weighted work of iteration `k` of RPPR cold-start FISTA on `rpprObj G α ρ s`. -/
noncomputable def rpprFistaIterWork [DecidableEq V] (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    ℕ :=
  iterWork G (rpprFistaY G α ρ s k) (rpprFistaX G α ρ s (k + 1))

/-- Definitional expansion of `rpprFistaIterWork`. -/
theorem rpprFistaIterWork_def [DecidableEq V] (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    rpprFistaIterWork G α ρ s k =
      iterWork G (rpprFistaY G α ρ s k) (rpprFistaX G α ρ s (k + 1)) := rfl

/-- Total degree-weighted work over `N` iterations of RPPR cold-start FISTA. -/
noncomputable def rpprFistaTotalWork [DecidableEq V] (α ρ : ℝ) (s : EuclideanSpace ℝ V) (N : ℕ) :
    ℕ :=
  ∑ k ∈ Finset.range N, rpprFistaIterWork G α ρ s k

/-- Definitional expansion of `rpprFistaTotalWork`. -/
theorem rpprFistaTotalWork_def [DecidableEq V] (α ρ : ℝ) (s : EuclideanSpace ℝ V) (N : ℕ) :
    rpprFistaTotalWork G α ρ s N = ∑ k ∈ Finset.range N, rpprFistaIterWork G α ρ s k := rfl

/-- Zero iterations incur zero total work. -/
@[simp]
theorem rpprFistaTotalWork_zero [DecidableEq V] (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    rpprFistaTotalWork G α ρ s 0 = 0 := by
  simp [rpprFistaTotalWork_def]

/-- Successor recurrence for `rpprFistaTotalWork`. -/
theorem rpprFistaTotalWork_succ [DecidableEq V] (α ρ : ℝ) (s : EuclideanSpace ℝ V) (N : ℕ) :
    rpprFistaTotalWork G α ρ s (N + 1) =
      rpprFistaTotalWork G α ρ s N + rpprFistaIterWork G α ρ s N := by
  simp [rpprFistaTotalWork_def, Finset.sum_range_succ]

end WorkModel

/-! ### 2. KKT Slack, Margin, Forward-Gradient Jump, and Two-Tier Inactive Split -/

section SlackAndTwoTier

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree-normalized KKT slack
`(α * ρ * √(d_i) - |∇_i f(x*(ρ))|) / √(d_i)` at coordinate `i` for problem `(α, ρ)`. -/
noncomputable def kktSlack (α ρ : ℝ) (s : EuclideanSpace ℝ V) (i : V) : ℝ :=
  (α * ρ * Real.sqrt (G.degree i) - |pagerankGrad G α s (rpprOpt G α ρ s) i|) /
    Real.sqrt (G.degree i)

/-- Definitional expansion of `kktSlack`. -/
theorem kktSlack_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (i : V) :
    kktSlack G α ρ s i =
      (α * ρ * Real.sqrt (G.degree i) - |pagerankGrad G α s (rpprOpt G α ρ s) i|) /
        Real.sqrt (G.degree i) := rfl

/-- Nonnegativity of `kktSlack G α ρ s i` for any inactive coordinate `i ∈ rpprInactive G α ρ s`
(when `0 < α ≤ 1`, `0 ≤ ρ`, and `∀ j, 0 ≤ s j`). -/
theorem kktSlack_nonneg {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) {i : V} (hi : i ∈ rpprInactive G α ρ s) :
    0 ≤ kktSlack G α ρ s i := by
  have hx0 : rpprOpt G α ρ s i = 0 := (mem_rpprInactive_iff G α ρ s i).mp hi
  obtain ⟨hlow, hupp⟩ := pagerankGrad_rpprOpt_of_eq_zero G hα0 hα1 hρ hs hx0
  have habs : |pagerankGrad G α s (rpprOpt G α ρ s) i| ≤ α * ρ * Real.sqrt (G.degree i) := by
    have hnonneg : 0 ≤ α * ρ * Real.sqrt (G.degree i) := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [kktSlack_def]
  exact div_nonneg (sub_nonneg.2 habs) (Real.sqrt_nonneg _)

/-- Signed-gradient ratio formula for `kktSlack` on `i ∈ rpprInactive G α ρ s`. -/
theorem kktSlack_eq_add_div {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) {i : V} (hi : i ∈ rpprInactive G α ρ s) :
    kktSlack G α ρ s i =
      (α * ρ * Real.sqrt (G.degree i) + pagerankGrad G α s (rpprOpt G α ρ s) i) /
        Real.sqrt (G.degree i) := by
  have hx0 : rpprOpt G α ρ s i = 0 := (mem_rpprInactive_iff G α ρ s i).mp hi
  obtain ⟨_, hupp⟩ := pagerankGrad_rpprOpt_of_eq_zero G hα0 hα1 hρ hs hx0
  rw [kktSlack_def, abs_of_nonpos hupp, sub_neg_eq_add]

/-- Separated KKT slack formula `kktSlack G α ρ s i = α * ρ + ∇_i f(x*(ρ)) / √(d_i)` when
`0 < G.degree i` and `i ∈ rpprInactive G α ρ s`. -/
theorem kktSlack_eq_add {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) {i : V} (hi : i ∈ rpprInactive G α ρ s)
    (hdi : 0 < G.degree i) :
    kktSlack G α ρ s i =
      α * ρ + pagerankGrad G α s (rpprOpt G α ρ s) i / Real.sqrt (G.degree i) := by
  have hsq_ne : Real.sqrt (G.degree i) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hdi)).ne'
  rw [kktSlack_eq_add_div G hα0 hα1 hρ hs hi, add_div, mul_div_cancel_right₀ _ hsq_ne]

/-- Scaling identity `kktSlack G α ρ s i * √(d_i) = α * ρ * √(d_i) - |∇_i f(x*(ρ))|` for
`i ∈ rpprInactive G α ρ s`. -/
theorem kktSlack_mul_sqrt_deg {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) {i : V} (hi : i ∈ rpprInactive G α ρ s) :
    kktSlack G α ρ s i * Real.sqrt (G.degree i) =
      α * ρ * Real.sqrt (G.degree i) - |pagerankGrad G α s (rpprOpt G α ρ s) i| := by
  by_cases hdi : G.degree i = 0
  · have hx0 : rpprOpt G α ρ s i = 0 := (mem_rpprInactive_iff G α ρ s i).mp hi
    obtain ⟨hlow, hupp⟩ := pagerankGrad_rpprOpt_of_eq_zero G hα0 hα1 hρ hs hx0
    simp only [hdi, Nat.cast_zero, Real.sqrt_zero, mul_zero] at hlow hupp ⊢
    have hgrad0 : pagerankGrad G α s (rpprOpt G α ρ s) i = 0 := by linarith
    rw [hgrad0, abs_zero, sub_zero]
  · have hsq_ne : Real.sqrt (G.degree i) ≠ 0 :=
      (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hdi))).ne'
    rw [kktSlack_def, div_mul_cancel₀ _ hsq_ne]

/-- Over-regularized KKT margin `γ^{(B)}_i = kktSlack G α (2 * ρ) s i` for problem `(B)`. -/
noncomputable abbrev marginB (α ρ : ℝ) (s : EuclideanSpace ℝ V) (i : V) : ℝ :=
  kktSlack G α (2 * ρ) s i

/-- Definitional expansion of `marginB`. -/
theorem marginB_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (i : V) :
    marginB G α ρ s i = kktSlack G α (2 * ρ) s i := rfl

/-- Separated margin formula `marginB G α ρ s i = 2 * ρ * α + ∇_i f(x*(2ρ)) / √(d_i)` when
`0 < G.degree i` and `i ∈ rpprInactive G α (2 * ρ) s`. -/
theorem marginB_eq_add {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) {i : V}
    (hi : i ∈ rpprInactive G α (2 * ρ) s) (hdi : 0 < G.degree i) :
    marginB G α ρ s i =
      2 * ρ * α + pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i / Real.sqrt (G.degree i) := by
  rw [marginB_def, kktSlack_eq_add G hα0 hα1 (by linarith) hs hi hdi]
  ring

/-- Spurious active set `A(y) = supp(prox_{η g_B}(u(y))) ∩ I_B` at forward point `y`. -/
noncomputable def spuriousActiveSet (α ρ η : ℝ) (s y : EuclideanSpace ℝ V) : Finset V :=
  supportFinset (rpprProx G (η * α * (2 * ρ)) (rpprForward G α η s y)) ∩
    rpprInactive G α (2 * ρ) s

/-- Definitional expansion of `spuriousActiveSet`. -/
theorem spuriousActiveSet_def (α ρ η : ℝ) (s y : EuclideanSpace ℝ V) :
    spuriousActiveSet G α ρ η s y =
      supportFinset (rpprProx G (η * α * (2 * ρ)) (rpprForward G α η s y)) ∩
        rpprInactive G α (2 * ρ) s := rfl

/-- Membership characterization for `spuriousActiveSet`. -/
@[simp]
theorem mem_spuriousActiveSet_iff (α ρ η : ℝ) (s y : EuclideanSpace ℝ V) (i : V) :
    i ∈ spuriousActiveSet G α ρ η s y ↔
      rpprProx G (η * α * (2 * ρ)) (rpprForward G α η s y) i ≠ 0 ∧
        rpprOpt G α (2 * ρ) s i = 0 := by
  rw [spuriousActiveSet_def, Finset.mem_inter, mem_supportFinset_iff, mem_rpprInactive_iff]

/-- Spurious step set `\widetilde{A}_k = supp(x_{k+1}) \ S_A` for FISTA on the
over-regularized problem `(B)` (`2 * ρ`) outside the core support `S_A = supp(x*(ρ))`. -/
noncomputable def spuriousStepSet (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) : Finset V :=
  supportFinset (rpprFistaX G α (2 * ρ) s (k + 1)) \ rpprOptSupp G α ρ s

/-- Definitional expansion of `spuriousStepSet`. -/
theorem spuriousStepSet_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    spuriousStepSet G α ρ s k =
      supportFinset (rpprFistaX G α (2 * ρ) s (k + 1)) \ rpprOptSupp G α ρ s := rfl

/-- Membership characterization for `spuriousStepSet`. -/
@[simp]
theorem mem_spuriousStepSet_iff (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) (i : V) :
    i ∈ spuriousStepSet G α ρ s k ↔
      rpprFistaX G α (2 * ρ) s (k + 1) i ≠ 0 ∧ rpprOpt G α ρ s i = 0 := by
  rw [spuriousStepSet_def, Finset.mem_sdiff, mem_supportFinset_iff, mem_rpprOptSupp_iff, not_not]

/-- Every index in `spuriousStepSet G α ρ s k` belongs to `spuriousActiveSet G α ρ 1 s y_k`. -/
theorem spuriousStepSet_subset_spuriousActiveSet {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 ≤ ρ) {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (k : ℕ) :
    spuriousStepSet G α ρ s k ⊆
      spuriousActiveSet G α ρ 1 s (rpprFistaY G α (2 * ρ) s k) := by
  intro i hi
  rw [mem_spuriousStepSet_iff] at hi
  rw [mem_spuriousActiveSet_iff]
  refine ⟨?_, ?_⟩
  · have hx := hi.1
    rw [rpprFistaX_succ G hα0.le (by linarith : 0 ≤ 2 * ρ), rpprProxGrad_def] at hx
    simpa only [one_mul] using hx
  · have hanti := rpprOpt_anti G hα0 hα1 hρ (ρ' := 2 * ρ) (by linarith) hs i
    have hnonneg := rpprOpt_nonneg G hα0 hα1 (by linarith : 0 ≤ 2 * ρ) hs i
    linarith [hi.2]

/-- Forward-gradient coordinate jump: every `i ∈ spuriousActiveSet G α ρ η s y` forces a
deviation `η * marginB G α ρ s i * √(d_i) < |u(y)_i - u(x*(2ρ))_i|`. -/
theorem coord_jump {α ρ η : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ) (hη : 0 < η)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (y : EuclideanSpace ℝ V) {i : V}
    (hi : i ∈ spuriousActiveSet G α ρ η s y) :
    η * marginB G α ρ s i * Real.sqrt (G.degree i) <
      |rpprForward G α η s y i - rpprForward G α η s (rpprOpt G α (2 * ρ) s) i| := by
  have hi' := (mem_spuriousActiveSet_iff G α ρ η s y i).mp hi
  have hinact : i ∈ rpprInactive G α (2 * ρ) s := (mem_rpprInactive_iff G α (2 * ρ) s i).mpr hi'.2
  set lam : ℝ := η * α * (2 * ρ) * Real.sqrt (G.degree i)
  have hlam : 0 ≤ lam := mul_nonneg (mul_nonneg (mul_nonneg hη.le hα0.le) (by linarith))
    (Real.sqrt_nonneg _)
  have hthresh : lam < |rpprForward G α η s y i| := by
    have hne : softThreshold lam (rpprForward G α η s y i) ≠ 0 := by
      simpa only [rpprProx_apply] using hi'.1
    exact lt_of_not_ge ((softThreshold_eq_zero_iff hlam).not.mp hne)
  have hopt_u : |rpprForward G α η s (rpprOpt G α (2 * ρ) s) i| =
      η * |pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i| := by
    rw [rpprForward_apply, hi'.2, zero_sub, abs_neg, abs_mul, abs_of_pos hη]
  have hslack := kktSlack_mul_sqrt_deg G hα0 hα1 (by linarith) hs hinact
  have hlhs : η * marginB G α ρ s i * Real.sqrt (G.degree i) =
      lam - |rpprForward G α η s (rpprOpt G α (2 * ρ) s) i| := by
    rw [marginB_def, mul_assoc, hslack, hopt_u]
    dsimp only [lam]
    ring
  have hrev : |rpprForward G α η s y i| - |rpprForward G α η s (rpprOpt G α (2 * ρ) s) i| ≤
      |rpprForward G α η s y i - rpprForward G α η s (rpprOpt G α (2 * ρ) s) i| :=
    abs_sub_abs_le_abs_sub (rpprForward G α η s y i)
      (rpprForward G α η s (rpprOpt G α (2 * ρ) s) i)
  linarith

/-- Small-margin `(B)`-inactive set `I_B^{small} = {i ∈ I_B | marginB G α ρ s i < ρ * α}`. -/
noncomputable def inactiveSmallB (α ρ : ℝ) (s : EuclideanSpace ℝ V) : Finset V := by
  classical exact (rpprInactive G α (2 * ρ) s).filter fun i ↦ marginB G α ρ s i < ρ * α

/-- Definitional expansion of `inactiveSmallB`. -/
theorem inactiveSmallB_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    inactiveSmallB G α ρ s =
      (by
        classical
        exact (rpprInactive G α (2 * ρ) s).filter fun i ↦ marginB G α ρ s i < ρ * α) := rfl

/-- Membership characterization for `inactiveSmallB`. -/
@[simp]
theorem mem_inactiveSmallB_iff (α ρ : ℝ) (s : EuclideanSpace ℝ V) (i : V) :
    i ∈ inactiveSmallB G α ρ s ↔
      rpprOpt G α (2 * ρ) s i = 0 ∧ marginB G α ρ s i < ρ * α := by
  classical simp [inactiveSmallB_def]

/-- Large-margin `(B)`-inactive set `I_B^{large} = {i ∈ I_B | ρ * α ≤ marginB G α ρ s i}`. -/
noncomputable def inactiveLargeB (α ρ : ℝ) (s : EuclideanSpace ℝ V) : Finset V := by
  classical exact (rpprInactive G α (2 * ρ) s).filter fun i ↦ ρ * α ≤ marginB G α ρ s i

/-- Definitional expansion of `inactiveLargeB`. -/
theorem inactiveLargeB_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    inactiveLargeB G α ρ s =
      (by
        classical
        exact (rpprInactive G α (2 * ρ) s).filter fun i ↦ ρ * α ≤ marginB G α ρ s i) := rfl

/-- Membership characterization for `inactiveLargeB`. -/
@[simp]
theorem mem_inactiveLargeB_iff (α ρ : ℝ) (s : EuclideanSpace ℝ V) (i : V) :
    i ∈ inactiveLargeB G α ρ s ↔
      rpprOpt G α (2 * ρ) s i = 0 ∧ ρ * α ≤ marginB G α ρ s i := by
  classical simp [inactiveLargeB_def]

/-- Two-tier inactive split: every small-margin `(B)`-inactive coordinate belongs to the
optimal support `S_A = rpprOptSupp G α ρ s`. -/
theorem two_tier_split {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) (hdeg : ∀ j : V, 0 < G.degree j) :
    inactiveSmallB G α ρ s ⊆ rpprOptSupp G α ρ s := by
  intro i hi
  obtain ⟨hxB0, hmarg⟩ := (mem_inactiveSmallB_iff G α ρ s i).mp hi
  have hinact : i ∈ rpprInactive G α (2 * ρ) s := (mem_rpprInactive_iff G α (2 * ρ) s i).mpr hxB0
  have hmeq := marginB_eq_add G hα0 hα1 hρ hs hinact (hdeg i)
  have hsq_pos : 0 < Real.sqrt (G.degree i) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hdeg i))
  have hdiv_lt : pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i / Real.sqrt (G.degree i) <
      -(ρ * α) := by linarith
  have hgrad_lt : pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i <
      -(α * ρ * Real.sqrt (G.degree i)) := by
    have := (div_lt_iff₀ hsq_pos).mp hdiv_lt
    linarith
  have hfwd_gt : α * ρ * Real.sqrt (G.degree i) <
      rpprOpt G α (2 * ρ) s i - pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i := by
    rw [hxB0, zero_sub]; linarith
  have hlam : 0 ≤ α * ρ * Real.sqrt (G.degree i) :=
    mul_nonneg (mul_nonneg hα0.le hρ) (Real.sqrt_nonneg _)
  have hTB_pos : 0 < rpprProxGrad G α ρ s (rpprOpt G α (2 * ρ) s) i := by
    rw [rpprProxGrad_apply]
    exact (softThreshold_pos_iff hlam).mpr hfwd_gt
  have hmono :
      rpprProxGrad G α ρ s (rpprOpt G α (2 * ρ) s) i ≤
        rpprProxGrad G α ρ s (rpprOpt G α ρ s) i :=
    rpprProxGrad_mono G hα1 s (rpprOpt G α ρ s) (rpprOpt G α (2 * ρ) s)
      (fun j ↦ rpprOpt_anti G hα0 hα1 hρ (by linarith) hs j) i
  rw [rpprProxGrad_rpprOpt G hα0 hα1 hρ s] at hmono
  exact (mem_rpprOptSupp_iff G α ρ s i).mpr (ne_of_gt (lt_of_lt_of_le hTB_pos hmono))

/-- Every index in `spuriousStepSet G α ρ s k` lies in `inactiveLargeB G α ρ s`, and in
particular has `(B)`-margin at least `ρ * α`. -/
theorem spuriousStepSet_subset_inactiveLargeB {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 ≤ ρ) {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j)
    (hdeg : ∀ j : V, 0 < G.degree j) (k : ℕ) :
    spuriousStepSet G α ρ s k ⊆ inactiveLargeB G α ρ s := by
  intro i hi
  obtain ⟨_, hxA0⟩ := (mem_spuriousStepSet_iff G α ρ s k i).mp hi
  have hxB0 : rpprOpt G α (2 * ρ) s i = 0 := by
    have hanti := rpprOpt_anti G hα0 hα1 hρ (ρ' := 2 * ρ) (by linarith) hs i
    have hnonneg := rpprOpt_nonneg G hα0 hα1 (by linarith : 0 ≤ 2 * ρ) hs i
    linarith
  rw [mem_inactiveLargeB_iff]
  refine ⟨hxB0, ?_⟩
  by_contra hlt
  push Not at hlt
  have hsmall : i ∈ inactiveSmallB G α ρ s :=
    (mem_inactiveSmallB_iff G α ρ s i).mpr ⟨hxB0, hlt⟩
  have hsupp := two_tier_split G hα0 hα1 hρ hs hdeg hsmall
  exact (mem_rpprOptSupp_iff G α ρ s i).mp hsupp hxA0

end SlackAndTwoTier

/-! ### 3. Running-Time Decomposition, Spurious-Work Series, and Work Bound -/

section WorkBoundProofs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma vol_union_le (S T : Finset V) :
    G.vol (S ∪ T) ≤ G.vol S + G.vol T := by
  classical
  rw [SimpleGraph.vol_def, SimpleGraph.vol_def, SimpleGraph.vol_def]
  have h := Finset.sum_union_inter (f := fun i ↦ G.degree i) (s₁ := S) (s₂ := T)
  omega

private lemma supportFinset_fistaY_succ_subset (α ρ : ℝ) (s : EuclideanSpace ℝ V) (m : ℕ) :
    supportFinset (rpprFistaY G α (2 * ρ) s (m + 1)) ⊆
      supportFinset (rpprFistaX G α (2 * ρ) s (m + 1)) ∪
        supportFinset (rpprFistaX G α (2 * ρ) s m) := by
  intro i hi
  rw [mem_supportFinset_iff] at hi
  rw [Finset.mem_union, mem_supportFinset_iff, mem_supportFinset_iff]
  by_contra hnone
  push Not at hnone
  have hy := congrFun (congrArg WithLp.ofLp (rpprFistaY_succ G α (2 * ρ) s m)) i
  change rpprFistaY G α (2 * ρ) s (m + 1) i =
    rpprFistaX G α (2 * ρ) s (m + 1) i +
      fistaMomentum 1 α * (rpprFistaX G α (2 * ρ) s (m + 1) i -
        rpprFistaX G α (2 * ρ) s m i) at hy
  rw [hnone.1, hnone.2, sub_zero, mul_zero, add_zero] at hy
  exact hi hy

private lemma supportFinset_fistaX_succ_subset (α ρ : ℝ) (s : EuclideanSpace ℝ V) (k : ℕ) :
    supportFinset (rpprFistaX G α (2 * ρ) s (k + 1)) ⊆
      rpprOptSupp G α ρ s ∪ spuriousStepSet G α ρ s k := by
  intro i hi
  rw [Finset.mem_union, spuriousStepSet_def]
  by_cases hS : i ∈ rpprOptSupp G α ρ s
  · exact Or.inl hS
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨hi, hS⟩)

private lemma sum_shift_one_le (f : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (if 1 ≤ k then f (k - 1) else 0) ≤ ∑ k ∈ Finset.range N, f k := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have hz : (if 1 ≤ (0 : ℕ) then f (0 - 1) else 0) = 0 := by simp
    rw [hz, add_zero]
    calc ∑ k ∈ Finset.range n, (if 1 ≤ k + 1 then f (k + 1 - 1) else 0)
        = ∑ k ∈ Finset.range n, f k := Finset.sum_congr rfl fun k _ ↦ by simp
      _ ≤ ∑ k ∈ Finset.range (n + 1), f k := by
          rw [Finset.sum_range_succ]; exact Nat.le_add_right _ _

private lemma sum_shift_two_le (f : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (if 2 ≤ k then f (k - 2) else 0) ≤ ∑ k ∈ Finset.range N, f k := by
  rcases N with _ | _ | n
  · simp
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.reduceLeDiff, add_zero]
    calc ∑ k ∈ Finset.range n, (if 2 ≤ k + 1 + 1 then f (k + 1 + 1 - 2) else 0)
        = ∑ k ∈ Finset.range n, f k := Finset.sum_congr rfl fun k _ ↦ by
          have h2 : 2 ≤ k + 1 + 1 := by omega
          simp [h2]
      _ ≤ ∑ k ∈ Finset.range (n + 1 + 1), f k := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]; omega

/-- Running-time decomposition: total degree-weighted FISTA work over `N` iterations on `F_{2ρ}`
is bounded by `2 * N * vol(S_A) + 3 * ∑_{k=0}^{N-1} vol(\widetilde{A}_k)`. -/
theorem rpprFistaTotalWork_le (α ρ : ℝ) (s : EuclideanSpace ℝ V) (N : ℕ) :
    rpprFistaTotalWork G α (2 * ρ) s N ≤
      2 * N * G.vol (rpprOptSupp G α ρ s) +
        3 * ∑ k ∈ Finset.range N, G.vol (spuriousStepSet G α ρ s k) := by
  classical
  set S := rpprOptSupp G α ρ s
  set A : ℕ → Finset V := spuriousStepSet G α ρ s
  have hx_bound : ∀ k : ℕ,
      G.vol (supportFinset (rpprFistaX G α (2 * ρ) s (k + 1))) ≤
        G.vol S + G.vol (A k) := fun k ↦
    (G.vol_mono (supportFinset_fistaX_succ_subset G α ρ s k)).trans
      (vol_union_le G S (A k))
  have hy_bound : ∀ k : ℕ,
      G.vol (supportFinset (rpprFistaY G α (2 * ρ) s k)) ≤
        G.vol S + (if 1 ≤ k then G.vol (A (k - 1)) else 0) +
          (if 2 ≤ k then G.vol (A (k - 2)) else 0) := by
    intro k
    rcases k with _ | _ | t
    · simp
    · have hsub : supportFinset (rpprFistaY G α (2 * ρ) s 1) ⊆ S ∪ A 0 := by
        refine (supportFinset_fistaY_succ_subset G α ρ s 0).trans ?_
        rw [rpprFistaX_zero, supportFinset_zero, Finset.union_empty]
        exact supportFinset_fistaX_succ_subset G α ρ s 0
      have hvol := (G.vol_mono hsub).trans (vol_union_le G S (A 0))
      simpa using hvol
    · have hsub : supportFinset (rpprFistaY G α (2 * ρ) s (t + 2)) ⊆ S ∪ (A (t + 1) ∪ A t) := by
        intro i hi
        have h1 : i ∈ supportFinset (rpprFistaX G α (2 * ρ) s (t + 2)) → i ∈ S ∪ A (t + 1) :=
          fun h ↦ supportFinset_fistaX_succ_subset G α ρ s (t + 1) h
        have h0 : i ∈ supportFinset (rpprFistaX G α (2 * ρ) s (t + 1)) → i ∈ S ∪ A t :=
          fun h ↦ supportFinset_fistaX_succ_subset G α ρ s t h
        have hy := supportFinset_fistaY_succ_subset G α ρ s (t + 1) hi
        simp only [Finset.mem_union] at h1 h0 hy ⊢
        tauto
      have hvol := (G.vol_mono hsub).trans (vol_union_le G S (A (t + 1) ∪ A t))
      have hvol2 := hvol.trans (Nat.add_le_add_left (vol_union_le G (A (t + 1)) (A t)) _)
      simpa [← add_assoc] using hvol2
  have hstep : ∀ k : ℕ, rpprFistaIterWork G α (2 * ρ) s k ≤
      2 * G.vol S + G.vol (A k) + (if 1 ≤ k then G.vol (A (k - 1)) else 0) +
        (if 2 ≤ k then G.vol (A (k - 2)) else 0) := by
    intro k; rw [rpprFistaIterWork_def, iterWork_def]
    have hsum := Nat.add_le_add (hy_bound k) (hx_bound k); omega
  calc rpprFistaTotalWork G α (2 * ρ) s N
      = ∑ k ∈ Finset.range N, rpprFistaIterWork G α (2 * ρ) s k := rpprFistaTotalWork_def _ _ _ _ _
    _ ≤ ∑ k ∈ Finset.range N, (2 * G.vol S + G.vol (A k) +
          (if 1 ≤ k then G.vol (A (k - 1)) else 0) +
          (if 2 ≤ k then G.vol (A (k - 2)) else 0)) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = N * (2 * G.vol S) + ∑ k ∈ Finset.range N, G.vol (A k) +
          ∑ k ∈ Finset.range N, (if 1 ≤ k then G.vol (A (k - 1)) else 0) +
          ∑ k ∈ Finset.range N, (if 2 ≤ k then G.vol (A (k - 2)) else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 2 * N * G.vol S + 3 * ∑ k ∈ Finset.range N, G.vol (A k) := by
        have h1 := sum_shift_one_le (fun k ↦ G.vol (A k)) N
        have h2 := sum_shift_two_le (fun k ↦ G.vol (A k)) N
        rw [show N * (2 * G.vol S) = 2 * N * G.vol S by ring]; omega

private lemma vol_spuriousStepSet_le_step {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 < ρ) (hdeg : ∀ j : V, 0 < G.degree j) (v : V) {B : Finset V}
    (hB : ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ B) (k : ℕ) :
    (G.vol (spuriousStepSet G α ρ (seedVec v) k) : ℝ) ≤
      (Real.sqrt (G.vol B) / (ρ * α)) *
        (2 * ‖rpprFistaY G α (2 * ρ) (seedVec v) k - rpprOpt G α (2 * ρ) (seedVec v)‖) := by
  set s := seedVec v
  set A_k := spuriousStepSet G α ρ s k
  set y_k := rpprFistaY G α (2 * ρ) s k
  set xB := rpprOpt G α (2 * ρ) s
  have hsubA : A_k ⊆ spuriousActiveSet G α ρ 1 s y_k :=
    spuriousStepSet_subset_spuriousActiveSet G hα0 hα1 hρ.le (seedVec_nonneg v) k
  have hsubL : A_k ⊆ inactiveLargeB G α ρ s :=
    spuriousStepSet_subset_inactiveLargeB G hα0 hα1 hρ.le (seedVec_nonneg v) hdeg k
  have hpoint : ∀ i ∈ A_k,
      ρ * α * Real.sqrt (G.degree i) ≤
        |rpprForward G α 1 s y_k i - rpprForward G α 1 s xB i| := by
    intro i hi
    have hmarg : ρ * α ≤ marginB G α ρ s i := ((mem_inactiveLargeB_iff G α ρ s i).mp (hsubL hi)).2
    have hjump := coord_jump G hα0 hα1 hρ.le zero_lt_one (seedVec_nonneg v) y_k (hsubA hi)
    rw [one_mul] at hjump
    exact (mul_le_mul_of_nonneg_right hmarg (Real.sqrt_nonneg _)).trans hjump.le
  have hsum_deg :
      ρ * α * (G.vol A_k : ℝ) ≤
        ∑ i ∈ A_k, Real.sqrt (G.degree i) *
          |rpprForward G α 1 s y_k i - rpprForward G α 1 s xB i| := by
    rw [SimpleGraph.vol_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hsq : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc ρ * α * (G.degree i : ℝ)
        = ρ * α * (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) := by rw [hsq]
      _ = Real.sqrt (G.degree i) * (ρ * α * Real.sqrt (G.degree i)) := by ring
      _ ≤ Real.sqrt (G.degree i) * |rpprForward G α 1 s y_k i - rpprForward G α 1 s xB i| :=
          mul_le_mul_of_nonneg_left (hpoint i hi) (Real.sqrt_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A_k (fun i ↦ Real.sqrt (G.degree i))
    (fun i ↦ |rpprForward G α 1 s y_k i - rpprForward G α 1 s xB i|)
  have hB_sum : ∑ i ∈ A_k, (Real.sqrt (G.degree i)) ^ 2 ≤ (G.vol B : ℝ) := by
    have hA : ∑ i ∈ A_k, (Real.sqrt (G.degree i)) ^ 2 = (G.vol A_k : ℝ) := by
      rw [SimpleGraph.vol_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    exact hA.symm ▸ (by exact_mod_cast G.vol_mono (hB k))
  have hnorm_sum : ∑ i ∈ A_k, |rpprForward G α 1 s y_k i - rpprForward G α 1 s xB i| ^ 2 ≤
      ‖rpprForward G α 1 s y_k - rpprForward G α 1 s xB‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have heq : ∑ i ∈ A_k, |rpprForward G α 1 s y_k i - rpprForward G α 1 s xB i| ^ 2 =
        ∑ i ∈ A_k, ((rpprForward G α 1 s y_k - rpprForward G α 1 s xB) i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs]; rfl
    exact heq.symm ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hcs_sq : (ρ * α * (G.vol A_k : ℝ)) ^ 2 ≤
      (G.vol B : ℝ) * ‖rpprForward G α 1 s y_k - rpprForward G α 1 s xB‖ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hsum_deg 2).trans
      (hcs.trans (mul_le_mul hB_sum hnorm_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Nat.cast_nonneg _)))
  have hcs_rt : ρ * α * (G.vol A_k : ℝ) ≤
      Real.sqrt (G.vol B) * ‖rpprForward G α 1 s y_k - rpprForward G α 1 s xB‖ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ * α * (G.vol A_k : ℝ)),
      ← Real.sqrt_sq (norm_nonneg (rpprForward G α 1 s y_k - rpprForward G α 1 s xB)),
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hcs_sq
  have hfwd_lip : ‖rpprForward G α 1 s y_k - rpprForward G α 1 s xB‖ ≤ 2 * ‖y_k - xB‖ := by
    have hdiff : rpprForward G α 1 s y_k - rpprForward G α 1 s xB =
        (y_k - xB) - (pagerankGrad G α s y_k - pagerankGrad G α s xB) := by
      rw [rpprForward_def, rpprForward_def, one_smul, one_smul]; abel
    have hgrad := (hasLipschitzGrad_pagerankSmooth G hα0.le hα1 s).lipschitz y_k xB
    rw [one_mul] at hgrad
    have htri := norm_sub_le (y_k - xB) (pagerankGrad G α s y_k - pagerankGrad G α s xB)
    rw [← hdiff] at htri; linarith
  have hmul_le :
      ρ * α * (G.vol A_k : ℝ) ≤ Real.sqrt (G.vol B) * (2 * ‖y_k - xB‖) :=
    hcs_rt.trans (mul_le_mul_of_nonneg_left hfwd_lip (Real.sqrt_nonneg _))
  have hra : 0 < ρ * α := mul_pos hρ hα0
  rw [div_mul_eq_mul_div, le_div_iff₀ hra]
  linarith

private lemma sum_norm_rpprFistaY_sub_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {v : V} (hv : 0 < G.degree v) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        (2 * ‖rpprFistaY G α ρ (seedVec v) k - rpprOpt G α ρ (seedVec v)‖) ≤
      24 / Real.sqrt α := by
  have hsqa_pos : 0 < Real.sqrt α := Real.sqrt_pos.2 hα0
  have hsqa_le : Real.sqrt α ≤ 1 := Real.sqrt_le_one.2 hα1
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ M =>
    have h0 : 2 * ‖rpprFistaY G α ρ (seedVec v) 0 - rpprOpt G α ρ (seedVec v)‖ ≤
        4 / Real.sqrt α := by
      have h0sq := norm_rpprFistaY_zero_sub_sq_le G hα0 hα1 hρ hv
      have h0le : ‖rpprFistaY G α ρ (seedVec v) 0 - rpprOpt G α ρ (seedVec v)‖ ≤ 2 :=
        (Real.le_sqrt_of_sq_le h0sq).trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
      have h4le : (4 : ℝ) ≤ 4 / Real.sqrt α := (le_div_iff₀ hsqa_pos).mpr (by linarith)
      linarith
    set q : ℝ := 1 - Real.sqrt α
    set r : ℝ := Real.sqrt q
    have hq0 : 0 ≤ q := sub_nonneg.2 hsqa_le
    have hq1 : q < 1 := sub_lt_self 1 hsqa_pos
    have hr0 : 0 ≤ r := Real.sqrt_nonneg q
    have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa only [one_pow] using hq1)
    have hterm : ∀ m : ℕ,
        2 * ‖rpprFistaY G α ρ (seedVec v) (m + 1) - rpprOpt G α ρ (seedVec v)‖ ≤ 10 * r ^ m := by
      intro m
      have hmsq := norm_rpprFistaY_sub_sq_le G hα0 hα1 hρ hv (m + 1) (Nat.succ_pos m)
      rw [Nat.add_sub_cancel] at hmsq
      have hrt : ‖rpprFistaY G α ρ (seedVec v) (m + 1) - rpprOpt G α ρ (seedVec v)‖ ≤
          Real.sqrt 20 * r ^ m := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
          ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hq0]
        exact hmsq
      have h20 : Real.sqrt 20 ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have hpow0 : 0 ≤ r ^ m := pow_nonneg hr0 m
      nlinarith
    have hgeom : ∑ m ∈ Finset.range M, r ^ m ≤ 2 / Real.sqrt α := by
      have h1r_pos : 0 < 1 - r := sub_pos.2 hr1
      have hmul_eq : (1 - r) * ∑ m ∈ Finset.range M, r ^ m = 1 - r ^ M := by
        induction M with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have hsum_le : ∑ m ∈ Finset.range M, r ^ m ≤ 1 / (1 - r) := by
        rw [le_div_iff₀' h1r_pos, hmul_eq]
        exact sub_le_self 1 (pow_nonneg hr0 M)
      have hinv : 1 / (1 - r) ≤ 2 / Real.sqrt α := by
        have hprod : (1 - r) * (1 + r) = Real.sqrt α := by
          have hr2 : r ^ 2 = q := Real.sq_sqrt hq0
          dsimp only [q] at hr2
          linarith
        have h1pr : 1 + r ≤ 2 := by linarith
        rw [div_le_div_iff₀ h1r_pos hsqa_pos, one_mul, ← hprod]
        nlinarith [h1r_pos]
      exact hsum_le.trans hinv
    have hsumM :
        ∑ m ∈ Finset.range M,
            2 * ‖rpprFistaY G α ρ (seedVec v) (m + 1) - rpprOpt G α ρ (seedVec v)‖ ≤
          20 / Real.sqrt α := by
      calc ∑ m ∈ Finset.range M,
              2 * ‖rpprFistaY G α ρ (seedVec v) (m + 1) - rpprOpt G α ρ (seedVec v)‖
          ≤ ∑ m ∈ Finset.range M, 10 * r ^ m := Finset.sum_le_sum fun m _ ↦ hterm m
        _ = 10 * ∑ m ∈ Finset.range M, r ^ m := (Finset.mul_sum _ _ _).symm
        _ ≤ 10 * (2 / Real.sqrt α) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ = 20 / Real.sqrt α := by ring
    calc ∑ k ∈ Finset.range (M + 1),
            2 * ‖rpprFistaY G α ρ (seedVec v) k - rpprOpt G α ρ (seedVec v)‖
        = (∑ k ∈ Finset.range M,
            2 * ‖rpprFistaY G α ρ (seedVec v) (k + 1) - rpprOpt G α ρ (seedVec v)‖) +
          2 * ‖rpprFistaY G α ρ (seedVec v) 0 - rpprOpt G α ρ (seedVec v)‖ :=
          Finset.sum_range_succ' _ _
      _ ≤ 20 / Real.sqrt α + 4 / Real.sqrt α := add_le_add hsumM h0
      _ = 24 / Real.sqrt α := by ring

/-- Cumulative spurious-volume bound: for any `B : Finset V` confining `spuriousStepSet` at all
steps, `∑ k < N, vol(\widetilde{A}_k) ≤ 24 * √(vol(B)) / (ρ * α^(3/2))` for every `N : ℕ`. -/
theorem sum_vol_spuriousStepSet_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    (hdeg : ∀ j : V, 0 < G.degree j) (v : V) {B : Finset V}
    (hB : ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ B) (N : ℕ) :
    ∑ k ∈ Finset.range N, (G.vol (spuriousStepSet G α ρ (seedVec v) k) : ℝ) ≤
      24 * Real.sqrt (G.vol B) / (ρ * α ^ (3 / 2 : ℝ)) := by
  have hstep : ∀ k : ℕ,
      (G.vol (spuriousStepSet G α ρ (seedVec v) k) : ℝ) ≤
        (Real.sqrt (G.vol B) / (ρ * α)) *
          (2 * ‖rpprFistaY G α (2 * ρ) (seedVec v) k - rpprOpt G α (2 * ρ) (seedVec v)‖) :=
    fun k ↦ vol_spuriousStepSet_le_step G hα0 hα1 hρ hdeg v hB k
  have hsum_y := sum_norm_rpprFistaY_sub_le G hα0 hα1 (by linarith : 0 ≤ 2 * ρ) (hdeg v) N
  have hrpow : α * Real.sqrt α = α ^ (3 / 2 : ℝ) := by
    calc α * Real.sqrt α
        = α ^ (1 : ℝ) * α ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = α ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hα0 1 (1 / 2)).symm
      _ = α ^ (3 / 2 : ℝ) := by norm_num
  calc ∑ k ∈ Finset.range N, (G.vol (spuriousStepSet G α ρ (seedVec v) k) : ℝ)
      ≤ ∑ k ∈ Finset.range N, (Real.sqrt (G.vol B) / (ρ * α)) *
          (2 * ‖rpprFistaY G α (2 * ρ) (seedVec v) k - rpprOpt G α (2 * ρ) (seedVec v)‖) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (Real.sqrt (G.vol B) / (ρ * α)) * ∑ k ∈ Finset.range N,
          (2 * ‖rpprFistaY G α (2 * ρ) (seedVec v) k - rpprOpt G α (2 * ρ) (seedVec v)‖) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.sqrt (G.vol B) / (ρ * α)) * (24 / Real.sqrt α) :=
        mul_le_mul_of_nonneg_left hsum_y (by positivity)
    _ = 24 * Real.sqrt (G.vol B) / (ρ * α ^ (3 / 2 : ℝ)) := by
        rw [← hrpow]; ring

/-- Summability of the spurious step volume series `∑' k, vol(\widetilde{A}_k)` when all
spurious activations remain inside `B`. -/
theorem summable_vol_spuriousStepSet {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    (hdeg : ∀ j : V, 0 < G.degree j) (v : V) {B : Finset V}
    (hB : ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ B) :
    Summable fun k : ℕ ↦ (G.vol (spuriousStepSet G α ρ (seedVec v) k) : ℝ) :=
  summable_of_sum_range_le (fun _ ↦ Nat.cast_nonneg _)
    (sum_vol_spuriousStepSet_le G hα0 hα1 hρ hdeg v hB)

/-- Infinite-series cumulative spurious-volume bound
`∑' k, vol(\widetilde{A}_k) ≤ 24 * √(vol(B)) / (ρ * α^(3/2))`. -/
theorem tsum_vol_spuriousStepSet_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    (hdeg : ∀ j : V, 0 < G.degree j) (v : V) {B : Finset V}
    (hB : ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ B) :
    ∑' k : ℕ, (G.vol (spuriousStepSet G α ρ (seedVec v) k) : ℝ) ≤
      24 * Real.sqrt (G.vol B) / (ρ * α ^ (3 / 2 : ℝ)) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ Nat.cast_nonneg _)
    (sum_vol_spuriousStepSet_le G hα0 hα1 hρ hdeg v hB)

/-- Target FISTA stopping iteration `N_ε`: `0` if `α / 2 ≤ ε`, and `⌈log(α / ε) / √α⌉`
otherwise. -/
noncomputable def rpprTargetIter (α ε : ℝ) : ℕ :=
  if α / 2 ≤ ε then 0 else Nat.ceil (Real.log (α / ε) / Real.sqrt α)

/-- Definitional expansion of `rpprTargetIter`. -/
theorem rpprTargetIter_def (α ε : ℝ) :
    rpprTargetIter α ε =
      if α / 2 ≤ ε then 0 else Nat.ceil (Real.log (α / ε) / Real.sqrt α) := rfl

private lemma rpprObj_targetIter_le {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (hε0 : 0 < ε) {v : V} (hv : 0 < G.degree v) :
    rpprObj G α (2 * ρ) (seedVec v)
        (rpprFistaX G α (2 * ρ) (seedVec v) (rpprTargetIter α ε)) -
      rpprObj G α (2 * ρ) (seedVec v) (rpprOpt G α (2 * ρ) (seedVec v)) ≤ ε := by
  rw [rpprTargetIter_def]
  split_ifs with hε
  · rw [rpprFistaX_zero]
    exact (initial_gap_le_half G hα0 hα1 (by linarith) hv).trans hε
  · push Not at hε
    set N := Nat.ceil (Real.log (α / ε) / Real.sqrt α)
    have hrate := rppr_fista_rate G hα0 hα1 (ρ := 2 * ρ) (by linarith) hv N
    have hq0 : 0 ≤ 1 - Real.sqrt α := sub_nonneg.2 (Real.sqrt_le_one.2 hα1)
    have hexp_base : 1 - Real.sqrt α ≤ Real.exp (-Real.sqrt α) := by
      linarith [Real.add_one_le_exp (-Real.sqrt α)]
    have hexp_pow : (1 - Real.sqrt α) ^ N ≤ Real.exp (-(N : ℝ) * Real.sqrt α) := by
      have h1 := pow_le_pow_left₀ hq0 hexp_base N
      rw [← Real.exp_nat_mul] at h1
      simpa [mul_neg, neg_mul] using h1
    have hsqa : 0 < Real.sqrt α := Real.sqrt_pos.2 hα0
    have hN : Real.log (α / ε) ≤ (N : ℝ) * Real.sqrt α :=
      (div_le_iff₀ hsqa).mp (Nat.le_ceil _)
    have hexp_eps : Real.exp (-(N : ℝ) * Real.sqrt α) ≤ ε / α := by
      have hle : Real.exp (-(N : ℝ) * Real.sqrt α) ≤ Real.exp (-Real.log (α / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (div_pos hα0 hε0), inv_div] at hle
      exact hle
    calc rpprObj G α (2 * ρ) (seedVec v) (rpprFistaX G α (2 * ρ) (seedVec v) N) -
            rpprObj G α (2 * ρ) (seedVec v) (rpprOpt G α (2 * ρ) (seedVec v))
        ≤ α * (1 - Real.sqrt α) ^ N := hrate
      _ ≤ α * (ε / α) := mul_le_mul_of_nonneg_left (hexp_pow.trans hexp_eps) hα0.le
      _ = ε := mul_div_cancel₀ ε hα0.ne'

private lemma rpprTargetIter_le {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) :
    (rpprTargetIter α ε : ℝ) ≤ 3 * max (Real.log (α / ε)) 0 / Real.sqrt α := by
  have hsqa_pos : 0 < Real.sqrt α := Real.sqrt_pos.2 hα0
  have hsqa_le : Real.sqrt α ≤ 1 := Real.sqrt_le_one.2 hα1
  rw [rpprTargetIter_def]
  split_ifs with hε
  · simp only [Nat.cast_zero]
    positivity
  · push Not at hε
    have hgt2 : 2 < α / ε := (lt_div_iff₀ hε0).mpr (by linarith)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_gt : (1 / 2 : ℝ) < Real.log (α / ε) :=
      hlog2.trans (Real.log_lt_log zero_lt_two hgt2)
    have hlog_nonneg : 0 ≤ Real.log (α / ε) := by linarith
    have hceil : (Nat.ceil (Real.log (α / ε) / Real.sqrt α) : ℝ) ≤
        Real.log (α / ε) / Real.sqrt α + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlog_nonneg hsqa_pos.le)).le
    have h1_le : 1 ≤ 2 * Real.log (α / ε) / Real.sqrt α := by
      have h1_sq : 1 ≤ 1 / Real.sqrt α := one_le_div hsqa_pos |>.mpr hsqa_le
      have hdiv : 1 / Real.sqrt α ≤ 2 * Real.log (α / ε) / Real.sqrt α :=
        div_le_div_of_nonneg_right (by linarith) hsqa_pos.le
      exact h1_sq.trans hdiv
    rw [max_eq_left hlog_nonneg]
    calc (Nat.ceil (Real.log (α / ε) / Real.sqrt α) : ℝ)
        ≤ Real.log (α / ε) / Real.sqrt α + 1 := hceil
      _ ≤ Real.log (α / ε) / Real.sqrt α + 2 * Real.log (α / ε) / Real.sqrt α :=
          add_le_add le_rfl h1_le
      _ = 3 * Real.log (α / ε) / Real.sqrt α := by ring

/-- Total degree-weighted FISTA complexity bound for the over-regularized RPPR problem `F_{2ρ}`,
valid for all positive tolerances `0 < ε` via `max (Real.log (α / ε)) 0`. -/
theorem double_reg_work_all_eps {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    (hε0 : 0 < ε) (hdeg : ∀ j : V, 0 < G.degree j) (v : V) {B : Finset V}
    (hB : ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ B) :
    rpprObj G α (2 * ρ) (seedVec v)
          (rpprFistaX G α (2 * ρ) (seedVec v) (rpprTargetIter α ε)) -
        rpprObj G α (2 * ρ) (seedVec v) (rpprOpt G α (2 * ρ) (seedVec v)) ≤ ε ∧
      (rpprFistaTotalWork G α (2 * ρ) (seedVec v) (rpprTargetIter α ε) : ℝ) ≤
        72 * (max (Real.log (α / ε)) 0 / (ρ * Real.sqrt α) +
          Real.sqrt (G.vol B) / (ρ * α ^ (3 / 2 : ℝ))) := by
  refine ⟨rpprObj_targetIter_le G hα0 hα1 hρ.le hε0 (hdeg v), ?_⟩
  set N := rpprTargetIter α ε
  have hwork : (rpprFistaTotalWork G α (2 * ρ) (seedVec v) N : ℝ) ≤
      2 * (N : ℝ) * (G.vol (rpprOptSupp G α ρ (seedVec v)) : ℝ) +
        3 * ∑ k ∈ Finset.range N, (G.vol (spuriousStepSet G α ρ (seedVec v) k) : ℝ) := by
    exact_mod_cast rpprFistaTotalWork_le G α ρ (seedVec v) N
  have hSA := vol_rpprOptSupp_seedVec_le G hα0 hα1 hρ v
  have hN := rpprTargetIter_le hα0 hα1 hε0
  have hcore : 2 * (N : ℝ) * (G.vol (rpprOptSupp G α ρ (seedVec v)) : ℝ) ≤
      72 * (max (Real.log (α / ε)) 0 / (ρ * Real.sqrt α)) := by
    have hmul1 : 2 * (N : ℝ) * (G.vol (rpprOptSupp G α ρ (seedVec v)) : ℝ) ≤
        2 * (3 * max (Real.log (α / ε)) 0 / Real.sqrt α) * (1 / ρ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN zero_le_two) hSA (Nat.cast_nonneg _)
        (by positivity)
    have hpos : 0 ≤ max (Real.log (α / ε)) 0 / (ρ * Real.sqrt α) := by positivity
    calc 2 * (N : ℝ) * (G.vol (rpprOptSupp G α ρ (seedVec v)) : ℝ)
        ≤ 6 * (max (Real.log (α / ε)) 0 / (ρ * Real.sqrt α)) := hmul1.trans_eq (by ring)
      _ ≤ 72 * (max (Real.log (α / ε)) 0 / (ρ * Real.sqrt α)) := by linarith
  have hsp : 3 * ∑ k ∈ Finset.range N, (G.vol (spuriousStepSet G α ρ (seedVec v) k) : ℝ) ≤
      72 * (Real.sqrt (G.vol B) / (ρ * α ^ (3 / 2 : ℝ))) := by
    have hs := sum_vol_spuriousStepSet_le G hα0 hα1 hρ hdeg v hB N
    exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans_eq (by ring)
  linarith

/-- Total degree-weighted FISTA complexity bound for the over-regularized RPPR problem `F_{2ρ}`
at accuracy `0 < ε ≤ α`: at `N = rpprTargetIter α ε`, suboptimality is at most `ε` and total work
is bounded by `72 * (log(α / ε) / (ρ * √α) + √(vol(B)) / (ρ * α^(3/2)))`. -/
theorem double_reg_work {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (hε0 : 0 < ε)
    (hεα : ε ≤ α) (hdeg : ∀ j : V, 0 < G.degree j) (v : V) {B : Finset V}
    (hB : ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ B) :
    rpprObj G α (2 * ρ) (seedVec v)
          (rpprFistaX G α (2 * ρ) (seedVec v) (rpprTargetIter α ε)) -
        rpprObj G α (2 * ρ) (seedVec v) (rpprOpt G α (2 * ρ) (seedVec v)) ≤ ε ∧
      (rpprFistaTotalWork G α (2 * ρ) (seedVec v) (rpprTargetIter α ε) : ℝ) ≤
        72 * (Real.log (α / ε) / (ρ * Real.sqrt α) +
          Real.sqrt (G.vol B) / (ρ * α ^ (3 / 2 : ℝ))) := by
  have h := double_reg_work_all_eps G hα0 hα1 hρ hε0 hdeg v hB
  rwa [max_eq_left (Real.log_nonneg ((one_le_div hε0).mpr hεα))] at h

end WorkBoundProofs

end Papers.arxiv_2602_21138

end
