module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohini Bariya, "Duality in Optimization: A
   Visual Tutorial", arXiv:2609.23751v1, https://arxiv.org/abs/2609.23751v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Lagrangian Relaxation, Weak Duality, Two-Player Games, and Dual Concavity

Formalization of Section 2 ("A Constrained Optimization Problem") of Mohini Bariya,
*Duality in Optimization: A Visual Tutorial* (`arXiv:2609.23751`), together with the
generalized constraint formulation (`c(x) ≤ 0`) and the weak-duality sign discrepancy
counterexample for line 220 (`λ ≥ 0`).

## Main declarations

- `Papers.«arxiv-2609.23751».feasibilityIndicator`,
  `Papers.«arxiv-2609.23751».penalizedObjective`,
  `Papers.«arxiv-2609.23751».linearPenalty`,
  `Papers.«arxiv-2609.23751».lagrangian`,
  `Papers.«arxiv-2609.23751».generalLagrangian`,
  `Papers.«arxiv-2609.23751».dualFun`,
  `Papers.«arxiv-2609.23751».generalDualFun`,
  `Papers.«arxiv-2609.23751».dualValue`,
  `Papers.«arxiv-2609.23751».generalDualValue`,
  `Papers.«arxiv-2609.23751».primalValue`,
  `Papers.«arxiv-2609.23751».dualOptValue`.
- `Papers.«arxiv-2609.23751».linearPenalty_le_feasibilityIndicator`: the linear relaxation
  `-λ * x` for `λ ≤ 0` bounds the feasibility indicator from below.
- `Papers.«arxiv-2609.23751».iSup_Iic_zero_lagrangian_eq_penalizedObjective`,
  `Papers.«arxiv-2609.23751».primal_minmax_eq_primalValue`: exact primal min-max
  reformulation over `λ ≤ 0`.
- `Papers.«arxiv-2609.23751».dualOptValue_le_primalValue`,
  `Papers.«arxiv-2609.23751».general_weak_duality`: weak duality for `λ ≤ 0`.
- `Papers.«arxiv-2609.23751».saddlePoint_optimality`,
  `Papers.«arxiv-2609.23751».saddlePoint_of_primal_dual_eq`: two-player game saddle-point
  optimality equivalence.
- `Papers.«arxiv-2609.23751».convex_hypograph_dualFun`,
  `Papers.«arxiv-2609.23751».concaveOn_dualValue`,
  `Papers.«arxiv-2609.23751».concaveOn_generalDualValue`: concavity of the Lagrangian dual
  function for arbitrary (possibly nonconvex) objectives.
- `Papers.«arxiv-2609.23751».dual_nonneg_weak_duality_counterexample`: counterexample to
  weak duality over `λ ≥ 0` (line 220 sign discrepancy).

## Source correspondence

- Section 2 (`\label{fig:Ix}`, penalized objective, Lagrangian, primal min-max):
  `feasibilityIndicator`, `penalizedObjective`, `linearPenalty`, `lagrangian`,
  `linearPenalty_le_feasibilityIndicator`, `iSup_Iic_zero_lagrangian_eq_penalizedObjective`,
  `iInf_penalizedObjective_eq_iInf_Iic`, `primal_minmax_eq_primalValue`,
  `dualOptValue_le_primalValue`.
- Section 2 (line 220 dual sign discrepancy): `dual_nonneg_weak_duality_counterexample`.
- Section 2.1 & 2.1.1 (`\label{fig:game}`, two-player game): `saddlePoint_optimality`,
  `saddlePoint_of_primal_dual_eq`.
- Section 2.1.2 (`\label{sec:dualisnicer}`): `convex_hypograph_dualFun`,
  `concaveOn_dualValue`, `convex_hypograph_generalDualFun`, `concaveOn_generalDualValue`.

See `Papers/arxiv_2609_23751/README.md` (Formalization Notes) for discussion of the line 220
dual sign convention (`\lambda \le 0` vs. `\lambda \ge 0`).
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2609_23751

/-! ### Feasibility indicator, penalized objective, and linear relaxation -/

/-- The feasibility indicator `I[x]` for the constraint `x ≤ 0`, equal to `0` when `x ≤ 0`
and `+∞` when `0 < x`. -/
def feasibilityIndicator (x : ℝ) : EReal :=
  VariationalAnalysis.charIndicator {y : ℝ | y ≤ 0} x

/-- Definitional unfolding of `feasibilityIndicator`. -/
theorem feasibilityIndicator_def (x : ℝ) :
    feasibilityIndicator x = VariationalAnalysis.charIndicator {y : ℝ | y ≤ 0} x := rfl

/-- On feasible points `x ≤ 0`, `feasibilityIndicator x` equals `0`. -/
@[simp, grind =]
theorem feasibilityIndicator_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    feasibilityIndicator x = 0 :=
  VariationalAnalysis.charIndicator_of_mem hx

/-- On infeasible points `0 < x`, `feasibilityIndicator x` equals `⊤`. -/
@[simp, grind =]
theorem feasibilityIndicator_of_pos {x : ℝ} (hx : 0 < x) :
    feasibilityIndicator x = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem (not_le_of_gt hx)

/-- The feasibility indicator never takes the value `⊥`. -/
@[simp, grind .]
theorem feasibilityIndicator_ne_bot (x : ℝ) : feasibilityIndicator x ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot {y : ℝ | y ≤ 0} x

/-- The extended-real penalized objective `J(x) = f(x) + I[x]` encoding the constraint
`x ≤ 0`. -/
def penalizedObjective (f : ℝ → ℝ) (x : ℝ) : EReal :=
  (f x : EReal) + feasibilityIndicator x

/-- Definitional unfolding of `penalizedObjective`. -/
theorem penalizedObjective_def (f : ℝ → ℝ) (x : ℝ) :
    penalizedObjective f x = (f x : EReal) + feasibilityIndicator x := rfl

/-- On feasible points `x ≤ 0`, `penalizedObjective f x` equals `(f x : EReal)`. -/
@[simp, grind =]
theorem penalizedObjective_of_nonpos (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    penalizedObjective f x = (f x : EReal) := by
  simp [penalizedObjective_def, hx]

/-- On infeasible points `0 < x`, `penalizedObjective f x` equals `⊤`. -/
@[simp, grind =]
theorem penalizedObjective_of_pos (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    penalizedObjective f x = ⊤ := by
  simp [penalizedObjective_def, hx]

/-- The linear penalty relaxation `I(x) = -λ * x` of the feasibility indicator. -/
def linearPenalty (lam x : ℝ) : ℝ := -lam * x

/-- Definitional unfolding of `linearPenalty`. -/
theorem linearPenalty_def (lam x : ℝ) : linearPenalty lam x = -lam * x := rfl

/-- Pointwise evaluation formula for `linearPenalty`. -/
@[simp]
theorem linearPenalty_apply (lam x : ℝ) : linearPenalty lam x = -lam * x := rfl

/-- For any dual-feasible weight `λ ≤ 0`, the linear penalty `-λ * x` bounds the feasibility
indicator `I[x]` from below everywhere on `ℝ`. -/
theorem linearPenalty_le_feasibilityIndicator {lam : ℝ} (hlam : lam ≤ 0) (x : ℝ) :
    (linearPenalty lam x : EReal) ≤ feasibilityIndicator x := by
  by_cases hx : x ≤ 0
  · rw [feasibilityIndicator_of_nonpos hx, EReal.coe_nonpos]
    exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 hlam) hx
  · rw [feasibilityIndicator_of_pos (lt_of_not_ge hx)]
    exact le_top

/-- When `λ < 0` and `x < 0` (strictly feasible), `linearPenalty lam x` is strictly negative. -/
theorem linearPenalty_neg_of_neg {lam x : ℝ} (hlam : lam < 0) (hx : x < 0) :
    linearPenalty lam x < 0 :=
  mul_neg_of_pos_of_neg (neg_pos.2 hlam) hx

/-- When `λ < 0` and `0 < x` (infeasible), `linearPenalty lam x` is strictly positive. -/
theorem linearPenalty_pos_of_pos {lam x : ℝ} (hlam : lam < 0) (hx : 0 < x) :
    0 < linearPenalty lam x :=
  mul_pos (neg_pos.2 hlam) hx

/-! ### Lagrangians and dual functions -/

/-- The Lagrangian `L(x, λ) = f(x) - λ * x` for `min_x f(x)` subject to `x ≤ 0`. -/
def lagrangian (f : ℝ → ℝ) (x lam : ℝ) : ℝ := f x - lam * x

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def (f : ℝ → ℝ) (x lam : ℝ) : lagrangian f x lam = f x - lam * x := rfl

/-- Pointwise evaluation formula for `lagrangian`. -/
theorem lagrangian_apply (f : ℝ → ℝ) (x lam : ℝ) : lagrangian f x lam = f x - lam * x := rfl

/-- At `λ = 0`, the Lagrangian equals the original objective `f`. -/
@[simp]
theorem lagrangian_zero_right (f : ℝ → ℝ) (x : ℝ) : lagrangian f x 0 = f x := by
  simp [lagrangian_apply]

/-- At the constraint boundary `x = 0`, the Lagrangian equals `f 0` for every `λ`. -/
@[simp]
theorem lagrangian_zero_left (f : ℝ → ℝ) (lam : ℝ) : lagrangian f 0 lam = f 0 := by
  simp [lagrangian_apply]

/-- Decomposition of the Lagrangian as `f(x) + I(x)`. -/
theorem lagrangian_eq_add_linearPenalty (f : ℝ → ℝ) (x lam : ℝ) :
    lagrangian f x lam = f x + linearPenalty lam x := by
  simp [lagrangian_apply, linearPenalty_apply, sub_eq_add_neg]

/-- The Lagrangian `L(x, λ) = f(x) - λ * c(x)` for a general scalar inequality constraint
`c(x) ≤ 0` on an arbitrary space `E`. -/
def generalLagrangian {E : Type*} (f c : E → ℝ) (x : E) (lam : ℝ) : ℝ := f x - lam * c x

/-- Definitional unfolding of `generalLagrangian`. -/
theorem generalLagrangian_def {E : Type*} (f c : E → ℝ) (x : E) (lam : ℝ) :
    generalLagrangian f c x lam = f x - lam * c x := rfl

/-- Pointwise evaluation formula for `generalLagrangian`. -/
theorem generalLagrangian_apply {E : Type*} (f c : E → ℝ) (x : E) (lam : ℝ) :
    generalLagrangian f c x lam = f x - lam * c x := rfl

/-- At `λ = 0`, `generalLagrangian` reduces to the objective `f`. -/
@[simp]
theorem generalLagrangian_zero_right {E : Type*} (f c : E → ℝ) (x : E) :
    generalLagrangian f c x 0 = f x := by
  simp [generalLagrangian_apply]

/-- The extended-real Lagrangian dual function `g(λ) = ⨅ x : ℝ, L(x, λ)`. -/
def dualFun (f : ℝ → ℝ) (lam : ℝ) : EReal :=
  ⨅ x : ℝ, (lagrangian f x lam : EReal)

/-- Definitional unfolding of `dualFun`. -/
theorem dualFun_def (f : ℝ → ℝ) :
    dualFun f = fun lam ↦ ⨅ x : ℝ, (lagrangian f x lam : EReal) := rfl

/-- Pointwise evaluation formula for `dualFun`. -/
theorem dualFun_apply (f : ℝ → ℝ) (lam : ℝ) :
    dualFun f lam = ⨅ x : ℝ, (lagrangian f x lam : EReal) := rfl

/-- Every primal point `x` bounds `dualFun f lam` from above. -/
theorem dualFun_le (f : ℝ → ℝ) (x lam : ℝ) :
    dualFun f lam ≤ (lagrangian f x lam : EReal) :=
  iInf_le (fun y : ℝ ↦ (lagrangian f y lam : EReal)) x

/-- Lower-bound characterization of `dualFun`. -/
theorem le_dualFun_iff {f : ℝ → ℝ} {lam : ℝ} {a : EReal} :
    a ≤ dualFun f lam ↔ ∀ x : ℝ, a ≤ (lagrangian f x lam : EReal) :=
  le_iInf_iff

/-- `dualFun f lam` never equals `⊤`. -/
@[simp, grind .]
theorem dualFun_ne_top (f : ℝ → ℝ) (lam : ℝ) : dualFun f lam ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top (f 0)) <| by
    simpa [lagrangian_zero_left] using dualFun_le f 0 lam

/-- At every `λ`, `dualFun f lam` is at most `f 0`. -/
theorem dualFun_le_f_zero (f : ℝ → ℝ) (lam : ℝ) : dualFun f lam ≤ (f 0 : EReal) := by
  simpa [lagrangian_zero_left] using dualFun_le f 0 lam

/-- At `λ = 0`, `dualFun f 0` equals the unconstrained infimum of `f`. -/
theorem dualFun_zero (f : ℝ → ℝ) : dualFun f 0 = ⨅ x : ℝ, (f x : EReal) := by
  simp [dualFun_apply]

/-- When `x₀` minimizes `x ↦ L(x, λ)` globally, `dualFun f lam` equals `(L(x₀, λ) : EReal)`. -/
theorem dualFun_eq_coe_of_isMinOn {f : ℝ → ℝ} {lam x₀ : ℝ}
    (hmin : IsMinOn (fun x ↦ lagrangian f x lam) Set.univ x₀) :
    dualFun f lam = (lagrangian f x₀ lam : EReal) :=
  le_antisymm (dualFun_le f x₀ lam)
    (le_dualFun_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (hmin (Set.mem_univ x)))

/-- The extended-real Lagrangian dual function `g(λ) = ⨅ x : E, f(x) - λ * c(x)` for a
general scalar constraint `c(x) ≤ 0`. -/
def generalDualFun {E : Type*} (f c : E → ℝ) (lam : ℝ) : EReal :=
  ⨅ x : E, (generalLagrangian f c x lam : EReal)

/-- Definitional unfolding of `generalDualFun`. -/
theorem generalDualFun_def {E : Type*} (f c : E → ℝ) :
    generalDualFun f c = fun lam ↦ ⨅ x : E, (generalLagrangian f c x lam : EReal) := rfl

/-- Pointwise evaluation formula for `generalDualFun`. -/
theorem generalDualFun_apply {E : Type*} (f c : E → ℝ) (lam : ℝ) :
    generalDualFun f c lam = ⨅ x : E, (generalLagrangian f c x lam : EReal) := rfl

/-- Every primal point `x` bounds `generalDualFun f c lam` from above. -/
theorem generalDualFun_le {E : Type*} (f c : E → ℝ) (x : E) (lam : ℝ) :
    generalDualFun f c lam ≤ (generalLagrangian f c x lam : EReal) :=
  iInf_le (fun y : E ↦ (generalLagrangian f c y lam : EReal)) x

/-- Lower-bound characterization of `generalDualFun`. -/
theorem le_generalDualFun_iff {E : Type*} {f c : E → ℝ} {lam : ℝ} {a : EReal} :
    a ≤ generalDualFun f c lam ↔ ∀ x : E, a ≤ (generalLagrangian f c x lam : EReal) :=
  le_iInf_iff

/-- On a nonempty space `E`, `generalDualFun f c lam` never equals `⊤`. -/
theorem generalDualFun_ne_top {E : Type*} [Nonempty E] (f c : E → ℝ) (lam : ℝ) :
    generalDualFun f c lam ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (generalDualFun_le f c x₀ lam)

/-- The real-valued Lagrangian dual value `sInf (Set.range fun x ↦ L(x, λ))`, intended for
use under an explicit `BddBelow` guard. -/
def dualValue (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  sInf (Set.range fun x ↦ lagrangian f x lam)

/-- Definitional unfolding of `dualValue`. -/
theorem dualValue_def (f : ℝ → ℝ) :
    dualValue f = fun lam ↦ sInf (Set.range fun x ↦ lagrangian f x lam) := rfl

/-- Pointwise evaluation formula for `dualValue`. -/
theorem dualValue_apply (f : ℝ → ℝ) (lam : ℝ) :
    dualValue f lam = sInf (Set.range fun x ↦ lagrangian f x lam) := rfl

/-- When `x ↦ L(x, λ)` is bounded below, `dualValue f lam ≤ L(x, λ)` for every `x`. -/
theorem dualValue_le {f : ℝ → ℝ} {lam : ℝ}
    (hbdd : BddBelow (Set.range fun x ↦ lagrangian f x lam)) (x : ℝ) :
    dualValue f lam ≤ lagrangian f x lam :=
  csInf_le hbdd ⟨x, rfl⟩

/-- Greatest-lower-bound characterization of `dualValue` under `BddBelow`. -/
theorem le_dualValue_iff {f : ℝ → ℝ} {lam r : ℝ}
    (hbdd : BddBelow (Set.range fun x ↦ lagrangian f x lam)) :
    r ≤ dualValue f lam ↔ ∀ x : ℝ, r ≤ lagrangian f x lam := by
  refine ⟨fun hr x ↦ hr.trans (dualValue_le hbdd x), fun h ↦ ?_⟩
  exact le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 h)

/-- When `x ↦ L(x, λ)` is bounded below, `dualValue f lam` coincides with `dualFun f lam`. -/
theorem coe_dualValue_eq_dualFun {f : ℝ → ℝ} {lam : ℝ}
    (hbdd : BddBelow (Set.range fun x ↦ lagrangian f x lam)) :
    (dualValue f lam : EReal) = dualFun f lam := by
  refine le_antisymm ?_ ?_
  · exact le_dualFun_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (dualValue_le hbdd x)
  · obtain ⟨r, hr⟩ := hbdd
    have hbot : (r : EReal) ≤ dualFun f lam :=
      le_dualFun_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (hr ⟨x, rfl⟩)
    have hne : dualFun f lam ≠ ⊥ := ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe r) hbot)
    have hcoe : ((dualFun f lam).toReal : EReal) = dualFun f lam :=
      EReal.coe_toReal (dualFun_ne_top f lam) hne
    have hle : (dualFun f lam).toReal ≤ dualValue f lam :=
      (le_dualValue_iff ⟨r, hr⟩).2 fun x ↦ by
        rw [← EReal.coe_le_coe_iff, hcoe]
        exact dualFun_le f x lam
    rw [← hcoe]
    exact EReal.coe_le_coe_iff.2 hle

/-- `dualFun f lam` is finite (`≠ ⊥`) if and only if `x ↦ L(x, λ)` is bounded below. -/
theorem dualFun_ne_bot_iff_bddBelow {f : ℝ → ℝ} {lam : ℝ} :
    dualFun f lam ≠ ⊥ ↔ BddBelow (Set.range fun x ↦ lagrangian f x lam) := by
  constructor
  · intro hne
    refine ⟨(dualFun f lam).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (dualFun_ne_top f lam) hne]
    exact dualFun_le f x lam
  · rintro ⟨r, hr⟩
    exact ne_bot_of_gt <| lt_of_lt_of_le (EReal.bot_lt_coe r)
      (le_dualFun_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (hr ⟨x, rfl⟩))

/-- When `x₀` minimizes `x ↦ L(x, λ)` globally, `dualValue f lam = L(x₀, λ)`. -/
theorem dualValue_eq_of_isMinOn {f : ℝ → ℝ} {lam x₀ : ℝ}
    (hmin : IsMinOn (fun x ↦ lagrangian f x lam) Set.univ x₀) :
    dualValue f lam = lagrangian f x₀ lam := by
  have hbdd : BddBelow (Set.range fun x ↦ lagrangian f x lam) :=
    ⟨lagrangian f x₀ lam, Set.forall_mem_range.2 fun x ↦ hmin (Set.mem_univ x)⟩
  exact le_antisymm (dualValue_le hbdd x₀)
    ((le_dualValue_iff hbdd).2 fun x ↦ hmin (Set.mem_univ x))

/-- Real-valued Lagrangian dual value `sInf (Set.range fun x ↦ f(x) - λ * c(x))` for a
general scalar constraint `c(x) ≤ 0`. -/
def generalDualValue {E : Type*} (f c : E → ℝ) (lam : ℝ) : ℝ :=
  sInf (Set.range fun x ↦ generalLagrangian f c x lam)

/-- Definitional unfolding of `generalDualValue`. -/
theorem generalDualValue_def {E : Type*} (f c : E → ℝ) :
    generalDualValue f c = fun lam ↦ sInf (Set.range fun x ↦ generalLagrangian f c x lam) := rfl

/-- Pointwise evaluation formula for `generalDualValue`. -/
theorem generalDualValue_apply {E : Type*} (f c : E → ℝ) (lam : ℝ) :
    generalDualValue f c lam = sInf (Set.range fun x ↦ generalLagrangian f c x lam) := rfl

/-- When `x ↦ f(x) - λ * c(x)` is bounded below, `generalDualValue f c lam ≤ f(x) - λ * c(x)`. -/
theorem generalDualValue_le {E : Type*} {f c : E → ℝ} {lam : ℝ}
    (hbdd : BddBelow (Set.range fun x ↦ generalLagrangian f c x lam)) (x : E) :
    generalDualValue f c lam ≤ generalLagrangian f c x lam :=
  csInf_le hbdd ⟨x, rfl⟩

/-- Greatest-lower-bound characterization of `generalDualValue` on a nonempty space `E`. -/
theorem le_generalDualValue_iff {E : Type*} [Nonempty E] {f c : E → ℝ} {lam r : ℝ}
    (hbdd : BddBelow (Set.range fun x ↦ generalLagrangian f c x lam)) :
    r ≤ generalDualValue f c lam ↔ ∀ x : E, r ≤ generalLagrangian f c x lam :=
  ⟨fun hr x ↦ hr.trans (generalDualValue_le hbdd x),
    fun h ↦ le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 h)⟩

/-- When `x₀` minimizes `x ↦ f(x) - λ * c(x)` globally,
`generalDualValue f c lam = f(x₀) - λ * c(x₀)`. -/
theorem generalDualValue_eq_of_isMinOn {E : Type*} [Nonempty E] {f c : E → ℝ} {lam : ℝ} {x₀ : E}
    (hmin : IsMinOn (fun x ↦ generalLagrangian f c x lam) Set.univ x₀) :
    generalDualValue f c lam = generalLagrangian f c x₀ lam := by
  have hbdd : BddBelow (Set.range fun x ↦ generalLagrangian f c x lam) :=
    ⟨generalLagrangian f c x₀ lam, Set.forall_mem_range.2 fun x ↦ hmin (Set.mem_univ x)⟩
  exact le_antisymm (generalDualValue_le hbdd x₀)
    ((le_generalDualValue_iff hbdd).2 fun x ↦ hmin (Set.mem_univ x))

/-! ### Primal-dual reformulation, weak duality, and two-player games -/

/-- Extended-real optimal value of the primal problem `min { f(x) | x ≤ 0 }`. -/
def primalValue (f : ℝ → ℝ) : EReal :=
  ⨅ x : ℝ, penalizedObjective f x

/-- Definitional unfolding of `primalValue`. -/
theorem primalValue_def (f : ℝ → ℝ) :
    primalValue f = ⨅ x : ℝ, penalizedObjective f x := rfl

/-- Extended-real optimal value of the dual problem `max_{λ ≤ 0} g(λ)`. -/
def dualOptValue (f : ℝ → ℝ) : EReal :=
  ⨆ lam ∈ Set.Iic (0 : ℝ), dualFun f lam

/-- Definitional unfolding of `dualOptValue`. -/
theorem dualOptValue_def (f : ℝ → ℝ) :
    dualOptValue f = ⨆ lam ∈ Set.Iic (0 : ℝ), dualFun f lam := rfl

private lemma iSup_Iic_zero_sub_mul_eq_top {a x : ℝ} (hx : 0 < x) :
    (⨆ lam ∈ Set.Iic (0 : ℝ), ((a - lam * x : ℝ) : EReal)) = ⊤ := by
  set S : EReal := ⨆ lam ∈ Set.Iic (0 : ℝ), ((a - lam * x : ℝ) : EReal)
  have hne_bot : S ≠ ⊥ := by
    have h0 : (a : EReal) ≤ S := by
      have hle := le_iSup₂ (f := fun (lam : ℝ) (_ : lam ∈ Set.Iic (0 : ℝ)) ↦
        ((a - lam * x : ℝ) : EReal)) 0 (Set.mem_Iic.2 le_rfl)
      simpa only [zero_mul, sub_zero] using hle
    exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe a) h0)
  by_contra hne_top
  set s := S.toReal
  set lam₀ : ℝ := -(|s - a| + 1) / x
  have hlam₀ : lam₀ ∈ Set.Iic (0 : ℝ) := by
    dsimp only [Set.mem_Iic, lam₀]
    rw [div_eq_mul_inv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (inv_nonneg.2 hx.le)
  have hle := le_iSup₂ (f := fun (lam : ℝ) (_ : lam ∈ Set.Iic (0 : ℝ)) ↦
    ((a - lam * x : ℝ) : EReal)) lam₀ hlam₀
  have hlt : s < a - lam₀ * x := by
    have hmul : lam₀ * x = -(|s - a| + 1) := div_mul_cancel₀ _ hx.ne'
    rw [hmul]
    linarith [le_abs_self (s - a)]
  have hltE : S < ((a - lam₀ * x : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hne_top hne_bot]
    exact EReal.coe_lt_coe_iff.2 hlt
  exact (lt_of_lt_of_le hltE hle).false

/-- Taking the supremum of the Lagrangian `L(x, λ)` over `λ ≤ 0` recovers `J(x)`: it equals
`f(x)` when `x ≤ 0` and `+∞` when `x > 0`. -/
theorem iSup_Iic_zero_lagrangian_eq_penalizedObjective (f : ℝ → ℝ) (x : ℝ) :
    (⨆ lam ∈ Set.Iic (0 : ℝ), (lagrangian f x lam : EReal)) = penalizedObjective f x := by
  by_cases hx : x ≤ 0
  · rw [penalizedObjective_of_nonpos f hx]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun lam hlam ↦ EReal.coe_le_coe_iff.2 ?_
      have hmul : 0 ≤ lam * x := mul_nonneg_of_nonpos_of_nonpos (Set.mem_Iic.1 hlam) hx
      simp only [lagrangian_apply]
      linarith
    · simpa [lagrangian_zero_right] using
        le_iSup₂ (f := fun (lam : ℝ) (_ : lam ∈ Set.Iic (0 : ℝ)) ↦
          (lagrangian f x lam : EReal)) 0 (Set.mem_Iic.2 le_rfl)
  · have hx' : 0 < x := lt_of_not_ge hx
    rw [penalizedObjective_of_pos f hx']
    simpa [lagrangian_apply] using iSup_Iic_zero_sub_mul_eq_top (a := f x) hx'

/-- Minimizing the penalized objective `J(x)` over all `x : ℝ` equals minimizing `f(x)` over
the feasible region `x ≤ 0`. -/
theorem iInf_penalizedObjective_eq_iInf_Iic (f : ℝ → ℝ) :
    primalValue f = ⨅ x ∈ Set.Iic (0 : ℝ), (f x : EReal) := by
  rw [primalValue_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun x hx ↦ ?_
    calc
      (⨅ y : ℝ, penalizedObjective f y) ≤ penalizedObjective f x := iInf_le _ x
      _ = (f x : EReal) := penalizedObjective_of_nonpos f hx
  · refine le_iInf fun x ↦ ?_
    by_cases hx : x ≤ 0
    · rw [penalizedObjective_of_nonpos f hx]
      exact iInf₂_le x hx
    · rw [penalizedObjective_of_pos f (lt_of_not_ge hx)]
      exact le_top

/-- The primal problem `min_{x ≤ 0} f(x)` is equivalent to `min_x max_{λ ≤ 0} L(x, λ)`. -/
theorem primal_minmax_eq_primalValue (f : ℝ → ℝ) :
    (⨅ x : ℝ, ⨆ lam ∈ Set.Iic (0 : ℝ), (lagrangian f x lam : EReal)) = primalValue f := by
  rw [primalValue_def]
  exact iInf_congr fun x ↦ iSup_Iic_zero_lagrangian_eq_penalizedObjective f x

/-- **Weak duality**: switching `min_x max_{λ ≤ 0}` to `max_{λ ≤ 0} min_x` yields a lower
bound on the primal optimal value. -/
theorem dualOptValue_le_primalValue (f : ℝ → ℝ) : dualOptValue f ≤ primalValue f := by
  rw [dualOptValue_def, ← primal_minmax_eq_primalValue f]
  simpa [dualFun_apply] using
    Optimization.iSup_iInf_le_iInf_iSup (Set.univ : Set ℝ) (Set.Iic (0 : ℝ))
      fun x lam ↦ (lagrangian f x lam : EReal)

/-- Pointwise weak duality: for every `λ ≤ 0` and every feasible `x ≤ 0`, `g(λ) ≤ f(x)`. -/
theorem dualFun_le_f_of_nonpos {f : ℝ → ℝ} {x lam : ℝ} (hx : x ≤ 0) (hlam : lam ≤ 0) :
    dualFun f lam ≤ (f x : EReal) := by
  have hle := dualFun_le f x lam
  have hmul : 0 ≤ lam * x := mul_nonneg_of_nonpos_of_nonpos hlam hx
  exact hle.trans (EReal.coe_le_coe_iff.2 (by simp [lagrangian_apply]; linarith))

/-- Supremum of the general Lagrangian over `λ ≤ 0` recovers `f(x)` when `c(x) ≤ 0` and `+∞`
otherwise. -/
theorem general_iSup_Iic_zero_lagrangian_eq {E : Type*} (f c : E → ℝ) (x : E) :
    (⨆ lam ∈ Set.Iic (0 : ℝ), (generalLagrangian f c x lam : EReal)) =
      (f x : EReal) + VariationalAnalysis.charIndicator {y : E | c y ≤ 0} x := by
  by_cases hx : c x ≤ 0
  · rw [VariationalAnalysis.charIndicator_of_mem hx, add_zero]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun lam hlam ↦ EReal.coe_le_coe_iff.2 ?_
      have hmul : 0 ≤ lam * c x := mul_nonneg_of_nonpos_of_nonpos (Set.mem_Iic.1 hlam) hx
      simp only [generalLagrangian_apply]
      linarith
    · simpa [generalLagrangian_zero_right] using
        le_iSup₂ (f := fun (lam : ℝ) (_ : lam ∈ Set.Iic (0 : ℝ)) ↦
          (generalLagrangian f c x lam : EReal)) 0 (Set.mem_Iic.2 le_rfl)
  · have hx' : 0 < c x := lt_of_not_ge hx
    rw [VariationalAnalysis.charIndicator_of_notMem hx,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot (f x))]
    simpa [generalLagrangian_apply] using iSup_Iic_zero_sub_mul_eq_top (a := f x) hx'

/-- Weak duality for a general scalar constraint `c(x) ≤ 0`. -/
theorem general_weak_duality {E : Type*} (f c : E → ℝ) :
    (⨆ lam ∈ Set.Iic (0 : ℝ), generalDualFun f c lam) ≤
      ⨅ x ∈ {y : E | c y ≤ 0}, (f x : EReal) := by
  refine iSup₂_le fun lam hlam ↦ le_iInf₂ fun x hx ↦ ?_
  have hle := generalDualFun_le f c x lam
  have hmul : 0 ≤ lam * c x := mul_nonneg_of_nonpos_of_nonpos (Set.mem_Iic.1 hlam) hx
  exact hle.trans (EReal.coe_le_coe_iff.2 (by simp [generalLagrangian_apply]; linarith))

/-- **Two-player game saddle-point optimality**: a saddle point `(x*, λ*)` of the Lagrangian
`L` on `ℝ × (-∞, 0]` is primal feasible (`x* ≤ 0`), satisfies complementary slackness
(`λ* * x* = 0`), solves both the primal and dual problems, and closes the duality gap. -/
theorem saddlePoint_optimality (f : ℝ → ℝ) {xStar lamStar : ℝ} (hlam : lamStar ≤ 0)
    (hxmin : ∀ x : ℝ, lagrangian f xStar lamStar ≤ lagrangian f x lamStar)
    (hlmax : ∀ lam ≤ 0, lagrangian f xStar lam ≤ lagrangian f xStar lamStar) :
    xStar ≤ 0 ∧ lamStar * xStar = 0 ∧ IsMinOn f (Set.Iic 0) xStar ∧
      IsMaxOn (dualFun f) (Set.Iic 0) lamStar ∧ dualFun f lamStar = (f xStar : EReal) := by
  have hx0 : xStar ≤ 0 := by
    by_contra hxpos
    have hx' : 0 < xStar := lt_of_not_ge hxpos
    have htest := hlmax (lamStar - 1) (by linarith)
    simp only [lagrangian_apply] at htest
    linarith
  have hcomp : lamStar * xStar = 0 := by
    have hle0 : 0 ≤ lamStar * xStar := mul_nonneg_of_nonpos_of_nonpos hlam hx0
    have htest := hlmax 0 le_rfl
    simp only [lagrangian_apply, zero_mul, sub_zero] at htest
    linarith
  have hdual_val : dualFun f lamStar = (f xStar : EReal) := by
    have hmin_on : IsMinOn (fun x ↦ lagrangian f x lamStar) Set.univ xStar :=
      fun x _ ↦ hxmin x
    rw [dualFun_eq_coe_of_isMinOn hmin_on, lagrangian_apply, hcomp, sub_zero]
  have hpmin : IsMinOn f (Set.Iic 0) xStar := by
    intro x hx
    have h1 := hxmin x
    simp only [lagrangian_apply, hcomp, sub_zero] at h1
    have hmul : 0 ≤ lamStar * x := mul_nonneg_of_nonpos_of_nonpos hlam hx
    exact h1.trans (sub_le_self _ hmul)
  have hdmax : IsMaxOn (dualFun f) (Set.Iic 0) lamStar := by
    intro lam hlam'
    rw [hdual_val]
    exact dualFun_le_f_of_nonpos hx0 (Set.mem_Iic.1 hlam')
  exact ⟨hx0, hcomp, hpmin, hdmax, hdual_val⟩

/-- Conversely, primal feasibility, global Lagrangian minimization at `lam*`,
and complementary slackness produce a saddle point `(x*, λ*)` on `ℝ × (-∞, 0]`. -/
theorem saddlePoint_of_primal_dual_eq (f : ℝ → ℝ) {xStar lamStar : ℝ}
    (hx : xStar ≤ 0)
    (hxmin : IsMinOn (fun x ↦ lagrangian f x lamStar) Set.univ xStar)
    (hcomp : lamStar * xStar = 0) :
    (∀ x : ℝ, lagrangian f xStar lamStar ≤ lagrangian f x lamStar) ∧
      ∀ lam ≤ 0, lagrangian f xStar lam ≤ lagrangian f xStar lamStar := by
  refine ⟨fun x ↦ hxmin (Set.mem_univ x), fun lam hlam' ↦ ?_⟩
  simp only [lagrangian_apply, hcomp, sub_zero]
  exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos hlam' hx)

/-! ### Concavity of the dual function -/

/-- For an arbitrary (not necessarily convex) objective `f : ℝ → ℝ`, the real hypograph
`{(λ, r) | r ≤ g(λ)}` of the extended-real dual function `g` is convex. -/
theorem convex_hypograph_dualFun (f : ℝ → ℝ) :
    Convex ℝ {p : ℝ × ℝ | (p.2 : EReal) ≤ dualFun f p.1} := by
  have hset : {p : ℝ × ℝ | (p.2 : EReal) ≤ dualFun f p.1} =
      ⋂ x : ℝ, {p : ℝ × ℝ | x * p.1 + p.2 ≤ f x} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, dualFun_apply, le_iInf_iff, lagrangian_apply,
      EReal.coe_le_coe_iff]
    refine forall_congr' fun x ↦ ?_
    constructor <;> intro h <;> linarith
  rw [hset]
  refine convex_iInter fun x ↦ ?_
  exact convex_halfSpace_le
    ((x • LinearMap.fst ℝ ℝ ℝ) + LinearMap.snd ℝ ℝ ℝ).isLinear (f x)

/-- For arbitrary functions `f, c : E → ℝ`, the real hypograph of `generalDualFun f c` is
convex. -/
theorem convex_hypograph_generalDualFun {E : Type*} (f c : E → ℝ) :
    Convex ℝ {p : ℝ × ℝ | (p.2 : EReal) ≤ generalDualFun f c p.1} := by
  have hset : {p : ℝ × ℝ | (p.2 : EReal) ≤ generalDualFun f c p.1} =
      ⋂ x : E, {p : ℝ × ℝ | c x * p.1 + p.2 ≤ f x} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, generalDualFun_apply, le_iInf_iff,
      generalLagrangian_apply, EReal.coe_le_coe_iff]
    refine forall_congr' fun x ↦ ?_
    constructor <;> intro h <;> linarith
  rw [hset]
  refine convex_iInter fun x ↦ ?_
  exact convex_halfSpace_le
    ((c x • LinearMap.fst ℝ ℝ ℝ) + LinearMap.snd ℝ ℝ ℝ).isLinear (f x)

/-- **Concavity of the dual function**: for any (not necessarily convex) function `f : ℝ → ℝ`,
`dualValue f` is concave on every convex set `D` where `x ↦ f(x) - λ * x` is bounded below. -/
theorem concaveOn_dualValue {f : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hbdd : ∀ lam ∈ D, BddBelow (Set.range fun x ↦ lagrangian f x lam)) :
    ConcaveOn ℝ D (dualValue f) := by
  refine ⟨hD, fun lam₁ h1 lam₂ h2 a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have h1x : dualValue f lam₁ ≤ lagrangian f x lam₁ := dualValue_le (hbdd lam₁ h1) x
  have h2x : dualValue f lam₂ ≤ lagrangian f x lam₂ := dualValue_le (hbdd lam₂ h2) x
  have haff : lagrangian f x (a * lam₁ + b * lam₂) =
      a * lagrangian f x lam₁ + b * lagrangian f x lam₂ := by
    simp only [lagrangian_apply]
    calc
      f x - (a * lam₁ + b * lam₂) * x
          = (a + b) * f x - (a * lam₁ + b * lam₂) * x := by rw [hab, one_mul]
      _ = a * (f x - lam₁ * x) + b * (f x - lam₂ * x) := by ring
  dsimp only
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1x ha) (mul_le_mul_of_nonneg_left h2x hb)

/-- Concavity of `generalDualValue f c` on any convex set `D` where `x ↦ f(x) - λ * c(x)` is
bounded below, without convexity assumptions on `f` or `c`. -/
theorem concaveOn_generalDualValue {E : Type*} [Nonempty E] {f c : E → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D)
    (hbdd : ∀ lam ∈ D, BddBelow (Set.range fun x ↦ generalLagrangian f c x lam)) :
    ConcaveOn ℝ D (generalDualValue f c) := by
  refine ⟨hD, fun lam₁ h1 lam₂ h2 a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have h1x : generalDualValue f c lam₁ ≤ generalLagrangian f c x lam₁ :=
    generalDualValue_le (hbdd lam₁ h1) x
  have h2x : generalDualValue f c lam₂ ≤ generalLagrangian f c x lam₂ :=
    generalDualValue_le (hbdd lam₂ h2) x
  have haff : generalLagrangian f c x (a * lam₁ + b * lam₂) =
      a * generalLagrangian f c x lam₁ + b * generalLagrangian f c x lam₂ := by
    simp only [generalLagrangian_apply]
    calc
      f x - (a * lam₁ + b * lam₂) * c x
          = (a + b) * f x - (a * lam₁ + b * lam₂) * c x := by rw [hab, one_mul]
      _ = a * (f x - lam₁ * c x) + b * (f x - lam₂ * c x) := by ring
  dsimp only
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1x ha) (mul_le_mul_of_nonneg_left h2x hb)

/-! ### Line 220 sign discrepancy counterexample -/

/-- Counterexample to the sign `λ ≥ 0` displayed in the dual problem on line 220 of `main.tex`:
for the smooth strictly convex function `f(x) = (x + 1)^2`, the primal minimum over `x ≤ 0` is
`0` (attained at `x = -1`), whereas at `λ = 2 ≥ 0` the Lagrangian dual function has value
`1 > 0`, so `⨆ λ ≥ 0, g(λ) > primalValue f`. -/
theorem dual_nonneg_weak_duality_counterexample :
    ∃ f : ℝ → ℝ, StrictConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      IsMinOn f (Set.Iic 0) (-1) ∧ primalValue f = (0 : EReal) ∧
        primalValue f < ⨆ lam ∈ Set.Ici (0 : ℝ), dualFun f lam := by
  have hprimal : primalValue (fun x : ℝ ↦ (x + 1) ^ 2) = (0 : EReal) := by
    rw [iInf_penalizedObjective_eq_iInf_Iic]
    refine le_antisymm ?_ ?_
    · exact iInf₂_le_of_le (-1) (Set.mem_Iic.2 (by norm_num)) (by norm_num)
    · exact le_iInf₂ fun x _ ↦ EReal.coe_nonneg.2 (sq_nonneg (x + 1))
  refine ⟨fun x ↦ (x + 1) ^ 2, ?_, ?_, ?_, hprimal, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))
    have h1 : a * (x + 1) ^ 2 + b * (y + 1) ^ 2 - (a * x + b * y + 1) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have hlin : a * x + b * y + 1 = a * (x + 1) + b * (y + 1) := by
        linear_combination -hab
      rw [hlin]
      calc
        a * (x + 1) ^ 2 + b * (y + 1) ^ 2 - (a * (x + 1) + b * (y + 1)) ^ 2
            = a * (1 - a) * (x + 1) ^ 2 + b * (1 - b) * (y + 1) ^ 2 -
                2 * a * b * (x + 1) * (y + 1) := by ring
        _ = a * b * (x + 1) ^ 2 + b * a * (y + 1) ^ 2 -
                2 * a * b * (x + 1) * (y + 1) := by
            have ha' : 1 - a = b := by linarith
            have hb' : 1 - b = a := by linarith
            rw [ha', hb']
        _ = a * b * (x - y) ^ 2 := by ring
    linarith
  · fun_prop
  · intro x _
    dsimp only
    norm_num
    exact sq_nonneg (x + 1)
  · rw [hprimal]
    have h2 : (1 : EReal) ≤ dualFun (fun x : ℝ ↦ (x + 1) ^ 2) 2 :=
      le_dualFun_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 <| by
        simp only [lagrangian_apply]
        nlinarith [sq_nonneg x]
    have hsup : (1 : EReal) ≤ ⨆ lam ∈ Set.Ici (0 : ℝ),
        dualFun (fun x : ℝ ↦ (x + 1) ^ 2) lam :=
      h2.trans (le_iSup₂ (f := fun (lam : ℝ) (_ : lam ∈ Set.Ici (0 : ℝ)) ↦
        dualFun (fun x : ℝ ↦ (x + 1) ^ 2) lam) 2 (Set.mem_Ici.2 (by norm_num)))
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 zero_lt_one) hsup

end Papers.arxiv_2609_23751
