module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Combination

/-!
# Auto-Conditioned Frank-Wolfe Framework and Core Descent Lemmas

Core abstraction, outer-loop algorithm, local Lipschitz estimator, index sets, admissibility
conditions, and fundamental descent/index bounds from Section 2 (`sec:framework`) of
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`):

- Local curvature estimator `localLipEst` (`\label{eq:ell-def}`).
- Outer-loop `AC-FW` algorithm (`\label{alg:ac-fw}`), parameterized by an arbitrary direction
  subroutine `AcFwSubroutine` returning `(d_t, γ_t^{\max})` in `E × WithTop ℝ`.
- Significant-descent index set `sigDescentSet` (`\label{eq:cI}`) and good-iteration index set
  `goodIterSet` (`\label{eq:cG}`), from `\label{def:index-sets}`.
- Damping schedule admissibility `IsAdmissibleDamping` (`\label{cond:r_t}`) and subroutine
  admissibility `IsAdmissibleSubroutine` (`\label{cond:sub}`).
- Uniform Lipschitz bound `acFwL_le_L` (`\label{lemma:Lipschitz}`), significant-descent frequency
  and index bound `index_bound_sigDescentSet` (`\label{lemma:index}`), and basic descent/gap
  lemmas `acFw_one_step`, `acFw_descent_sig`, `acFw_descent_good_sig`, and
  `frankWolfeGap_convex_ge` (`\label{lem:basic}`).

## Main declarations

- `Papers.«arxiv-2605.15512».localLipEst`: local smoothness estimator `\ell(x, y)`.
- `Papers.«arxiv-2605.15512».AcFwSubroutine`, `Papers.«arxiv-2605.15512».acFwTrace`: outer-loop
  auto-conditioned Frank-Wolfe execution trace.
- `Papers.«arxiv-2605.15512».sigDescentSet`, `Papers.«arxiv-2605.15512».goodIterSet`: index sets
  `\mathcal{I}_\eta` and `\mathcal{G}`.
- `Papers.«arxiv-2605.15512».IsAdmissibleDamping`,
  `Papers.«arxiv-2605.15512».IsAdmissibleSubroutine`: admissibility conditions.
- `Papers.«arxiv-2605.15512».acFwL_le_L`: `\label{lemma:Lipschitz}`.
- `Papers.«arxiv-2605.15512».index_bound_sigDescentSet`: `\label{lemma:index}`.
- `Papers.«arxiv-2605.15512».acFw_one_step`, `Papers.«arxiv-2605.15512».acFw_descent_sig`,
  `Papers.«arxiv-2605.15512».acFw_descent_good_sig`,
  `Papers.«arxiv-2605.15512».frankWolfeGap_convex_ge`: `\label{lem:basic}`.

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{eq:ell-def}`, `\label{alg:ac-fw}`,
  `\label{def:index-sets}`, `\label{cond:r_t}`, `\label{lemma:Lipschitz}`, `\label{lemma:index}`,
  `\label{cond:sub}`, `\label{lem:basic}`.

## Formalization notes

Positivity of `L_0` from `\label{lemma:index}` and `0 ≤ ⟪gradf x_t, d_t⟫` from `unified.tex:26`
are standing framework conventions made explicit as hypotheses.
-/

public section

namespace Papers.arxiv_2605_15512

open Filter Set Topology
open scoped RealInnerProductSpace

section LocalEstimator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local Lipschitz estimator `\ell(x, y)` from `\label{eq:ell-def}` (`unified.tex:33`):
`2 * |f y - f x - ⟪gradf x, y - x⟫| / ‖y - x‖ ^ 2` for `x ≠ y`, and `0` for `x = y`. -/
noncomputable def localLipEst (f : E → ℝ) (gradf : E → E) (x y : E) : ℝ :=
  @ite ℝ (x = y) (Classical.propDecidable _) 0
    (2 * |f y - f x - ⟪gradf x, y - x⟫| / ‖y - x‖ ^ 2)

@[simp]
theorem localLipEst_self (f : E → ℝ) (gradf : E → E) (x : E) :
    localLipEst f gradf x x = 0 := by
  simp [localLipEst]

theorem localLipEst_of_ne (f : E → ℝ) (gradf : E → E) {x y : E} (hxy : x ≠ y) :
    localLipEst f gradf x y = 2 * |f y - f x - ⟪gradf x, y - x⟫| / ‖y - x‖ ^ 2 := by
  simp [localLipEst, hxy]

/-- The local Lipschitz estimator is always nonnegative. -/
theorem localLipEst_nonneg (f : E → ℝ) (gradf : E → E) (x y : E) :
    0 ≤ localLipEst f gradf x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [localLipEst_of_ne f gradf hxy]; positivity

/-- If `f` has `L`-Lipschitz gradient `gradf`, then `localLipEst f gradf x y ≤ L` for all
`x, y : E`. -/
theorem localLipEst_le_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x y : E) :
    localLipEst f gradf x y ≤ L := by
  by_cases hxy : x = y
  · subst hxy; simpa using hsmooth.nonneg
  · rw [localLipEst_of_ne f gradf hxy]
    have hnorm_pos : 0 < ‖y - x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))
    have habs := hsmooth.abs_sub_sub_inner_le x y
    rw [div_le_iff₀ hnorm_pos]
    linarith

/-- Quadratic upper bound controlled by any `M ≥ localLipEst f gradf x y`:
`f y ≤ f x + ⟪gradf x, y - x⟫ + (M / 2) * ‖y - x‖ ^ 2`. -/
theorem apply_le_of_localLipEst_le {f : E → ℝ} {gradf : E → E} {x y : E} {M : ℝ}
    (hM : localLipEst f gradf x y ≤ M) :
    f y ≤ f x + ⟪gradf x, y - x⟫ + (M / 2) * ‖y - x‖ ^ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnorm_pos : 0 < ‖y - x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))
    rw [localLipEst_of_ne f gradf hxy, div_le_iff₀ hnorm_pos] at hM
    have hle : f y - f x - ⟪gradf x, y - x⟫ ≤ |f y - f x - ⟪gradf x, y - x⟫| := le_abs_self _
    linarith

end LocalEstimator

section Algorithm

/-- A direction-finding subroutine for Algorithm 1 (`\label{alg:ac-fw}`), maintaining an internal
state of type `St`, initialized from `x₀ : E` via `init`, producing `(d_t, γ_t^{\max})` at step `t`
via `step t x_t v_t st_t`, and updating state via `advance t x_t v_t γ_t accepted st_t`. -/
@[ext]
structure AcFwSubroutine (E St : Type*) where
  /-- Initial subroutine state given `x₀`. -/
  init : E → St
  /-- Given iteration `t`, current iterate `x_t`, LMO point `v_t`, and state, returns
  `(d_t, γ_t^{\max})`. -/
  step : ℕ → E → E → St → E × WithTop ℝ
  /-- State update given `(t, x_t, v_t, γ_t, accepted, state_t)`. -/
  advance : ℕ → E → E → ℝ → Bool → St → St

/-- Capping a real stepsize candidate `raw` by an extended upper bound `γMax : WithTop ℝ`. -/
@[expose]
noncomputable def cappedStep (raw : ℝ) : WithTop ℝ → ℝ
  | ⊤ => raw
  | (m : ℝ) => min raw m

@[simp]
theorem cappedStep_coe (raw m : ℝ) : cappedStep raw (m : WithTop ℝ) = min raw m := rfl

@[simp]
theorem cappedStep_top (raw : ℝ) : cappedStep raw ⊤ = raw := rfl

theorem cappedStep_le_left (raw : ℝ) (γMax : WithTop ℝ) :
    cappedStep raw γMax ≤ raw := by
  cases γMax <;> simp

theorem cappedStep_le_right (raw : ℝ) (γMax : WithTop ℝ) :
    (cappedStep raw γMax : WithTop ℝ) ≤ γMax := by
  cases γMax <;> simp

theorem cappedStep_nonneg {raw : ℝ} {γMax : WithTop ℝ} (hraw : 0 ≤ raw)
    (hmax : (0 : WithTop ℝ) ≤ γMax) : 0 ≤ cappedStep raw γMax := by
  cases γMax with
  | top => simpa using hraw
  | coe m =>
    have hm : 0 ≤ m := by simpa using hmax
    exact le_min hraw hm

theorem min_one_le_cappedStep_of_good (raw : ℝ) {γMax : WithTop ℝ}
    (hgood : (1 : WithTop ℝ) ≤ γMax ∨ (cappedStep raw γMax : WithTop ℝ) < γMax) :
    min 1 raw ≤ cappedStep raw γMax := by
  cases γMax with
  | top => simp
  | coe m =>
    simp only [cappedStep_coe, WithTop.coe_lt_coe] at hgood ⊢
    rcases hgood with hm | hlt
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_min (min_le_right 1 raw) (by linarith [min_le_left 1 raw])
    · have : min raw m = raw := by
        rcases le_total raw m with h | h
        · exact min_eq_left h
        · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl m)
      rw [this]
      exact min_le_right 1 raw

variable {E St : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single iteration tuple `(x, L, state)` produced by Algorithm 1 (`\label{alg:ac-fw}`) starting
from `(x₀, L₀)`. -/
noncomputable def acFwTrace (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) : ℕ → E × ℝ × St
  | 0 => (x₀, L₀, sub.init x₀)
  | t + 1 =>
    let (x, L_t, st) := acFwTrace f gradf rSeq sub lmo x₀ L₀ t
    let v := lmo t x
    let (d, γMax) := sub.step t x v st
    let γ := cappedStep (⟪gradf x, d⟫ / (L_t * ‖d‖ ^ 2)) γMax
    let xBar := x - γ • d
    let L_next := max (localLipEst f gradf x xBar) (rSeq t * L_t)
    let accepted := @decide (f xBar < f x) (Classical.propDecidable _)
    let x_next := if f xBar < f x then xBar else x
    let st_next := sub.advance t x v γ accepted st
    (x_next, L_next, st_next)

/-- Iterate `x_t` of Algorithm 1. -/
noncomputable def acFwX (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) : E :=
  (acFwTrace f gradf rSeq sub lmo x₀ L₀ t).1

/-- Adaptive Lipschitz estimate `L_t` of Algorithm 1. -/
noncomputable def acFwL (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) : ℝ :=
  (acFwTrace f gradf rSeq sub lmo x₀ L₀ t).2.1

/-- Subroutine internal state `st_t` of Algorithm 1. -/
noncomputable def acFwState (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) : St :=
  (acFwTrace f gradf rSeq sub lmo x₀ L₀ t).2.2

/-- Linear minimization oracle atom `v_t` at step `t`. -/
noncomputable def acFwV (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) : E :=
  lmo t (acFwX f gradf rSeq sub lmo x₀ L₀ t)

/-- Search direction `d_t` returned by `sub` at step `t`. -/
noncomputable def acFwDir (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) : E :=
  (sub.step t (acFwX f gradf rSeq sub lmo x₀ L₀ t)
    (acFwV f gradf rSeq sub lmo x₀ L₀ t)
    (acFwState f gradf rSeq sub lmo x₀ L₀ t)).1

/-- Maximal admissible stepsize `γ_t^{\max}` returned by `sub` at step `t`. -/
noncomputable def acFwGammaMax (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) : WithTop ℝ :=
  (sub.step t (acFwX f gradf rSeq sub lmo x₀ L₀ t)
    (acFwV f gradf rSeq sub lmo x₀ L₀ t)
    (acFwState f gradf rSeq sub lmo x₀ L₀ t)).2

/-- Closed-loop stepsize `γ_t` at step `t`. -/
noncomputable def acFwGamma (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) : ℝ :=
  cappedStep
    (⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
      acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫ /
      (acFwL f gradf rSeq sub lmo x₀ L₀ t * ‖acFwDir f gradf rSeq sub lmo x₀ L₀ t‖ ^ 2))
    (acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t)

/-- Trial point `\bar x_{t+1} = x_t - γ_t d_t` at step `t`. -/
noncomputable def acFwXBar (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) : E :=
  acFwX f gradf rSeq sub lmo x₀ L₀ t -
    acFwGamma f gradf rSeq sub lmo x₀ L₀ t • acFwDir f gradf rSeq sub lmo x₀ L₀ t

theorem acFwV_def (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwV f gradf rSeq sub lmo x₀ L₀ t = lmo t (acFwX f gradf rSeq sub lmo x₀ L₀ t) := by
  simp only [acFwV]

theorem acFwDir_def (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwDir f gradf rSeq sub lmo x₀ L₀ t =
      (sub.step t (acFwX f gradf rSeq sub lmo x₀ L₀ t)
        (acFwV f gradf rSeq sub lmo x₀ L₀ t)
        (acFwState f gradf rSeq sub lmo x₀ L₀ t)).1 := by
  simp only [acFwDir]

theorem acFwGammaMax_def (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t =
      (sub.step t (acFwX f gradf rSeq sub lmo x₀ L₀ t)
        (acFwV f gradf rSeq sub lmo x₀ L₀ t)
        (acFwState f gradf rSeq sub lmo x₀ L₀ t)).2 := by
  simp only [acFwGammaMax]

theorem acFwGamma_def (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwGamma f gradf rSeq sub lmo x₀ L₀ t =
      cappedStep
        (⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
          acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫ /
          (acFwL f gradf rSeq sub lmo x₀ L₀ t *
            ‖acFwDir f gradf rSeq sub lmo x₀ L₀ t‖ ^ 2))
        (acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t) := by
  simp only [acFwGamma]

theorem acFwXBar_def (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwXBar f gradf rSeq sub lmo x₀ L₀ t =
      acFwX f gradf rSeq sub lmo x₀ L₀ t -
        acFwGamma f gradf rSeq sub lmo x₀ L₀ t • acFwDir f gradf rSeq sub lmo x₀ L₀ t := by
  simp only [acFwXBar]

@[simp]
theorem acFwX_zero (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) :
    acFwX f gradf rSeq sub lmo x₀ L₀ 0 = x₀ := by
  simp [acFwX, acFwTrace]

@[simp]
theorem acFwL_zero (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) :
    acFwL f gradf rSeq sub lmo x₀ L₀ 0 = L₀ := by
  simp [acFwL, acFwTrace]

@[simp]
theorem acFwState_zero (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) :
    acFwState f gradf rSeq sub lmo x₀ L₀ 0 = sub.init x₀ := by
  simp [acFwState, acFwTrace]

theorem acFwX_succ (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwX f gradf rSeq sub lmo x₀ L₀ (t + 1) =
      if f (acFwXBar f gradf rSeq sub lmo x₀ L₀ t) < f (acFwX f gradf rSeq sub lmo x₀ L₀ t)
      then acFwXBar f gradf rSeq sub lmo x₀ L₀ t
      else acFwX f gradf rSeq sub lmo x₀ L₀ t := by
  by_cases h : f (acFwXBar f gradf rSeq sub lmo x₀ L₀ t) < f (acFwX f gradf rSeq sub lmo x₀ L₀ t)
  · simp only [h, ↓reduceIte]
    cases sub
    simp only [acFwX, acFwTrace, acFwXBar, acFwGamma, acFwDir, acFwGammaMax, acFwV, acFwL,
      acFwState] at h ⊢
    simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    cases sub
    simp only [acFwX, acFwTrace, acFwXBar, acFwGamma, acFwDir, acFwGammaMax, acFwV, acFwL,
      acFwState] at h ⊢
    simp only [h, ↓reduceIte]

theorem acFwL_succ (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwL f gradf rSeq sub lmo x₀ L₀ (t + 1) =
      max (localLipEst f gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t)
            (acFwXBar f gradf rSeq sub lmo x₀ L₀ t))
          (rSeq t * acFwL f gradf rSeq sub lmo x₀ L₀ t) := by
  cases sub
  simp only [acFwL, acFwTrace, acFwXBar, acFwGamma, acFwDir, acFwGammaMax, acFwV, acFwX,
    acFwState]

theorem acFwState_succ (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    acFwState f gradf rSeq sub lmo x₀ L₀ (t + 1) =
      sub.advance t (acFwX f gradf rSeq sub lmo x₀ L₀ t)
        (acFwV f gradf rSeq sub lmo x₀ L₀ t)
        (acFwGamma f gradf rSeq sub lmo x₀ L₀ t)
        (@decide (f (acFwXBar f gradf rSeq sub lmo x₀ L₀ t) <
          f (acFwX f gradf rSeq sub lmo x₀ L₀ t)) (Classical.propDecidable _))
        (acFwState f gradf rSeq sub lmo x₀ L₀ t) := by
  by_cases h : f (acFwXBar f gradf rSeq sub lmo x₀ L₀ t) < f (acFwX f gradf rSeq sub lmo x₀ L₀ t)
  · rw [decide_eq_true h]
    cases sub
    simp only [acFwState, acFwTrace, acFwXBar, acFwGamma, acFwDir, acFwGammaMax, acFwV, acFwX,
      acFwL] at h ⊢
    rw [decide_eq_true h]
  · rw [decide_eq_false h]
    cases sub
    simp only [acFwState, acFwTrace, acFwXBar, acFwGamma, acFwDir, acFwGammaMax, acFwV, acFwX,
      acFwL] at h ⊢
    rw [decide_eq_false h]

theorem acFw_apply_succ_le_xBar (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    f (acFwX f gradf rSeq sub lmo x₀ L₀ (t + 1)) ≤
      f (acFwXBar f gradf rSeq sub lmo x₀ L₀ t) := by
  rw [acFwX_succ]
  split_ifs with h
  · exact le_rfl
  · exact not_lt.mp h

theorem acFw_apply_succ_le (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    f (acFwX f gradf rSeq sub lmo x₀ L₀ (t + 1)) ≤
      f (acFwX f gradf rSeq sub lmo x₀ L₀ t) := by
  rw [acFwX_succ]
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- Objective values along Algorithm 1 are nonincreasing (`f(x_t) ≤ f(x_s)` for `s ≤ t`). -/
theorem acFw_apply_antitone (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) :
    Antitone (fun t ↦ f (acFwX f gradf rSeq sub lmo x₀ L₀ t)) :=
  antitone_nat_of_succ_le (acFw_apply_succ_le f gradf rSeq sub lmo x₀ L₀)

/-- Nonnegativity of `acFwL` propagates for all `t` whenever `0 ≤ L₀` and `0 ≤ rSeq t`. -/
theorem acFwL_nonneg (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (t : ℕ) :
    0 ≤ acFwL f gradf rSeq sub lmo x₀ L₀ t := by
  cases t with
  | zero => simpa using hL₀
  | succ k =>
    rw [acFwL_succ]
    exact le_max_of_le_left (localLipEst_nonneg _ _ _ _)

/-- Positivity of `acFwL` propagates for all `t` whenever `0 < L₀` and `0 < rSeq t`. -/
theorem acFwL_pos (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hr : ∀ t, 0 < rSeq t) (t : ℕ) :
    0 < acFwL f gradf rSeq sub lmo x₀ L₀ t := by
  induction t with
  | zero => simpa using hL₀
  | succ k ih =>
    rw [acFwL_succ]
    exact lt_max_of_lt_right (mul_pos (hr k) ih)

/-- Significant-descent index set `\mathcal{I}_\eta := \{ t \ge 0 : L_{t+1} \le \eta L_t \}`
(`\label{eq:cI}` in `\label{def:index-sets}`). -/
def sigDescentSet (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) : Set ℕ :=
  {t : ℕ | acFwL f gradf rSeq sub lmo x₀ L₀ (t + 1) ≤
    η * acFwL f gradf rSeq sub lmo x₀ L₀ t}

@[simp]
theorem mem_sigDescentSet_iff {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ η : ℝ} {t : ℕ} :
    t ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η ↔
      acFwL f gradf rSeq sub lmo x₀ L₀ (t + 1) ≤
        η * acFwL f gradf rSeq sub lmo x₀ L₀ t := Iff.rfl

/-- Good-iteration index set `\mathcal{G} := \{ t \ge 0 : \gamma_t^{\max} \ge 1 \text{ or }
\gamma_t < \gamma_t^{\max} \}` (`\label{eq:cG}` in `\label{def:index-sets}`). -/
def goodIterSet (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) : Set ℕ :=
  {t : ℕ | (1 : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t ∨
    (acFwGamma f gradf rSeq sub lmo x₀ L₀ t : WithTop ℝ) <
      acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t}

@[simp]
theorem mem_goodIterSet_iff {f : E → ℝ} {gradf : E → E} {rSeq : ℕ → ℝ}
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ} {t : ℕ} :
    t ∈ goodIterSet f gradf rSeq sub lmo x₀ L₀ ↔
      (1 : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t ∨
        (acFwGamma f gradf rSeq sub lmo x₀ L₀ t : WithTop ℝ) <
          acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t := Iff.rfl

/-- Existence of a linear minimization oracle selector on any nonempty compact dictionary
`A : Set E`. -/
theorem exists_lmo_selector {A : Set E} (hAcpt : IsCompact A) (hAne : A.Nonempty)
    (gradf : E → E) :
    ∃ lmo : ℕ → E → E,
      ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun v ↦ ⟪gradf x, v⟫) A (lmo t x) := by
  classical
  have hex : ∀ x : E, ∃ v ∈ A, IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v := fun x ↦
    hAcpt.exists_isMinOn hAne ((continuous_const.inner continuous_id).continuousOn)
  exact ⟨fun _ x ↦ (hex x).choose, fun _ x ↦ (hex x).choose_spec⟩

/-- **Condition 1 (Damping schedule, `\label{cond:r_t}`):** `r_t ∈ (0, 1]` for all `t`, and the
infinite product `\prod_{t \ge 0} r_t` converges to a value `r ∈ (0, 1]`. -/
def IsAdmissibleDamping (rSeq : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, rSeq t ∈ Set.Ioc (0 : ℝ) 1) ∧ ∃ r ∈ Set.Ioc (0 : ℝ) 1, HasProd rSeq r

@[simp]
theorem isAdmissibleDamping_iff {rSeq : ℕ → ℝ} :
    IsAdmissibleDamping rSeq ↔
      (∀ t : ℕ, rSeq t ∈ Set.Ioc (0 : ℝ) 1) ∧ ∃ r ∈ Set.Ioc (0 : ℝ) 1, HasProd rSeq r := Iff.rfl

/-- **Condition 2 (Subroutine admissibility, `\label{cond:sub}`):** for all `t`, (i) `‖d_t‖ ≤ D_A`
and `x_t - \gamma d_t ∈ X` for `0 ≤ \gamma ≤ \gamma_t^{\max}`, (ii) `\mathcal{G}` is infinite,
(iii) if `f` is convex then `\exists R \ge 1` with `⟪gradf x_t, d_t⟫ \ge (f x_t - f xStar) / R`,
together with `0 ≤ ⟪gradf x_t, d_t⟫` (`unified.tex:26`). -/
structure IsAdmissibleSubroutine (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ)
    (X : Set E) (D_A : ℝ) (xStar : E) : Prop where
  dir_norm_le : ∀ t, ‖acFwDir f gradf rSeq sub lmo x₀ L₀ t‖ ≤ D_A
  gammaMax_nonneg : ∀ t, (0 : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t
  segment_mem : ∀ t (γ : ℝ), 0 ≤ γ → (γ : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t →
    acFwX f gradf rSeq sub lmo x₀ L₀ t - γ • acFwDir f gradf rSeq sub lmo x₀ L₀ t ∈ X
  dir_nonneg : ∀ t, 0 ≤ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
    acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫
  good_infinite : (goodIterSet f gradf rSeq sub lmo x₀ L₀).Infinite
  convex_gap : ConvexOn ℝ Set.univ f → ∃ R : ℝ, 1 ≤ R ∧
    ∀ t, (f (acFwX f gradf rSeq sub lmo x₀ L₀ t) - f xStar) / R ≤
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t), acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫

/-- Under nonnegativity of `⟪gradf x_t, d_t⟫`, `L_0 ≥ 0`, and `γ_t^{\max} ≥ 0`, `0 ≤ γ_t`. -/
theorem acFwGamma_nonneg (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (hdir : ∀ t, 0 ≤ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
      acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫)
    (hgmax : ∀ t, (0 : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t) (t : ℕ) :
    0 ≤ acFwGamma f gradf rSeq sub lmo x₀ L₀ t := by
  refine cappedStep_nonneg ?_ (hgmax t)
  exact div_nonneg (hdir t) (mul_nonneg (acFwL_nonneg f gradf rSeq sub lmo x₀ hL₀ t) (sq_nonneg _))

/-- Feasibility of all iterates `x_t ∈ X` when `x₀ ∈ X` and `segment_mem` holds. -/
theorem acFwX_mem (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) {x₀ : E} {L₀ : ℝ} {X : Set E}
    (hx₀ : x₀ ∈ X) (hL₀ : 0 ≤ L₀)
    (hdir : ∀ t, 0 ≤ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
      acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫)
    (hgmax : ∀ t, (0 : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t)
    (hseg : ∀ t (γ : ℝ), 0 ≤ γ → (γ : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t →
      acFwX f gradf rSeq sub lmo x₀ L₀ t - γ • acFwDir f gradf rSeq sub lmo x₀ L₀ t ∈ X)
    (t : ℕ) :
    acFwX f gradf rSeq sub lmo x₀ L₀ t ∈ X := by
  induction t with
  | zero => simpa using hx₀
  | succ k ih =>
    rw [acFwX_succ]
    split_ifs
    · exact hseg k _ (acFwGamma_nonneg f gradf rSeq sub lmo x₀ hL₀ hdir hgmax k)
        (cappedStep_le_right _ _)
    · exact ih

end Algorithm

section CoreLemmas

variable {E St : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma (`\label{lemma:Lipschitz}`):** if `f` has `L`-Lipschitz gradient `gradf`, `0 ≤ L₀ ≤ L`,
and `r_t ≤ 1` for all `t`, then `L_t ≤ L` for all `t ≥ 0`. -/
theorem acFwL_le_L {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} (hr_le : ∀ t, rSeq t ≤ 1)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E)
    {x₀ : E} {L₀ : ℝ} (hL₀_nonneg : 0 ≤ L₀) (hL₀ : L₀ ≤ L) (t : ℕ) :
    acFwL f gradf rSeq sub lmo x₀ L₀ t ≤ L := by
  induction t with
  | zero => simpa using hL₀
  | succ k ih =>
    rw [acFwL_succ]
    refine max_le (localLipEst_le_of_hasLipschitzGrad hsmooth _ _) ?_
    exact (mul_le_of_le_one_left (acFwL_nonneg f gradf rSeq sub lmo x₀ hL₀_nonneg k)
      (hr_le k)).trans ih

/-- Initialization specialization of `\label{lemma:Lipschitz}` with
`L₀ = localLipEst f gradf xNeg1 x₀`. -/
theorem acFwL_init_le_L {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} (hr_le : ∀ t, rSeq t ≤ 1)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (xNeg1 x₀ : E) (t : ℕ) :
    acFwL f gradf rSeq sub lmo x₀ (localLipEst f gradf xNeg1 x₀) t ≤ L :=
  acFwL_le_L hsmooth hr_le sub lmo (localLipEst_nonneg f gradf xNeg1 x₀)
    (localLipEst_le_of_hasLipschitzGrad hsmooth xNeg1 x₀) t

/-- Partial products of an admissible damping sequence bound the infinite product `r` from above:
for any `s : Finset ℕ`, `r ≤ ∏ t ∈ s, rSeq t`. -/
theorem hasProd_le_finset_prod {rSeq : ℕ → ℝ} {r : ℝ} (hr_bounds : ∀ t, rSeq t ∈ Set.Ioc (0 : ℝ) 1)
    (hprod : HasProd rSeq r) (s : Finset ℕ) :
    r ≤ ∏ t ∈ s, rSeq t := by
  have hev : ∀ᶠ u : Finset ℕ in Filter.atTop, ∏ t ∈ u, rSeq t ≤ ∏ t ∈ s, rSeq t := by
    refine Filter.eventually_atTop.mpr ⟨s, fun u hsu ↦ ?_⟩
    rw [← Finset.prod_sdiff hsu]
    have h1 : ∏ t ∈ u \ s, rSeq t ≤ 1 := Finset.prod_le_one₀ (fun t _ ↦ (hr_bounds t).1.le)
      (fun t _ ↦ (hr_bounds t).2)
    have h2 : 0 ≤ ∏ t ∈ s, rSeq t := Finset.prod_nonneg fun t _ ↦ (hr_bounds t).1.le
    simpa [mul_comm] using mul_le_mul_of_nonneg_left h1 h2
  exact le_of_tendsto hprod hev

/-- Upper bound on the number of non-significant-descent iterations in `[T] = {0, ..., T}`:
`|I_η^c ∩ [T]| ≤ ⌊log_η(L / (r * L₀))⌋`. -/
theorem card_compl_sigDescentSet_inter_le {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ t, rSeq t ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (T : ℕ) :
    ((sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)ᶜ ∩ Set.Iic T).ncard ≤
      Nat.floor (Real.logb η (L / (r * L₀))) := by
  classical
  set p := fun t : ℕ ↦ t ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η
  set LSeq := acFwL f gradf rSeq sub lmo x₀ L₀
  have hL_pos : ∀ t, 0 < LSeq t := fun t ↦ acFwL_pos f gradf rSeq sub lmo x₀ hL₀_pos
    (fun k ↦ (hdamp.1 k).1) t
  have hL_le : LSeq (T + 1) ≤ L :=
    acFwL_le_L hsmooth (fun k ↦ (hdamp.1 k).2) sub lmo hL₀_pos.le hL₀_le (T + 1)
  have hratio_lb : ∀ t, (if p t then rSeq t else η) ≤ LSeq (t + 1) / LSeq t := by
    intro t
    split_ifs with ht
    · rw [le_div_iff₀ (hL_pos t)]
      change rSeq t * LSeq t ≤ acFwL f gradf rSeq sub lmo x₀ L₀ (t + 1)
      rw [acFwL_succ]
      exact le_max_right _ _
    · have hgt : η * LSeq t < LSeq (t + 1) := lt_of_not_ge (fun hle ↦ ht hle)
      exact ((lt_div_iff₀ (hL_pos t)).mpr hgt).le
  have hprod_eq : ∏ t ∈ Finset.range (T + 1), (LSeq (t + 1) / LSeq t) = LSeq (T + 1) / L₀ := by
    have htele : ∀ n, ∏ t ∈ Finset.range n, (LSeq (t + 1) / LSeq t) = LSeq n / LSeq 0 := by
      intro n
      induction n with
      | zero => simp [div_self (hL_pos 0).ne']
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        have hk : LSeq k ≠ 0 := (hL_pos k).ne'
        have h0 : LSeq 0 ≠ 0 := (hL_pos 0).ne'
        field_simp
    simpa [LSeq, acFwL_zero] using htele (T + 1)
  have hprod_lb :
      (∏ t ∈ Finset.range (T + 1), rSeq t) *
        η ^ ((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card ≤
      ∏ t ∈ Finset.range (T + 1), (if p t then rSeq t else η) := by
    have hsplit1 :
        ∏ t ∈ Finset.range (T + 1), (if p t then rSeq t else η) =
          (∏ t ∈ (Finset.range (T + 1)).filter p, rSeq t) *
            (∏ t ∈ (Finset.range (T + 1)).filter (fun t ↦ ¬ p t), η) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (T + 1)) p]
      congr 1
      · exact Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
      · exact Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    have hsplit2 :
        ∏ t ∈ Finset.range (T + 1), rSeq t =
          (∏ t ∈ (Finset.range (T + 1)).filter p, rSeq t) *
            (∏ t ∈ (Finset.range (T + 1)).filter (fun t ↦ ¬ p t), rSeq t) :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.range (T + 1)) p rSeq).symm
    have hr_sub : ∏ t ∈ (Finset.range (T + 1)).filter (fun t ↦ ¬ p t), rSeq t ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ ↦ (hdamp.1 t).1.le) (fun t _ ↦ (hdamp.1 t).2)
    have hp_nonneg : 0 ≤ ∏ t ∈ (Finset.range (T + 1)).filter p, rSeq t :=
      Finset.prod_nonneg fun t _ ↦ (hdamp.1 t).1.le
    have hη_nonneg : 0 ≤ η ^ ((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card := by
      positivity
    rw [hsplit1, hsplit2, Finset.prod_const]
    have hmul : (∏ t ∈ (Finset.range (T + 1)).filter p, rSeq t) *
        (∏ t ∈ (Finset.range (T + 1)).filter (fun t ↦ ¬ p t), rSeq t) ≤
        (∏ t ∈ (Finset.range (T + 1)).filter p, rSeq t) * 1 :=
      mul_le_mul_of_nonneg_left hr_sub hp_nonneg
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right hmul hη_nonneg
  have hprod_chain :
      r * η ^ ((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card ≤ L / L₀ := by
    have hr_le := hasProd_le_finset_prod hdamp.1 hdamp.2.2 (Finset.range (T + 1))
    have hstep1 : r * η ^ ((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card ≤
        (∏ t ∈ Finset.range (T + 1), rSeq t) *
          η ^ ((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card :=
      mul_le_mul_of_nonneg_right hr_le (by positivity)
    have hstep2 : ∏ t ∈ Finset.range (T + 1), (if p t then rSeq t else η) ≤
        ∏ t ∈ Finset.range (T + 1), (LSeq (t + 1) / LSeq t) :=
      Finset.prod_le_prod₀
        (fun t _ ↦ by split_ifs <;> [exact (hdamp.1 t).1.le; exact hη.le.trans' zero_le_one])
        (fun t _ ↦ hratio_lb t)
    have hstep3 : LSeq (T + 1) / L₀ ≤ L / L₀ := div_le_div_of_nonneg_right hL_le hL₀_pos.le
    exact hstep1.trans (hprod_lb.trans (hstep2.trans (hprod_eq ▸ hstep3)))
  have hr_pos : 0 < r := hdamp.2.1.1
  have hpow_le :
      η ^ ((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card ≤ L / (r * L₀) := by
    rw [le_div_iff₀ (mul_pos hr_pos hL₀_pos)]
    have h := mul_le_mul_of_nonneg_left hprod_chain hL₀_pos.le
    rw [mul_div_cancel₀ L hL₀_pos.ne'] at h
    linarith
  have hlog_le :
      (((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card : ℝ) ≤
        Real.logb η (L / (r * L₀)) := by
    have h1 : (0 : ℝ) < η ^ ((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card := by positivity
    calc (((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card : ℝ)
        = Real.logb η (η ^ ((Finset.range (T + 1)).filter (fun t ↦ ¬ p t)).card) := by
          rw [← Real.rpow_natCast, Real.logb_rpow (zero_lt_one.trans hη) hη.ne']
      _ ≤ Real.logb η (L / (r * L₀)) :=
          Real.logb_le_logb_of_le hη h1 hpow_le
  have hset_eq : (sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)ᶜ ∩ Set.Iic T =
      (((Finset.range (T + 1)).filter (fun t ↦ ¬ p t) : Finset ℕ) : Set ℕ) := by
    ext t
    simp [p, Set.mem_Iic, and_comm]
  rw [hset_eq, Set.ncard_coe_finset]
  exact Nat.le_floor hlog_le

/-- **Lemma (`\label{lemma:index}`):** under `ass:smooth-functions`, `cond:r_t`, `η > 1`, and
`0 < L₀ ≤ L`:
1. The non-significant-descent complement `(I_η)^c` is finite, so `I_η` is infinite.
2. The `t`-th element `k_t := Nat.nth (· ∈ I_η) t` satisfies
   `t ≤ k_t ≤ t + ⌊log_η(L / (r * L₀))⌋`. -/
theorem compl_sigDescentSet_finite {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ t, rSeq t ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)ᶜ.Finite := by
  classical
  set S := (sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)ᶜ
  set C := Nat.floor (Real.logb η (L / (r * L₀)))
  by_contra hinf
  have hinf' : S.Infinite := hinf
  obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq (C + 1)
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  set T := F.sup' hFne id
  have hsub : (F : Set ℕ) ⊆ S ∩ Set.Iic T := by
    intro t ht
    exact ⟨hFS ht, Finset.le_sup' id ht⟩
  have hfin : (S ∩ Set.Iic T).Finite := (Set.finite_Iic T).subset Set.inter_subset_right
  have hle := (Set.ncard_le_ncard hsub hfin).trans
    (card_compl_sigDescentSet_inter_le hsmooth hdamp sub lmo x₀ hη hL₀_pos hL₀_le T)
  rw [Set.ncard_coe_finset] at hle
  omega

/-- The significant-descent index set `\mathcal{I}_\eta` is infinite. -/
theorem sigDescentSet_infinite {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ t, rSeq t ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (sigDescentSet f gradf rSeq sub lmo x₀ L₀ η).Infinite := by
  have hfin := compl_sigDescentSet_finite hsmooth hdamp sub lmo x₀ hη hL₀_pos hL₀_le
  exact (Set.infinite_univ_iff.mpr inferInstance).sdiff hfin |>.mono (by simp)

/-- **Index bound (`\label{eq:index}` in `\label{lemma:index}`):**
if `k_t` denotes the `(t + 1)`-st smallest element (`Nat.nth`) of `\mathcal{I}_\eta`, then
`t ≤ k_t ≤ t + ⌊log_η(L / (r * L₀))⌋`. -/
theorem index_bound_sigDescentSet {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ t, rSeq t ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ}
    (hη : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    let k_t := Nat.nth (· ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η) t
    t ≤ k_t ∧ k_t ≤ t + Nat.floor (Real.logb η (L / (r * L₀))) := by
  classical
  set p := fun n : ℕ ↦ n ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η
  have hinf : (Set.ofPred p).Infinite :=
    sigDescentSet_infinite hsmooth hdamp sub lmo x₀ hη hL₀_pos hL₀_le
  set k_t := Nat.nth p t
  have hlo : t ≤ k_t := Nat.le_nth fun hfin ↦ absurd hfin hinf
  have hcount : ((Finset.range (k_t + 1)).filter p).card = t + 1 := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_succ_of_infinite hinf t
  have hpart : ((Finset.range (k_t + 1)).filter p).card +
      ((Finset.range (k_t + 1)).filter (fun n ↦ ¬ p n)).card = k_t + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hcompl := card_compl_sigDescentSet_inter_le hsmooth hdamp sub lmo x₀ hη hL₀_pos hL₀_le k_t
  have hset_eq : (sigDescentSet f gradf rSeq sub lmo x₀ L₀ η)ᶜ ∩ Set.Iic k_t =
      (((Finset.range (k_t + 1)).filter (fun n ↦ ¬ p n) : Finset ℕ) : Set ℕ) := by
    ext n
    simp [p, Set.mem_Iic, and_comm]
  rw [hset_eq, Set.ncard_coe_finset] at hcompl
  refine ⟨hlo, ?_⟩
  omega

/-- **Lemma (`\label{lem:basic}` part (i)):**
`f(x_{t+1}) ≤ f(\bar x_{t+1}) ≤ f(x_t) - γ_t ⟪gradf x_t, d_t⟫ + (L_{t+1}/2) γ_t^2 ‖d_t‖^2`. -/
theorem acFw_one_step (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ : ℝ) (t : ℕ) :
    let x := acFwX f gradf rSeq sub lmo x₀ L₀ t
    let x' := acFwX f gradf rSeq sub lmo x₀ L₀ (t + 1)
    let xBar := acFwXBar f gradf rSeq sub lmo x₀ L₀ t
    let d := acFwDir f gradf rSeq sub lmo x₀ L₀ t
    let γ := acFwGamma f gradf rSeq sub lmo x₀ L₀ t
    let L_next := acFwL f gradf rSeq sub lmo x₀ L₀ (t + 1)
    f x' ≤ f xBar ∧ f xBar ≤ f x - γ * ⟪gradf x, d⟫ + (L_next / 2) * γ ^ 2 * ‖d‖ ^ 2 := by
  refine ⟨acFw_apply_succ_le_xBar f gradf rSeq sub lmo x₀ L₀ t, ?_⟩
  have hlip_le : localLipEst f gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t)
      (acFwXBar f gradf rSeq sub lmo x₀ L₀ t) ≤ acFwL f gradf rSeq sub lmo x₀ L₀ (t + 1) := by
    rw [acFwL_succ]
    exact le_max_left _ _
  have hquad := apply_le_of_localLipEst_le hlip_le
  have hdiff : acFwXBar f gradf rSeq sub lmo x₀ L₀ t - acFwX f gradf rSeq sub lmo x₀ L₀ t =
      -(acFwGamma f gradf rSeq sub lmo x₀ L₀ t • acFwDir f gradf rSeq sub lmo x₀ L₀ t) := by
    simp [acFwXBar, sub_sub_cancel_left]
  rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hquad
  linarith

/-- **Lemma (`\label{lem:basic}` part (ii)):**
if `t ∈ \mathcal{I}_\eta`, `0 < L_t`, and `0 ≤ ⟪gradf x_t, d_t⟫`, then
`f(x_{t+1}) ≤ f(x_t) - (1 - \eta / 2) γ_t ⟪gradf x_t, d_t⟫`. -/
theorem acFw_descent_sig (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) {t : ℕ}
    (hLt_pos : 0 < acFwL f gradf rSeq sub lmo x₀ L₀ t)
    (hgmax : (0 : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t)
    (hdir : 0 ≤ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
      acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫)
    (ht : t ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η) :
    let x := acFwX f gradf rSeq sub lmo x₀ L₀ t
    let x' := acFwX f gradf rSeq sub lmo x₀ L₀ (t + 1)
    let d := acFwDir f gradf rSeq sub lmo x₀ L₀ t
    let γ := acFwGamma f gradf rSeq sub lmo x₀ L₀ t
    f x' ≤ f x - (1 - η / 2) * γ * ⟪gradf x, d⟫ := by
  have ⟨h1, h2⟩ := acFw_one_step f gradf rSeq sub lmo x₀ L₀ t
  set x := acFwX f gradf rSeq sub lmo x₀ L₀ t
  set d := acFwDir f gradf rSeq sub lmo x₀ L₀ t
  set L_t := acFwL f gradf rSeq sub lmo x₀ L₀ t
  set L_next := acFwL f gradf rSeq sub lmo x₀ L₀ (t + 1)
  set γ := acFwGamma f gradf rSeq sub lmo x₀ L₀ t
  have hγ_nonneg : 0 ≤ γ := cappedStep_nonneg
    (div_nonneg hdir (mul_nonneg hLt_pos.le (sq_nonneg _))) hgmax
  have hγL : γ * L_t * ‖d‖ ^ 2 ≤ ⟪gradf x, d⟫ := by
    by_cases hd : d = 0
    · simp [hd]
    · have hden_pos : 0 < L_t * ‖d‖ ^ 2 := mul_pos hLt_pos (sq_pos_of_pos (norm_pos_iff.mpr hd))
      have hle_raw : γ ≤ ⟪gradf x, d⟫ / (L_t * ‖d‖ ^ 2) :=
        cappedStep_le_left _ _
      calc γ * L_t * ‖d‖ ^ 2 = γ * (L_t * ‖d‖ ^ 2) := by ring
        _ ≤ (⟪gradf x, d⟫ / (L_t * ‖d‖ ^ 2)) * (L_t * ‖d‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hle_raw hden_pos.le
        _ = ⟪gradf x, d⟫ := div_mul_cancel₀ _ hden_pos.ne'
  have hL_next : L_next ≤ η * L_t := ht
  have hquad_term : (L_next / 2) * γ ^ 2 * ‖d‖ ^ 2 ≤ (η / 2) * γ * ⟪gradf x, d⟫ := by
    calc (L_next / 2) * γ ^ 2 * ‖d‖ ^ 2
        ≤ ((η * L_t) / 2) * γ ^ 2 * ‖d‖ ^ 2 := by gcongr
      _ = (η / 2) * γ * (γ * L_t * ‖d‖ ^ 2) := by ring
      _ ≤ (η / 2) * γ * ⟪gradf x, d⟫ := by
          have hη_nonneg : 0 ≤ η / 2 := by
            have hLnext_nonneg : 0 ≤ L_next := by
              rw [show L_next = acFwL f gradf rSeq sub lmo x₀ L₀ (t + 1) from rfl, acFwL_succ]
              exact le_max_of_le_left (localLipEst_nonneg _ _ _ _)
            nlinarith
          exact mul_le_mul_of_nonneg_left hγL (mul_nonneg hη_nonneg hγ_nonneg)
  linarith

/-- **Lemma (`\label{lem:basic}` part (iii)):**
if `t ∈ \mathcal{G} \cap \mathcal{I}_\eta`, `0 < L_t`, `0 ≤ ⟪gradf x_t, d_t⟫`, and `η < 2`, then
`f(x_{t+1}) ≤ f(x_t) - (1 - \eta / 2) * min 1 (⟪gradf x_t, d_t⟫ / (L_t ‖d_t‖^2)) *`
`⟪gradf x_t, d_t⟫`. -/
theorem acFw_descent_good_sig (f : E → ℝ) (gradf : E → E) (rSeq : ℕ → ℝ)
    (sub : AcFwSubroutine E St) (lmo : ℕ → E → E) (x₀ : E) (L₀ η : ℝ) {t : ℕ}
    (hη : η < 2) (hLt_pos : 0 < acFwL f gradf rSeq sub lmo x₀ L₀ t)
    (hgmax : (0 : WithTop ℝ) ≤ acFwGammaMax f gradf rSeq sub lmo x₀ L₀ t)
    (hdir : 0 ≤ ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
      acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫)
    (htG : t ∈ goodIterSet f gradf rSeq sub lmo x₀ L₀)
    (htI : t ∈ sigDescentSet f gradf rSeq sub lmo x₀ L₀ η) :
    let x := acFwX f gradf rSeq sub lmo x₀ L₀ t
    let x' := acFwX f gradf rSeq sub lmo x₀ L₀ (t + 1)
    let d := acFwDir f gradf rSeq sub lmo x₀ L₀ t
    let L_t := acFwL f gradf rSeq sub lmo x₀ L₀ t
    f x' ≤ f x - (1 - η / 2) * min 1 (⟪gradf x, d⟫ / (L_t * ‖d‖ ^ 2)) * ⟪gradf x, d⟫ := by
  have hs := acFw_descent_sig f gradf rSeq sub lmo x₀ L₀ η hLt_pos hgmax hdir htI
  have hmin : min 1 (⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
      acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫ /
      (acFwL f gradf rSeq sub lmo x₀ L₀ t * ‖acFwDir f gradf rSeq sub lmo x₀ L₀ t‖ ^ 2)) ≤
      acFwGamma f gradf rSeq sub lmo x₀ L₀ t :=
    min_one_le_cappedStep_of_good _ htG
  have h1 : 0 ≤ (1 - η / 2) * ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ t),
      acFwDir f gradf rSeq sub lmo x₀ L₀ t⟫ := mul_nonneg (by linarith) hdir
  nlinarith [mul_le_mul_of_nonneg_left hmin h1]

/-- **Lemma (`\label{lem:basic}` part (iv)):**
if `f` is convex on `Set.univ` with gradient `gradf`, `xStar ∈ convexHull ℝ A`, and `v` minimizes
`⟪gradf x, ·⟫` over `A`, then `f x - f xStar ≤ ⟪gradf x, x - v⟫`. -/
theorem frankWolfeGap_convex_ge {f : E → ℝ} {gradf : E → E} {A : Set E}
    (hf : ConvexOn ℝ Set.univ f) (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    {xStar x v : E} (hxStar : xStar ∈ convexHull ℝ A)
    (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    f x - f xStar ≤ ⟪gradf x, x - v⟫ := by
  have hconv : f x + ⟪gradf x, xStar - x⟫ ≤ f xStar :=
    hf.add_inner_le_of_hasFDerivAt (hgrad x) xStar
  let φ : E →ₗ[ℝ] ℝ := (innerSL ℝ (-gradf x) : E →ₗ[ℝ] ℝ)
  have hlin : ∀ q ∈ A, φ q ≤ ⟪-gradf x, v⟫ := fun q hq ↦ by
    change ⟪-gradf x, q⟫ ≤ ⟪-gradf x, v⟫
    simp only [inner_neg_left, neg_le_neg_iff]
    exact hmin hq
  have hhull : φ xStar ≤ ⟪-gradf x, v⟫ :=
    IsLinearMap.le_of_mem_convexHull φ.isLinear hlin hxStar
  change ⟪-gradf x, xStar⟫ ≤ ⟪-gradf x, v⟫ at hhull
  simp only [inner_neg_left, neg_le_neg_iff] at hhull
  rw [inner_sub_right] at hconv ⊢
  linarith

end CoreLemmas

end Papers.arxiv_2605_15512
