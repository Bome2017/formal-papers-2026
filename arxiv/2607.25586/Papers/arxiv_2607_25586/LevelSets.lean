module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Wang, Leonardo Cianfanelli, Giacomo
   Como, Wenjun Mei, "A Minimal Dynamical Model for Incubation-Outbreak Transitions in Social
   Norm Diffusion", arXiv:2607.25586 (v1), https://arxiv.org/abs/2607.25586v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2607_25586.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Incubation-Outbreak Social Norm Diffusion Model: Level Sets of the Invariant

Formalization of the level-curve parametrization and analytic geometry of the invariant of motion
for the normalized social norm diffusion model (`arXiv:2607.25586v1`), covering the explicit level
curves $g_\varepsilon$, threshold level $\varepsilon_\beta$, convexity classification, critical
points $(\hat{x}_\varepsilon, \hat{y}_\varepsilon)$, sublinear upper bound on
$\hat{y}_\varepsilon$, and uniform local quadratic upper bounds near $\hat{x}_\varepsilon$.

## Main declarations

* `levelConst`, `thresholdEps`, `thresholdEps_eq_neg_invariantH`, `thresholdEps_pos`,
  `levelConst_eq_thresholdEps_sub`: level-set integration constant $C_{\varepsilon,\beta}$ and
  subcritical threshold $\varepsilon_\beta = -H_\beta(\gamma/\beta, 0)$.
* `levelCurve`, `levelCurve_at_one`, `continuousOn_levelCurve`, `invariantH_levelCurve`,
  `invariantH_eq_iff_eq_levelCurve`: explicit level curve $g_\varepsilon : [0, 1] \to \mathbb{R}$
  and equivalence
  $H_\beta(x, y) = H_\beta(\gamma/\beta, 0) + \varepsilon \iff y = g_\varepsilon(x)$.
* `levelCurveDeriv`, `levelCurveDeriv2`, `hasDerivAt_levelCurve`, `hasDerivAt_levelCurveDeriv`,
  `strictConvexOn_levelCurve_of_one_le`, `strictConvexOn_levelCurve_of_lt`,
  `levelCurve_at_threshold`, `convexOn_levelCurve_at_threshold`,
  `strictConcaveOn_levelCurve_of_gt`, `strictConvexOn_levelCurve_iff`,
  `convexOn_levelCurve_iff`: first and second derivatives on $(-\infty, 1)$ and complete convexity
  classification across parameter regimes.
* `IsStrictConvexRegime`, `IsConvexRegime`, `critX`, `critY`, `critX_mem_Ico`,
  `crit_mem_stateSet`, `levelCurve_critX`, `hasDerivAt_levelCurve_critX`,
  `unique_stationary_levelCurve`, `isStrictMinOn_levelCurve_critX`,
  `isStrictMinOn_levelCurve_at_threshold`, `levelCurveDeriv_at_threshold`,
  `strictAntiOn_levelCurve_left`, `strictMonoOn_levelCurve_right`, `hasDerivAt_critX_pos`,
  `hasDerivAt_critY_pos`, `strictMonoOn_critX`, `strictMonoOn_critY`: critical point curve
  $(\hat{x}_\varepsilon, \hat{y}_\varepsilon)$, strict minimality, monotonicity branches, and
  strict monotonicity in $\varepsilon$.
* `critY_le_pow_mul`: global linear upper bound
  $\hat{y}_\varepsilon \le (1 - \gamma/\beta)^\beta \varepsilon$ across the convex regime.
* `quadBoundConst`, `levelCurve_quadratic_bound`: uniform local quadratic upper bound on
  $g_\varepsilon$ over $[\hat{x}_\varepsilon - \sqrt{\varepsilon},
  \hat{x}_\varepsilon + \sqrt{\varepsilon}]$ for small $\varepsilon \ge 0$.

## Source correspondence

* Source: `draft_R2.tex` (`arXiv:2607.25586v1`).
* Section 4 (`\label{sec:H}`, `\eqref{eq:g}`, `\eqref{eq:C}`, `\label{lemma:g}` (i)--(v),
  `\eqref{eq:xy}`, `\eqref{eq:mono}`) and Appendix A (`\eqref{eq:g'}`, `\eqref{eq:g''}`,
  `\eqref{der1:xy}`, `\eqref{eq:limit_x}`).

## Formalization Notes

* In `draft_R2.tex` (`arXiv:2607.25586v1`), Section 4, Lemma 4.1(iii) (`\label{lemma:g}`(iii)),
  the statement asserts that for every $\varepsilon \ge 0$ such that $g_\varepsilon$ is convex,
  $g_\varepsilon$ admits a unique stationary point $(\hat{x}_\varepsilon, \hat{y}_\varepsilon)$
  in $A$, and that $\partial \hat{x}_\varepsilon / \partial \varepsilon =
  \partial \hat{y}_\varepsilon / \partial \varepsilon > 0$ for every $\varepsilon \ge 0$.
  When $\beta < 1$ and $\varepsilon = \varepsilon_\beta$, $g_{\varepsilon_\beta}(x) =
  1 - \gamma/\beta + (\beta / (1 - \beta))(1 - x)$ is affine (hence convex), so its derivative
  $g'_{\varepsilon_\beta}(x) = -\beta / (1 - \beta) < 0$ never vanishes and no stationary point
  exists, while the boundary point $(\hat{x}_{\varepsilon_\beta}, \hat{y}_{\varepsilon_\beta}) =
  (1, 1 - \gamma/\beta) \in A$ remains the strict global minimizer of $g_{\varepsilon_\beta}$ on
  $[0, 1]$. Moreover, for $\beta < 1$ and $\varepsilon > \varepsilon_\beta$,
  $(1 - \beta) C_{\varepsilon,\beta} < 0$, so the fractional power in \eqref{eq:xy} is not
  real-valued in general (and when $1/(1 - \beta)$ is an odd integer, $\hat{x}_\varepsilon > 1$
  exits $A$; when $1/(1 - \beta)$ is an even integer, $\partial \hat{x}_\varepsilon /
  \partial \varepsilon \le 0$). As noted in Appendix A, stationary points exist and satisfy
  strict monotonicity in $\varepsilon$ on the strictly convex regime
  $\varepsilon \ge 0$ with $\beta \ge 1$ or $\varepsilon < \varepsilon_\beta$. Both the
  strictly convex regime and the threshold boundary $\varepsilon = \varepsilon_\beta$ are
  formalized in `hasDerivAt_levelCurve_critX`, `unique_stationary_levelCurve`,
  `isStrictMinOn_levelCurve_critX`, `isStrictMinOn_levelCurve_at_threshold`,
  `levelCurveDeriv_at_threshold`, and `strictMonoOn_critX`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2607_25586

/-! ## 1. Level-Set Constants, Threshold, and Parametrization -/

section Definitions

/-- Integration constant `C_{ε, β} = (1 - γ / β) ^ (1 - β) / (1 - β) - ε` parametrizing the
level curves of `invariantH` for `β ≠ 1`. -/
noncomputable def levelConst (β γ ε : ℝ) : ℝ :=
  (1 - γ / β) ^ (1 - β) / (1 - β) - ε

/-- Defining equality for `levelConst`. -/
theorem levelConst_def (β γ ε : ℝ) :
    levelConst β γ ε = (1 - γ / β) ^ (1 - β) / (1 - β) - ε := rfl

/-- Critical threshold `ε_β = (1 - γ / β) ^ (1 - β) / (1 - β)` separating convex and concave
level curves when `β < 1`. -/
noncomputable def thresholdEps (β γ : ℝ) : ℝ :=
  (1 - γ / β) ^ (1 - β) / (1 - β)

/-- Defining equality for `thresholdEps`. -/
theorem thresholdEps_def (β γ : ℝ) :
    thresholdEps β γ = (1 - γ / β) ^ (1 - β) / (1 - β) := rfl

/-- Relation `levelConst β γ ε = thresholdEps β γ - ε`. -/
theorem levelConst_eq_thresholdEps_sub (β γ ε : ℝ) :
    levelConst β γ ε = thresholdEps β γ - ε := rfl

/-- For `0 < γ < β` and `β ≠ 1`, `thresholdEps β γ = -invariantH β γ (γ / β) 0`. -/
theorem thresholdEps_eq_neg_invariantH {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≠ 1) :
    thresholdEps β γ = -invariantH β γ (γ / β) 0 := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [invariantH_ne_one hβ]
  have hpow : (1 - γ / β) * (1 - γ / β) ^ (-β) = (1 - γ / β) ^ (1 - β) := by
    have h1 : (1 : ℝ) - β = 1 + (-β) := sub_eq_add_neg 1 β
    rw [h1, Real.rpow_add hpos 1 (-β), Real.rpow_one]
  have h0 : 0 + γ / β - 1 = -(1 - γ / β) := by ring
  rw [h0, neg_mul, hpow, thresholdEps_def]
  field_simp [h1b]
  ring

/-- For `0 < γ < β < 1`, the threshold `thresholdEps β γ` is strictly positive. -/
theorem thresholdEps_pos {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (hβ : β < 1) :
    0 < thresholdEps β γ := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
  exact div_pos (Real.rpow_pos_of_pos hpos (1 - β)) (sub_pos.mpr hβ)

private lemma thresholdEps_neg_of_one_lt {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (hβ : 1 < β) :
    thresholdEps β γ < 0 := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
  exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hpos (1 - β)) (sub_neg.mpr hβ)

/-- Explicit level curve `g_ε(x)` of the invariant `invariantH β γ` at level
`invariantH β γ (γ / β) 0 + ε`. -/
noncomputable def levelCurve (β γ ε x : ℝ) : ℝ :=
  if β = 1 then 1 - γ + (1 - x) * (Real.log ((1 - x) / (1 - γ)) - 1 + ε)
  else 1 - γ / β + (β / (1 - β)) * (1 - x) - levelConst β γ ε * (1 - x) ^ β

/-- Defining equality for `levelCurve`. -/
theorem levelCurve_def (β γ ε x : ℝ) :
    levelCurve β γ ε x =
      if β = 1 then 1 - γ + (1 - x) * (Real.log ((1 - x) / (1 - γ)) - 1 + ε)
      else 1 - γ / β + (β / (1 - β)) * (1 - x) - levelConst β γ ε * (1 - x) ^ β := rfl

@[simp, grind =]
theorem levelCurve_one (γ ε x : ℝ) :
    levelCurve 1 γ ε x = 1 - γ + (1 - x) * (Real.log ((1 - x) / (1 - γ)) - 1 + ε) := by
  simp [levelCurve]

/-- Formula for `levelCurve β γ ε x` when `β ≠ 1`. -/
theorem levelCurve_ne_one {β : ℝ} (hβ : β ≠ 1) (γ ε x : ℝ) :
    levelCurve β γ ε x =
      1 - γ / β + (β / (1 - β)) * (1 - x) - levelConst β γ ε * (1 - x) ^ β := by
  simp [levelCurve, hβ]

/-- Value of `levelCurve β γ ε` at the right endpoint `x = 1` for `0 < β`. -/
theorem levelCurve_at_one {β γ : ℝ} (hβ : 0 < β) (ε : ℝ) :
    levelCurve β γ ε 1 = 1 - γ / β := by
  by_cases h1 : β = 1
  · subst h1
    simp
  · rw [levelCurve_ne_one h1, sub_self, mul_zero, add_zero, Real.zero_rpow hβ.ne', mul_zero,
      sub_zero]

/-- For `0 < γ < β`, `levelCurve β γ ε` is continuous on `[0, 1]`. -/
theorem continuousOn_levelCurve {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (ε : ℝ) :
    ContinuousOn (levelCurve β γ ε) (Icc 0 1) := by
  have hβ : 0 < β := hγ.trans hγβ
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    let f : ℝ → ℝ := fun x ↦
      1 - γ + (1 - x) * Real.log (1 - x) + (-Real.log (1 - γ) - 1 + ε) * (1 - x)
    have hf_cont : Continuous f :=
      (continuous_const.add (Real.continuous_mul_log.comp
        (continuous_const.sub continuous_id))).add
        (continuous_const.mul (continuous_const.sub continuous_id))
    refine hf_cont.continuousOn.congr fun x hx ↦ ?_
    simp only [levelCurve_one]
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [f]
    · rw [Real.log_div (sub_pos.mpr hx1).ne' h1γ.ne']
      dsimp [f]
      ring
  · have hcont : Continuous (fun x : ℝ ↦
        1 - γ / β + (β / (1 - β)) * (1 - x) - levelConst β γ ε * (1 - x) ^ β) :=
      (continuous_const.add (continuous_const.mul
        (continuous_const.sub continuous_id))).sub
        (continuous_const.mul
          ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hβ.le))
    exact hcont.continuousOn.congr fun x _ ↦ levelCurve_ne_one h1 γ ε x

/-- Critical internal belief coordinate `x̂_ε` where `g'_ε(x̂_ε) = 0` in the strictly convex
regime. -/
noncomputable def critX (β γ ε : ℝ) : ℝ :=
  if β = 1 then 1 - (1 - γ) * Real.exp (-ε)
  else 1 - ((1 - β) * levelConst β γ ε) ^ (1 / (1 - β))

/-- Defining equality for `critX`. -/
theorem critX_def (β γ ε : ℝ) :
    critX β γ ε =
      if β = 1 then 1 - (1 - γ) * Real.exp (-ε)
      else 1 - ((1 - β) * levelConst β γ ε) ^ (1 / (1 - β)) := rfl

@[simp, grind =]
theorem critX_one (γ ε : ℝ) : critX 1 γ ε = 1 - (1 - γ) * Real.exp (-ε) := by
  simp [critX]

/-- Formula for `critX β γ ε` when `β ≠ 1`. -/
theorem critX_ne_one {β : ℝ} (hβ : β ≠ 1) (γ ε : ℝ) :
    critX β γ ε = 1 - ((1 - β) * levelConst β γ ε) ^ (1 / (1 - β)) := by
  simp [critX, hβ]

/-- Critical public advocacy coordinate `ŷ_ε = x̂_ε - γ / β`. -/
noncomputable def critY (β γ ε : ℝ) : ℝ :=
  critX β γ ε - γ / β

/-- Defining equality for `critY`. -/
theorem critY_def (β γ ε : ℝ) : critY β γ ε = critX β γ ε - γ / β := rfl

@[simp, grind =]
theorem critY_one (γ ε : ℝ) : critY 1 γ ε = 1 - (1 - γ) * Real.exp (-ε) - γ := by
  simp [critY]

/-- Formula for `critY β γ ε` when `β ≠ 1`. -/
theorem critY_ne_one {β : ℝ} (hβ : β ≠ 1) (γ ε : ℝ) :
    critY β γ ε = 1 - ((1 - β) * levelConst β γ ε) ^ (1 / (1 - β)) - γ / β := by
  simp [critY, critX_ne_one hβ]

/-- Parameter regime where `ε ≥ 0` and `levelCurve β γ ε` is strictly convex on `[0, 1]`:
either `1 ≤ β` or `ε < thresholdEps β γ`. -/
def IsStrictConvexRegime (β γ ε : ℝ) : Prop :=
  0 ≤ ε ∧ (1 ≤ β ∨ ε < thresholdEps β γ)

/-- Defining equivalence for `IsStrictConvexRegime`. -/
theorem isStrictConvexRegime_def (β γ ε : ℝ) :
    IsStrictConvexRegime β γ ε ↔ 0 ≤ ε ∧ (1 ≤ β ∨ ε < thresholdEps β γ) := Iff.rfl

@[simp, grind =]
theorem isStrictConvexRegime_iff (β γ ε : ℝ) :
    IsStrictConvexRegime β γ ε ↔ 0 ≤ ε ∧ (1 ≤ β ∨ ε < thresholdEps β γ) := Iff.rfl

/-- Parameter regime where `ε ≥ 0` and `levelCurve β γ ε` is convex on `[0, 1]`:
either `1 ≤ β` or `ε ≤ thresholdEps β γ`. -/
def IsConvexRegime (β γ ε : ℝ) : Prop :=
  0 ≤ ε ∧ (1 ≤ β ∨ ε ≤ thresholdEps β γ)

/-- Defining equivalence for `IsConvexRegime`. -/
theorem isConvexRegime_def (β γ ε : ℝ) :
    IsConvexRegime β γ ε ↔ 0 ≤ ε ∧ (1 ≤ β ∨ ε ≤ thresholdEps β γ) := Iff.rfl

@[simp, grind =]
theorem isConvexRegime_iff (β γ ε : ℝ) :
    IsConvexRegime β γ ε ↔ 0 ≤ ε ∧ (1 ≤ β ∨ ε ≤ thresholdEps β γ) := Iff.rfl

end Definitions

/-! ## 2. Level-Set Equivalence -/

section LevelSetEquivalence

/-- For `0 < γ < β` and `x < 1`, evaluating `invariantH β γ` along `(x, levelCurve β γ ε x)`
yields `invariantH β γ (γ / β) 0 + ε`. -/
theorem invariantH_levelCurve {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (ε : ℝ) {x : ℝ}
    (hx : x < 1) :
    invariantH β γ x (levelCurve β γ ε x) = invariantH β γ (γ / β) 0 + ε := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    simp only [invariantH_one, levelCurve_one, div_one]
    have hnum : 1 - γ + (1 - x) * (Real.log ((1 - x) / (1 - γ)) - 1 + ε) + γ - 1 =
        (1 - x) * (Real.log ((1 - x) / (1 - γ)) - 1 + ε) := by ring
    rw [hnum, mul_div_cancel_left₀ _ h1x.ne', Real.log_div h1x.ne' h1γ.ne']
    have h0 : (0 + γ - 1) / (1 - γ) = -1 := by
      have hneg : 0 + γ - 1 = -(1 - γ) := by ring
      rw [hneg, neg_div, div_self h1γ.ne']
    rw [h0]
    ring
  · rw [invariantH_ne_one h1, levelCurve_ne_one h1]
    have hterm1 : 1 - γ / β + (β / (1 - β)) * (1 - x) - levelConst β γ ε * (1 - x) ^ β +
        γ / β - 1 = (β / (1 - β)) * (1 - x) - levelConst β γ ε * (1 - x) ^ β := by ring
    rw [hterm1, sub_mul, mul_assoc (β / (1 - β)), mul_assoc (levelConst β γ ε)]
    have hp1 : (1 - x) * (1 - x) ^ (-β) = (1 - x) ^ (1 - β) := by
      have h1sub : (1 : ℝ) - β = 1 + (-β) := sub_eq_add_neg 1 β
      rw [h1sub, Real.rpow_add h1x 1 (-β), Real.rpow_one]
    have hp2 : (1 - x) ^ β * (1 - x) ^ (-β) = 1 := by
      rw [← Real.rpow_add h1x β (-β), add_neg_cancel, Real.rpow_zero]
    rw [hp1, hp2, mul_one, sub_sub_cancel_left, levelConst_eq_thresholdEps_sub,
      thresholdEps_eq_neg_invariantH hγ hγβ h1]
    ring

/-- For `0 < γ < β` and `x < 1`, `(x, y)` lies on the `invariantH β γ (γ / β) 0 + ε` level set
if and only if `y = levelCurve β γ ε x`. -/
theorem invariantH_eq_iff_eq_levelCurve_of_lt {β γ ε x y : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hx : x < 1) :
    invariantH β γ x y = invariantH β γ (γ / β) 0 + ε ↔ y = levelCurve β γ ε x := by
  have hβ : 0 < β := hγ.trans hγβ
  rw [← invariantH_levelCurve hγ hγβ ε hx]
  exact (strictMono_invariantH_snd hβ hx).injective.eq_iff

/-- For `0 < γ < β` and `p : ℝ × ℝ` with `p.1 < 1`,
`invariantH β γ p.1 p.2 = invariantH β γ (γ / β) 0 + ε` if and only if
`p.2 = levelCurve β γ ε p.1`. -/
theorem invariantH_eq_iff_eq_levelCurve {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p : ℝ × ℝ} (hx : p.1 < 1) :
    invariantH β γ p.1 p.2 = invariantH β γ (γ / β) 0 + ε ↔ p.2 = levelCurve β γ ε p.1 :=
  invariantH_eq_iff_eq_levelCurve_of_lt hγ hγβ hx

end LevelSetEquivalence

/-! ## 3. Derivatives and Convexity Classification -/

section DerivativesAndConvexity

/-- First derivative `g'_ε(x)` of `levelCurve β γ ε` for `x < 1`. -/
noncomputable def levelCurveDeriv (β γ ε x : ℝ) : ℝ :=
  if β = 1 then -ε - Real.log ((1 - x) / (1 - γ))
  else -(β / (1 - β)) + levelConst β γ ε * β * (1 - x) ^ (β - 1)

/-- Defining equality for `levelCurveDeriv`. -/
theorem levelCurveDeriv_def (β γ ε x : ℝ) :
    levelCurveDeriv β γ ε x =
      if β = 1 then -ε - Real.log ((1 - x) / (1 - γ))
      else -(β / (1 - β)) + levelConst β γ ε * β * (1 - x) ^ (β - 1) := rfl

@[simp, grind =]
theorem levelCurveDeriv_one (γ ε x : ℝ) :
    levelCurveDeriv 1 γ ε x = -ε - Real.log ((1 - x) / (1 - γ)) := by
  simp [levelCurveDeriv]

/-- Formula for `levelCurveDeriv β γ ε x` when `β ≠ 1`. -/
theorem levelCurveDeriv_ne_one {β : ℝ} (hβ : β ≠ 1) (γ ε x : ℝ) :
    levelCurveDeriv β γ ε x =
      -(β / (1 - β)) + levelConst β γ ε * β * (1 - x) ^ (β - 1) := by
  simp [levelCurveDeriv, hβ]

/-- Second derivative `g''_ε(x)` of `levelCurve β γ ε` for `x < 1`. -/
noncomputable def levelCurveDeriv2 (β γ ε x : ℝ) : ℝ :=
  if β = 1 then (1 - x)⁻¹
  else levelConst β γ ε * β * (1 - β) * (1 - x) ^ (β - 2)

/-- Defining equality for `levelCurveDeriv2`. -/
theorem levelCurveDeriv2_def (β γ ε x : ℝ) :
    levelCurveDeriv2 β γ ε x =
      if β = 1 then (1 - x)⁻¹
      else levelConst β γ ε * β * (1 - β) * (1 - x) ^ (β - 2) := rfl

@[simp, grind =]
theorem levelCurveDeriv2_one (γ ε x : ℝ) :
    levelCurveDeriv2 1 γ ε x = (1 - x)⁻¹ := by
  simp [levelCurveDeriv2]

/-- Formula for `levelCurveDeriv2 β γ ε x` when `β ≠ 1`. -/
theorem levelCurveDeriv2_ne_one {β : ℝ} (hβ : β ≠ 1) (γ ε x : ℝ) :
    levelCurveDeriv2 β γ ε x =
      levelConst β γ ε * β * (1 - β) * (1 - x) ^ (β - 2) := by
  simp [levelCurveDeriv2, hβ]

/-- For `γ < β` and every `x < 1`, `levelCurve β γ ε` is differentiable at `x` with derivative
`levelCurveDeriv β γ ε x`. -/
theorem hasDerivAt_levelCurve {β γ : ℝ} (hγβ : γ < β) (ε : ℝ) :
    ∀ x < 1, HasDerivAt (levelCurve β γ ε) (levelCurveDeriv β γ ε x) x := by
  intro x hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 1
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    have hq_pos : 0 < (1 - x) / (1 - γ) := div_pos h1x h1γ
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) / (1 - γ))) (-(1 - x)⁻¹) x := by
      have hdiv := (hsub.div_const (1 - γ)).log hq_pos.ne'
      convert! hdiv using 1
      field_simp [h1x.ne', h1γ.ne']
    have hfull := (hsub.mul ((hlog.sub_const 1).add_const ε)).const_add (1 - γ)
    refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · simp [levelCurve_one]
    · simp only [levelCurveDeriv_one]
      field_simp [h1x.ne']
      ring
  · have hpow := hsub.rpow_const (p := β) (Or.inl h1x.ne')
    have hfull := ((hsub.const_mul (β / (1 - β))).const_add (1 - γ / β)).sub
      (hpow.const_mul (levelConst β γ ε))
    refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp
      rw [levelCurve_ne_one h1]
    · rw [levelCurveDeriv_ne_one h1]
      ring

/-- For `γ < β` and every `x < 1`, `levelCurveDeriv β γ ε` is differentiable at `x` with
derivative `levelCurveDeriv2 β γ ε x`. -/
theorem hasDerivAt_levelCurveDeriv {β γ : ℝ} (hγβ : γ < β) (ε : ℝ) :
    ∀ x < 1, HasDerivAt (levelCurveDeriv β γ ε) (levelCurveDeriv2 β γ ε x) x := by
  intro x hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 1
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    have hq_pos : 0 < (1 - x) / (1 - γ) := div_pos h1x h1γ
    have hfull := ((hsub.div_const (1 - γ)).log hq_pos.ne').const_sub (-ε)
    refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · simp [levelCurveDeriv_one]
    · simp only [levelCurveDeriv2_one]
      field_simp [h1x.ne', h1γ.ne']
  · have hpow := hsub.rpow_const (p := β - 1) (Or.inl h1x.ne')
    have hfull := (hpow.const_mul (levelConst β γ ε * β)).const_add (-(β / (1 - β)))
    refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp
      rw [levelCurveDeriv_ne_one h1]
    · rw [levelCurveDeriv2_ne_one h1]
      have hexp : β - 1 - 1 = β - 2 := by ring
      rw [hexp]
      ring

private lemma iteratedDeriv_two_levelCurve {β γ : ℝ} (hγβ : γ < β) (ε : ℝ)
    {x : ℝ} (hx : x < 1) :
    (deriv^[2] (levelCurve β γ ε)) x = levelCurveDeriv2 β γ ε x := by
  have h1 : ∀ᶠ y in 𝓝 x, deriv (levelCurve β γ ε) y = levelCurveDeriv β γ ε y := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (hasDerivAt_levelCurve hγβ ε y hy).deriv
  change deriv (deriv (levelCurve β γ ε)) x = levelCurveDeriv2 β γ ε x
  rw [Filter.EventuallyEq.deriv_eq h1]
  exact (hasDerivAt_levelCurveDeriv hγβ ε x hx).deriv

private lemma levelCurveDeriv2_pos_of_strict {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) {x : ℝ} (hx : x < 1) :
    0 < levelCurveDeriv2 β γ ε x := by
  have hβ : 0 < β := hγ.trans hγβ
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  by_cases h1 : β = 1
  · subst h1
    simpa only [levelCurveDeriv2_one, inv_pos] using h1x
  · rw [levelCurveDeriv2_ne_one h1]
    have hmul : levelConst β γ ε * β * (1 - β) * (1 - x) ^ (β - 2) =
        ((1 - β) * levelConst β γ ε) * β * (1 - x) ^ (β - 2) := by ring
    rw [hmul]
    refine mul_pos (mul_pos ?_ hβ) (Real.rpow_pos_of_pos h1x _)
    rcases hreg.2 with hβ1 | hlt
    · have h1lt : 1 < β := lt_of_le_of_ne hβ1 (Ne.symm h1)
      have hthr : thresholdEps β γ < 0 := thresholdEps_neg_of_one_lt hγ hγβ h1lt
      have hlc : levelConst β γ ε < 0 := by rw [levelConst_eq_thresholdEps_sub]; linarith [hreg.1]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h1lt) hlc
    · have hβlt : β < 1 := by
        by_contra hge
        have h1lt : 1 < β := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm h1)
        linarith [thresholdEps_neg_of_one_lt hγ hγβ h1lt, hreg.1]
      exact mul_pos (sub_pos.mpr hβlt) (sub_pos.mpr hlt)

/-- When `0 < γ < β` and `1 ≤ β`, `levelCurve β γ ε` is strictly convex on `[0, 1]` for every
`ε ≥ 0`. -/
theorem strictConvexOn_levelCurve_of_one_le {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hβ : 1 ≤ β) (hε : 0 ≤ ε) :
    StrictConvexOn ℝ (Icc 0 1) (levelCurve β γ ε) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) (continuousOn_levelCurve hγ hγβ ε)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [iteratedDeriv_two_levelCurve hγβ ε hx.2]
  exact levelCurveDeriv2_pos_of_strict hγ hγβ ⟨hε, Or.inl hβ⟩ hx.2

/-- When `0 < γ < β` and `0 ≤ ε < thresholdEps β γ`, `levelCurve β γ ε` is strictly convex on
`[0, 1]`. -/
theorem strictConvexOn_levelCurve_of_lt {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hε : 0 ≤ ε) (hlt : ε < thresholdEps β γ) :
    StrictConvexOn ℝ (Icc 0 1) (levelCurve β γ ε) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) (continuousOn_levelCurve hγ hγβ ε)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [iteratedDeriv_two_levelCurve hγβ ε hx.2]
  exact levelCurveDeriv2_pos_of_strict hγ hγβ ⟨hε, Or.inr hlt⟩ hx.2

private lemma strictConvexOn_levelCurve_of_regime {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    StrictConvexOn ℝ (Icc 0 1) (levelCurve β γ ε) := by
  rcases hreg.2 with hβ | hlt
  · exact strictConvexOn_levelCurve_of_one_le hγ hγβ hβ hreg.1
  · exact strictConvexOn_levelCurve_of_lt hγ hγβ hreg.1 hlt

/-- When `β < 1`, at the threshold `ε = thresholdEps β γ` the curve `levelCurve β γ ε` is affine:
`levelCurve β γ (thresholdEps β γ) x = 1 - γ / β + (β / (1 - β)) * (1 - x)`. -/
theorem levelCurve_at_threshold {β γ : ℝ} (hβ : β < 1) :
    ∀ x, levelCurve β γ (thresholdEps β γ) x = 1 - γ / β + (β / (1 - β)) * (1 - x) := by
  intro x
  rw [levelCurve_ne_one hβ.ne, levelConst_eq_thresholdEps_sub, sub_self, zero_mul, sub_zero]

/-- When `β < 1`, at the threshold `ε = thresholdEps β γ` the curve `levelCurve β γ ε` is
convex on `[0, 1]`. -/
theorem convexOn_levelCurve_at_threshold {β γ : ℝ} (hβ : β < 1) :
    ConvexOn ℝ (Icc 0 1) (levelCurve β γ (thresholdEps β γ)) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [levelCurve_at_threshold hβ, smul_eq_mul]
  have ha : a = 1 - b := by linarith
  subst ha
  ring_nf
  exact le_rfl

/-- When `0 < γ < β < 1` and `thresholdEps β γ < ε`, `levelCurve β γ ε` is strictly concave on
`[0, 1]`. -/
theorem strictConcaveOn_levelCurve_of_gt {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hβ : β < 1) (hgt : thresholdEps β γ < ε) :
    StrictConcaveOn ℝ (Icc 0 1) (levelCurve β γ ε) := by
  have hβ0 : 0 < β := hγ.trans hγβ
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) (continuousOn_levelCurve hγ hγβ ε)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [iteratedDeriv_two_levelCurve hγβ ε hx.2, levelCurveDeriv2_ne_one hβ.ne]
  have hlc : levelConst β γ ε < 0 := sub_neg.mpr hgt
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlc hβ0) (sub_pos.mpr hβ))
    (Real.rpow_pos_of_pos h1x _)

private lemma not_convexOn_of_strictConcaveOn_Icc {f : ℝ → ℝ}
    (hc : ConvexOn ℝ (Icc 0 1) f) (hsc : StrictConcaveOn ℝ (Icc 0 1) f) : False := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hle := hc.2 h0 h1 hhalf.le hhalf.le hsum
  have hlt := hsc.2 h0 h1 zero_ne_one hhalf hhalf hsum
  linarith

/-- For `0 < γ < β` and `ε ≥ 0`, `levelCurve β γ ε` is strictly convex on `[0, 1]` if and only
if `1 ≤ β` or `ε < thresholdEps β γ`. -/
theorem strictConvexOn_levelCurve_iff {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (hε : 0 ≤ ε) :
    StrictConvexOn ℝ (Icc 0 1) (levelCurve β γ ε) ↔ 1 ≤ β ∨ ε < thresholdEps β γ := by
  refine ⟨fun hsc ↦ ?_, fun h ↦ strictConvexOn_levelCurve_of_regime hγ hγβ ⟨hε, h⟩⟩
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot.2 with heq | hgt
  · subst heq
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hlt := hsc.2 h0 h1 zero_ne_one hhalf hhalf hsum
    simp only [levelCurve_at_threshold hnot.1, smul_eq_mul] at hlt
    linarith
  · exact not_convexOn_of_strictConcaveOn_Icc hsc.convexOn
      (strictConcaveOn_levelCurve_of_gt hγ hγβ hnot.1 hgt)

/-- For `0 < γ < β` and `ε ≥ 0`, `levelCurve β γ ε` is convex on `[0, 1]` if and only if
`1 ≤ β` or `ε ≤ thresholdEps β γ`. -/
theorem convexOn_levelCurve_iff {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (hε : 0 ≤ ε) :
    ConvexOn ℝ (Icc 0 1) (levelCurve β γ ε) ↔ 1 ≤ β ∨ ε ≤ thresholdEps β γ := by
  refine ⟨fun hc ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    exact not_convexOn_of_strictConcaveOn_Icc hc
      (strictConcaveOn_levelCurve_of_gt hγ hγβ hnot.1 hnot.2)
  · rcases h with hβ | hle
    · exact (strictConvexOn_levelCurve_of_one_le hγ hγβ hβ hε).convexOn
    · rcases lt_or_eq_of_le hle with hlt | rfl
      · exact (strictConvexOn_levelCurve_of_regime hγ hγβ ⟨hε, Or.inr hlt⟩).convexOn
      · by_cases hβ : β < 1
        · exact convexOn_levelCurve_at_threshold hβ
        · exact (strictConvexOn_levelCurve_of_one_le hγ hγβ (not_lt.mp hβ) hε).convexOn

/-- In the strictly convex regime (`0 < γ < β`), `levelCurve β γ ε` is strictly convex on
`[0, 1]`. -/
theorem strictConvexOn_levelCurve {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    StrictConvexOn ℝ (Icc 0 1) (levelCurve β γ ε) :=
  (strictConvexOn_levelCurve_iff hγ hγβ hreg.1).mpr hreg.2

/-- Throughout the convex regime (`0 < γ < β`), `levelCurve β γ ε` is convex on `[0, 1]`. -/
theorem convexOn_levelCurve {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsConvexRegime β γ ε) :
    ConvexOn ℝ (Icc 0 1) (levelCurve β γ ε) :=
  (convexOn_levelCurve_iff hγ hγβ hreg.1).mpr hreg.2

end DerivativesAndConvexity

/-! ## 4. Critical Points, Minimality, and Monotonicity -/

section CriticalPoints

private lemma one_sub_mul_levelConst_eq {β : ℝ} (hβ : β ≠ 1) (γ ε : ℝ) :
    (1 - β) * levelConst β γ ε = (1 - γ / β) ^ (1 - β) - (1 - β) * ε := by
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [levelConst_def]
  field_simp [h1b]

private lemma one_sub_mul_levelConst_pos {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hβ : β ≠ 1) (hreg : IsStrictConvexRegime β γ ε) :
    0 < (1 - β) * levelConst β γ ε := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
  rcases hreg.2 with hβ1 | hlt
  · have h1lt : 1 < β := lt_of_le_of_ne hβ1 (Ne.symm hβ)
    rw [one_sub_mul_levelConst_eq hβ]
    have hnonneg : 0 ≤ -(1 - β) * ε := mul_nonneg (by linarith) hreg.1
    linarith [Real.rpow_pos_of_pos hpos (1 - β)]
  · have hβlt : β < 1 := by
      by_contra hge
      have h1lt : 1 < β := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hβ)
      linarith [thresholdEps_neg_of_one_lt hγ hγβ h1lt, hreg.1]
    rw [levelConst_eq_thresholdEps_sub]
    exact mul_pos (sub_pos.mpr hβlt) (sub_pos.mpr hlt)

private lemma rpow_one_sub_inv {a r : ℝ} (ha : 0 < a) (hr : r ≠ 0) :
    (a ^ r) ^ (1 / r) = a := by
  rw [← Real.rpow_mul ha.le, mul_one_div_cancel hr, Real.rpow_one]

/-- At `ε = 0`, `critX β γ 0 = γ / β` for `0 < γ < β`. -/
theorem critX_zero {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    critX β γ 0 = γ / β := by
  have hβ : 0 < β := hγ.trans hγβ
  by_cases h1 : β = 1
  · subst h1
    simp
  · have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ).mpr hγβ)
    have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [critX_ne_one h1, one_sub_mul_levelConst_eq h1, mul_zero, sub_zero,
      rpow_one_sub_inv hpos h1b]
    ring

/-- At `ε = 0`, `critY β γ 0 = 0` for `0 < γ < β`. -/
theorem critY_zero {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    critY β γ 0 = 0 := by
  rw [critY_def, critX_zero hγ hγβ, sub_self]

/-- When `β < 1`, at the threshold `ε = thresholdEps β γ` we have `critX β γ ε = 1`. -/
theorem critX_at_threshold {β γ : ℝ} (hβ : β < 1) :
    critX β γ (thresholdEps β γ) = 1 := by
  have hexp : 1 / (1 - β) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr (Ne.symm hβ.ne))
  rw [critX_ne_one hβ.ne, levelConst_eq_thresholdEps_sub, sub_self, mul_zero,
    Real.zero_rpow hexp, sub_zero]

/-- When `β < 1`, at the threshold `ε = thresholdEps β γ` we have `critY β γ ε = 1 - γ / β`. -/
theorem critY_at_threshold {β γ : ℝ} (hβ : β < 1) :
    critY β γ (thresholdEps β γ) = 1 - γ / β := by
  rw [critY_def, critX_at_threshold hβ]

/-- In the strictly convex regime (`0 < γ < β`), `critX β γ ε` lies in `[γ / β, 1)`. -/
theorem critX_mem_Ico {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    critX β γ ε ∈ Ico (γ / β) 1 := by
  have hβ0 : 0 < β := hγ.trans hγβ
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    have hexp_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hreg.1)
    simp only [critX_one, div_one, mem_Ico]
    exact ⟨by linarith [mul_le_of_le_one_right h1γ.le hexp_le],
      by linarith [mul_pos h1γ (Real.exp_pos (-ε))]⟩
  · have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
    have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hu_pos : 0 < (1 - β) * levelConst β γ ε :=
      one_sub_mul_levelConst_pos hγ hγβ h1 hreg
    have hpow_pos : 0 < ((1 - β) * levelConst β γ ε) ^ (1 / (1 - β)) :=
      Real.rpow_pos_of_pos hu_pos _
    have hpow_le : ((1 - β) * levelConst β γ ε) ^ (1 / (1 - β)) ≤ 1 - γ / β := by
      have ha_pos : 0 < (1 - γ / β) ^ (1 - β) := Real.rpow_pos_of_pos hpos (1 - β)
      rw [← rpow_one_sub_inv hpos h1b]
      rcases lt_or_gt_of_ne h1 with hβlt | h1lt
      · have hu_le : (1 - β) * levelConst β γ ε ≤ (1 - γ / β) ^ (1 - β) := by
          rw [one_sub_mul_levelConst_eq h1]
          linarith [mul_nonneg (sub_pos.mpr hβlt).le hreg.1]
        exact Real.rpow_le_rpow hu_pos.le hu_le (one_div_pos.mpr (sub_pos.mpr hβlt)).le
      · have ha_le : (1 - γ / β) ^ (1 - β) ≤ (1 - β) * levelConst β γ ε := by
          rw [one_sub_mul_levelConst_eq h1]
          linarith [mul_nonneg (by linarith : 0 ≤ -(1 - β)) hreg.1]
        exact Real.rpow_le_rpow_of_nonpos ha_pos ha_le (one_div_neg.mpr (sub_neg.mpr h1lt)).le
    rw [critX_ne_one h1, mem_Ico]
    exact ⟨by linarith, by linarith⟩

/-- When `ε > 0` in the strictly convex regime (`0 < γ < β`), `γ / β < critX β γ ε`. -/
theorem critX_gt_of_pos {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) (hε : 0 < ε) :
    γ / β < critX β γ ε := by
  have hβ0 : 0 < β := hγ.trans hγβ
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    have hexp_lt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
    simp only [critX_one, div_one]
    linarith [mul_lt_of_lt_one_right h1γ hexp_lt]
  · have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
    have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hu_pos : 0 < (1 - β) * levelConst β γ ε :=
      one_sub_mul_levelConst_pos hγ hγβ h1 hreg
    have hpow_lt : ((1 - β) * levelConst β γ ε) ^ (1 / (1 - β)) < 1 - γ / β := by
      have ha_pos : 0 < (1 - γ / β) ^ (1 - β) := Real.rpow_pos_of_pos hpos (1 - β)
      rw [← rpow_one_sub_inv hpos h1b]
      rcases lt_or_gt_of_ne h1 with hβlt | h1lt
      · have hu_lt : (1 - β) * levelConst β γ ε < (1 - γ / β) ^ (1 - β) := by
          rw [one_sub_mul_levelConst_eq h1]
          linarith [mul_pos (sub_pos.mpr hβlt) hε]
        exact Real.rpow_lt_rpow hu_pos.le hu_lt (one_div_pos.mpr (sub_pos.mpr hβlt))
      · have ha_lt : (1 - γ / β) ^ (1 - β) < (1 - β) * levelConst β γ ε := by
          rw [one_sub_mul_levelConst_eq h1]
          linarith [mul_pos (by linarith : 0 < -(1 - β)) hε]
        exact Real.rpow_lt_rpow_of_neg ha_pos ha_lt (one_div_neg.mpr (sub_neg.mpr h1lt))
    rw [critX_ne_one h1]
    linarith

/-- Throughout the convex regime (`0 < γ < β`), `(critX β γ ε, critY β γ ε)` belongs to the
physical state domain `stateSet`. -/
theorem crit_mem_stateSet {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsConvexRegime β γ ε) :
    (critX β γ ε, critY β γ ε) ∈ stateSet := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hgb_nonneg : 0 ≤ γ / β := (div_pos hγ hβ0).le
  have hbounds : γ / β ≤ critX β γ ε ∧ critX β γ ε ≤ 1 := by
    rcases hreg.2 with hβ1 | hle
    · have hico := critX_mem_Ico hγ hγβ ⟨hreg.1, Or.inl hβ1⟩
      exact ⟨hico.1, hico.2.le⟩
    · rcases lt_or_eq_of_le hle with hlt | rfl
      · have hico := critX_mem_Ico hγ hγβ ⟨hreg.1, Or.inr hlt⟩
        exact ⟨hico.1, hico.2.le⟩
      · by_cases hβ1 : β < 1
        · rw [critX_at_threshold hβ1]
          exact ⟨(div_le_one hβ0).mpr hγβ.le, le_rfl⟩
        · have hico := critX_mem_Ico hγ hγβ ⟨hreg.1, Or.inl (not_lt.mp hβ1)⟩
          exact ⟨hico.1, hico.2.le⟩
  rw [mem_stateSet_iff, critY_def]
  exact ⟨sub_nonneg.mpr hbounds.1, sub_le_self _ hgb_nonneg, hbounds.2⟩

private lemma levelCurve_critX_of_ne_one_strict {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (h1 : β ≠ 1) (hstrict : IsStrictConvexRegime β γ ε) :
    levelCurve β γ ε (critX β γ ε) = critY β γ ε := by
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hu_pos : 0 < (1 - β) * levelConst β γ ε :=
    one_sub_mul_levelConst_pos hγ hγβ h1 hstrict
  set u := (1 - β) * levelConst β γ ε
  have h1x : 1 - critX β γ ε = u ^ (1 / (1 - β)) := by rw [critX_ne_one h1]; ring
  have hpow : (u ^ (1 / (1 - β))) ^ β = u ^ (β / (1 - β)) := by
    rw [← Real.rpow_mul hu_pos.le, one_div_mul_eq_div]
  have hmul : u * u ^ (β / (1 - β)) = u ^ (1 / (1 - β)) := by
    have hexp : (1 : ℝ) + β / (1 - β) = 1 / (1 - β) := by field_simp [h1b]; ring
    nth_rw 1 [← Real.rpow_one u]
    rw [← Real.rpow_add hu_pos 1 (β / (1 - β)), hexp]
  have hlc : levelConst β γ ε = u / (1 - β) := by dsimp [u]; field_simp [h1b]
  have hdiv : (u / (1 - β)) * u ^ (β / (1 - β)) = u ^ (1 / (1 - β)) / (1 - β) := by
    rw [div_mul_eq_mul_div, hmul]
  rw [levelCurve_ne_one h1, h1x, hpow, hlc, hdiv, critY_def, critX_ne_one h1]
  field_simp [h1b]
  ring

/-- Throughout the convex regime (`0 < γ < β`), `levelCurve β γ ε (critX β γ ε) = critY β γ ε`. -/
theorem levelCurve_critX {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsConvexRegime β γ ε) :
    levelCurve β γ ε (critX β γ ε) = critY β γ ε := by
  have hβ0 : 0 < β := hγ.trans hγβ
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγβ).ne'
    simp only [levelCurve_one, critX_one, critY_one]
    have hsub : 1 - (1 - (1 - γ) * Real.exp (-ε)) = (1 - γ) * Real.exp (-ε) := by ring
    rw [hsub, mul_div_cancel_left₀ _ h1γ, Real.log_exp]
    ring
  · rcases hreg.2 with hβ1 | hle
    · exact levelCurve_critX_of_ne_one_strict hγ hγβ h1 ⟨hreg.1, Or.inl hβ1⟩
    · rcases lt_or_eq_of_le hle with hlt | rfl
      · exact levelCurve_critX_of_ne_one_strict hγ hγβ h1 ⟨hreg.1, Or.inr hlt⟩
      · rcases lt_or_gt_of_ne h1 with hβlt | h1lt
        · rw [critX_at_threshold hβlt, critY_at_threshold hβlt]
          exact levelCurve_at_one hβ0 (thresholdEps β γ)
        · exact levelCurve_critX_of_ne_one_strict hγ hγβ h1 ⟨hreg.1, Or.inl h1lt.le⟩

/-- In the strictly convex regime (`0 < γ < β`), `levelCurveDeriv β γ ε (critX β γ ε) = 0`. -/
theorem levelCurveDeriv_critX {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    levelCurveDeriv β γ ε (critX β γ ε) = 0 := by
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγβ).ne'
    simp only [levelCurveDeriv_one, critX_one]
    have hsub : 1 - (1 - (1 - γ) * Real.exp (-ε)) = (1 - γ) * Real.exp (-ε) := by ring
    rw [hsub, mul_div_cancel_left₀ _ h1γ, Real.log_exp]
    ring
  · have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hu_pos : 0 < (1 - β) * levelConst β γ ε :=
      one_sub_mul_levelConst_pos hγ hγβ h1 hreg
    set u := (1 - β) * levelConst β γ ε
    have h1x : 1 - critX β γ ε = u ^ (1 / (1 - β)) := by rw [critX_ne_one h1]; ring
    have hpow : (u ^ (1 / (1 - β))) ^ (β - 1) = u⁻¹ := by
      have hexp : (1 / (1 - β)) * (β - 1) = -1 := by field_simp [h1b]; ring
      rw [← Real.rpow_mul hu_pos.le, hexp, Real.rpow_neg_one]
    have hlc : levelConst β γ ε = u / (1 - β) := by dsimp [u]; field_simp [h1b]
    rw [levelCurveDeriv_ne_one h1, h1x, hpow, hlc]
    field_simp [h1b, hu_pos.ne']
    ring

/-- In the strictly convex regime (`0 < γ < β`), `levelCurve β γ ε` has derivative `0` at
`critX β γ ε`. -/
theorem hasDerivAt_levelCurve_critX {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    HasDerivAt (levelCurve β γ ε) 0 (critX β γ ε) := by
  have hx : critX β γ ε < 1 := (critX_mem_Ico hγ hγβ hreg).2
  simpa [levelCurveDeriv_critX hγ hγβ hreg] using
    hasDerivAt_levelCurve hγβ ε (critX β γ ε) hx

/-- Uniqueness of the stationary point of `levelCurve β γ ε` on `(-∞, 1)` in the strictly convex
regime (`0 < γ < β`). -/
theorem unique_stationary_levelCurve {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) {x : ℝ} (hx : x < 1)
    (hd : HasDerivAt (levelCurve β γ ε) 0 x) :
    x = critX β γ ε := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hderiv : levelCurveDeriv β γ ε x = 0 :=
    (hasDerivAt_levelCurve hγβ ε x hx).unique hd
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    simp only [levelCurveDeriv_one] at hderiv
    have hlog : Real.log ((1 - x) / (1 - γ)) = Real.log (Real.exp (-ε)) := by
      rw [Real.log_exp]
      linarith
    have hquot : (1 - x) / (1 - γ) = Real.exp (-ε) :=
      Real.log_injOn_pos (div_pos h1x h1γ) (Real.exp_pos (-ε)) hlog
    have h1x_eq := (div_eq_iff h1γ.ne').mp hquot
    rw [critX_one]
    linarith
  · have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hu_pos : 0 < (1 - β) * levelConst β γ ε :=
      one_sub_mul_levelConst_pos hγ hγβ h1 hreg
    set u := (1 - β) * levelConst β γ ε
    rw [levelCurveDeriv_ne_one h1] at hderiv
    have hlc : levelConst β γ ε = u / (1 - β) := by dsimp [u]; field_simp [h1b]
    rw [hlc] at hderiv
    have hpow_eq : (1 - x) ^ (β - 1) = u⁻¹ := by
      have heq : (u / (1 - β)) * β * (1 - x) ^ (β - 1) = β / (1 - β) := by linarith
      have hmul : (β / (1 - β)) * (u * (1 - x) ^ (β - 1)) = (β / (1 - β)) * 1 := by
        linear_combination heq
      have hux : u * (1 - x) ^ (β - 1) = 1 :=
        mul_left_cancel₀ (div_ne_zero hβ0.ne' h1b) hmul
      exact eq_inv_of_mul_eq_one_right hux
    have h1x_eq : 1 - x = u ^ (1 / (1 - β)) := by
      have hbm1 : β - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hlhs : ((1 - x) ^ (β - 1)) ^ (1 / (β - 1)) = 1 - x := rpow_one_sub_inv h1x hbm1
      have hrhs : (u⁻¹) ^ (1 / (β - 1)) = u ^ (1 / (1 - β)) := by
        have hexp : -(1 / (β - 1)) = 1 / (1 - β) := by field_simp [h1b, hbm1]; ring
        rw [← Real.rpow_neg_one u, ← Real.rpow_mul hu_pos.le, neg_one_mul, hexp]
      rw [← hlhs, hpow_eq, hrhs]
    rw [critX_ne_one h1]
    linarith

/-- In the strictly convex regime (`0 < γ < β`), `critX β γ ε` is the strict global minimizer of
`levelCurve β γ ε` on `[0, 1]`. -/
theorem isStrictMinOn_levelCurve_critX {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    ∀ x ∈ Icc 0 1, x ≠ critX β γ ε →
      levelCurve β γ ε (critX β γ ε) < levelCurve β γ ε x := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hconv := strictConvexOn_levelCurve_of_regime hγ hγβ hreg
  have hx₀ := critX_mem_Ico hγ hγβ hreg
  have hx₀_icc : critX β γ ε ∈ Icc 0 1 := ⟨(div_pos hγ hβ0).le.trans hx₀.1, hx₀.2.le⟩
  have hd₀ := hasDerivAt_levelCurve_critX hγ hγβ hreg
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hslope := hconv.slope_lt_of_hasDerivAt hx hx₀_icc hlt hd₀
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul, sub_lt_zero] at hslope
    exact hslope
  · have hslope := hconv.lt_slope_of_hasDerivAt hx₀_icc hx hgt hd₀
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul, sub_pos] at hslope
    exact hslope

/-- In the strictly convex regime (`0 < γ < β`), `critX β γ ε` minimizes `levelCurve β γ ε` on
`[0, 1]`. -/
theorem isMinOn_levelCurve_critX {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    IsMinOn (levelCurve β γ ε) (Icc 0 1) (critX β γ ε) := by
  intro x hx
  rcases eq_or_ne x (critX β γ ε) with rfl | hne
  · exact le_rfl
  · exact (isStrictMinOn_levelCurve_critX hγ hγβ hreg x hx hne).le

/-- When `0 < γ < β < 1`, at the threshold `ε = thresholdEps β γ` the right endpoint `1` is the
strict global minimizer of `levelCurve β γ ε` on `[0, 1]`. -/
theorem isStrictMinOn_levelCurve_at_threshold {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hβ : β < 1) :
    ∀ x ∈ Icc 0 1, x ≠ 1 →
      levelCurve β γ (thresholdEps β γ) 1 < levelCurve β γ (thresholdEps β γ) x := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hcoef : 0 < β / (1 - β) := div_pos hβ0 (sub_pos.mpr hβ)
  intro x hx hne
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 hne
  rw [levelCurve_at_threshold hβ 1, levelCurve_at_threshold hβ x]
  linarith [mul_pos hcoef (sub_pos.mpr hx1)]

/-- When `0 < γ < β < 1`, at the threshold `ε = thresholdEps β γ` the right endpoint `1` minimizes
`levelCurve β γ ε` on `[0, 1]`. -/
theorem isMinOn_levelCurve_at_threshold {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hβ : β < 1) :
    IsMinOn (levelCurve β γ (thresholdEps β γ)) (Icc 0 1) 1 := by
  intro x hx
  rcases eq_or_ne x 1 with rfl | hne
  · exact le_rfl
  · exact (isStrictMinOn_levelCurve_at_threshold hγ hγβ hβ x hx hne).le

/-- When `β < 1`, at the threshold `ε = thresholdEps β γ` the derivative
`levelCurveDeriv β γ (thresholdEps β γ) x` equals the negative constant `-(β / (1 - β))`
everywhere, so no stationary point exists. -/
theorem levelCurveDeriv_at_threshold {β γ : ℝ} (hβ : β < 1) :
    ∀ x, levelCurveDeriv β γ (thresholdEps β γ) x = -(β / (1 - β)) := by
  intro x
  rw [levelCurveDeriv_ne_one hβ.ne, levelConst_eq_thresholdEps_sub, sub_self, zero_mul, zero_mul,
    add_zero]

/-- When `0 < γ < β < 1`, at the threshold `ε = thresholdEps β γ` the curve `levelCurve β γ ε`
has no stationary point on `(-∞, 1)`. -/
theorem not_exists_hasDerivAt_zero_at_threshold {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hβ : β < 1) :
    ¬ ∃ x < 1, HasDerivAt (levelCurve β γ (thresholdEps β γ)) 0 x := by
  rintro ⟨x, hx, hd⟩
  have hβ0 : 0 < β := hγ.trans hγβ
  have hderiv := (hasDerivAt_levelCurve hγβ (thresholdEps β γ) x hx).unique hd
  rw [levelCurveDeriv_at_threshold hβ x] at hderiv
  have hpos : 0 < β / (1 - β) := div_pos hβ0 (sub_pos.mpr hβ)
  linarith

/-- Concrete witness on `(β, γ) = (1 / 2, 1 / 4)` at `ε = thresholdEps (1 / 2) (1 / 4)` showing
that `levelCurve β γ ε` can be convex on `[0, 1]` with `ε > 0` while admitting no stationary
point. -/
theorem exists_convex_levelCurve_no_stationary :
    ∃ β γ ε : ℝ, 0 < γ ∧ γ < β ∧ 0 < ε ∧
      IsConvexRegime β γ ε ∧
      ConvexOn ℝ (Icc 0 1) (levelCurve β γ ε) ∧
      ¬ ∃ x < 1, HasDerivAt (levelCurve β γ ε) 0 x := by
  refine ⟨1 / 2, 1 / 4, thresholdEps (1 / 2) (1 / 4), by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact thresholdEps_pos (by norm_num) (by norm_num) (by norm_num)
  · exact ⟨(thresholdEps_pos (by norm_num) (by norm_num) (by norm_num)).le, Or.inr le_rfl⟩
  · exact convexOn_levelCurve_at_threshold (by norm_num)
  · exact not_exists_hasDerivAt_zero_at_threshold (by norm_num) (by norm_num) (by norm_num)

private lemma levelCurveDeriv_strictMonoOn_Iio {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (ε : ℝ)
    (hreg : IsStrictConvexRegime β γ ε) :
    StrictMonoOn (levelCurveDeriv β γ ε) (Iio 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iio 1)
    (f' := levelCurveDeriv2 β γ ε) ?_ ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_levelCurveDeriv hγβ ε x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Iio] at hx
    exact (hasDerivAt_levelCurveDeriv hγβ ε x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Iio] at hx
    exact levelCurveDeriv2_pos_of_strict hγ hγβ hreg hx

/-- In the strictly convex regime (`0 < γ < β`), `levelCurve β γ ε` is strictly decreasing on
`[0, critX β γ ε]`. -/
theorem strictAntiOn_levelCurve_left {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    StrictAntiOn (levelCurve β γ ε) (Icc 0 (critX β γ ε)) := by
  have hconv := strictConvexOn_levelCurve_of_regime hγ hγβ hreg
  have hx₀ := critX_mem_Ico hγ hγβ hreg
  have hsub : Icc 0 (critX β γ ε) ⊆ Icc 0 1 := Icc_subset_Icc_right hx₀.2.le
  have hmono := levelCurveDeriv_strictMonoOn_Iio hγ hγβ ε hreg
  intro a ha b hb hab
  have hb1 : b < 1 := hb.2.trans_lt hx₀.2
  have hdb := hasDerivAt_levelCurve hγβ ε b hb1
  have hslope := hconv.slope_lt_of_hasDerivAt (hsub ha) (hsub hb) hab hdb
  have hderiv_le : levelCurveDeriv β γ ε b ≤ 0 := by
    rcases eq_or_lt_of_le hb.2 with rfl | hlt
    · exact (levelCurveDeriv_critX hγ hγβ hreg).le
    · exact ((hmono hb1 hx₀.2 hlt).trans_eq (levelCurveDeriv_critX hγ hγβ hreg)).le
  have hneg : slope (levelCurve β γ ε) a b < 0 := hslope.trans_le hderiv_le
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hab), zero_mul, sub_lt_zero] at hneg
  exact hneg

/-- In the strictly convex regime (`0 < γ < β`), `levelCurve β γ ε` is strictly increasing on
`[critX β γ ε, 1]`. -/
theorem strictMonoOn_levelCurve_right {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    StrictMonoOn (levelCurve β γ ε) (Icc (critX β γ ε) 1) := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hconv := strictConvexOn_levelCurve_of_regime hγ hγβ hreg
  have hx₀ := critX_mem_Ico hγ hγβ hreg
  have hsub : Icc (critX β γ ε) 1 ⊆ Icc 0 1 :=
    Icc_subset_Icc_left ((div_pos hγ hβ0).le.trans hx₀.1)
  have hmono := levelCurveDeriv_strictMonoOn_Iio hγ hγβ ε hreg
  intro a ha b hb hab
  have ha1 : a < 1 := hab.trans_le hb.2
  have hda := hasDerivAt_levelCurve hγβ ε a ha1
  have hslope := hconv.lt_slope_of_hasDerivAt (hsub ha) (hsub hb) hab hda
  have hderiv_ge : 0 ≤ levelCurveDeriv β γ ε a := by
    rcases eq_or_lt_of_le ha.1 with rfl | hgt
    · exact (levelCurveDeriv_critX hγ hγβ hreg).ge
    · exact ((levelCurveDeriv_critX hγ hγβ hreg).symm.trans_lt (hmono hx₀.2 ha1 hgt)).le
  have hpos : 0 < slope (levelCurve β γ ε) a b := hderiv_ge.trans_lt hslope
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hab), zero_mul, sub_pos] at hpos
  exact hpos

/-- In the strictly convex regime (`0 < γ < β`), `critX β γ` is differentiable at `ε` with
strictly positive derivative. -/
theorem hasDerivAt_critX_pos {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    HasDerivAt (critX β γ)
      (if β = 1 then (1 - γ) * Real.exp (-ε)
       else ((1 - β) * levelConst β γ ε) ^ (β / (1 - β))) ε ∧
      0 < (if β = 1 then (1 - γ) * Real.exp (-ε)
           else ((1 - β) * levelConst β γ ε) ^ (β / (1 - β))) := by
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    simp only [↓reduceIte]
    refine ⟨?_, mul_pos h1γ (Real.exp_pos (-ε))⟩
    have hexp : HasDerivAt (fun e : ℝ ↦ Real.exp (-e)) (-Real.exp (-ε)) ε := by
      simpa using (hasDerivAt_id' ε).neg.exp
    have hfull := (hexp.const_mul (1 - γ)).const_sub 1
    refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun e ↦ ?_) |>.congr_deriv ?_
    · simp [critX_one]
    · ring
  · have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hu_pos : 0 < (1 - β) * levelConst β γ ε :=
      one_sub_mul_levelConst_pos hγ hγβ h1 hreg
    simp only [h1, ↓reduceIte]
    refine ⟨?_, Real.rpow_pos_of_pos hu_pos _⟩
    let u : ℝ → ℝ := fun e ↦ (1 - γ / β) ^ (1 - β) - (1 - β) * e
    have hu_deriv : HasDerivAt u (-(1 - β)) ε := by
      simpa using ((hasDerivAt_id' ε).const_mul (1 - β)).const_sub ((1 - γ / β) ^ (1 - β))
    have hu_val : u ε = (1 - β) * levelConst β γ ε :=
      (one_sub_mul_levelConst_eq h1 γ ε).symm
    have hpow :=
      (hu_deriv.rpow_const (p := 1 / (1 - β)) (Or.inl (hu_val ▸ hu_pos.ne'))).const_sub 1
    refine hpow.congr_of_eventuallyEq (Eventually.of_forall fun e ↦ ?_) |>.congr_deriv ?_
    · dsimp [u]
      rw [critX_ne_one h1, one_sub_mul_levelConst_eq h1]
    · rw [hu_val]
      have hexp : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp [h1b]; ring
      rw [hexp]
      field_simp [h1b]

/-- In the strictly convex regime (`0 < γ < β`), `critY β γ` is differentiable at `ε` with
strictly positive derivative. -/
theorem hasDerivAt_critY_pos {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    HasDerivAt (critY β γ)
      (if β = 1 then (1 - γ) * Real.exp (-ε)
       else ((1 - β) * levelConst β γ ε) ^ (β / (1 - β))) ε ∧
      0 < (if β = 1 then (1 - γ) * Real.exp (-ε)
           else ((1 - β) * levelConst β γ ε) ^ (β / (1 - β))) := by
  obtain ⟨hd, hpos⟩ := hasDerivAt_critX_pos hγ hγβ hreg
  exact ⟨(hd.sub_const (γ / β)).congr_of_eventuallyEq
    (Eventually.of_forall fun e ↦ (critY_def β γ e).symm), hpos⟩

private lemma continuousOn_critX_convexRegime {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ContinuousOn (critX β γ) {ε | IsConvexRegime β γ ε} := by
  by_cases h1 : β = 1
  · subst h1
    have hcont : Continuous (critX 1 γ) :=
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp continuous_id.neg))).congr fun e ↦ (critX_one γ e).symm
    exact hcont.continuousOn
  · rcases lt_or_gt_of_ne h1 with hβlt | h1lt
    · have hcont : Continuous (critX β γ) := by
        have h : Continuous (fun e : ℝ ↦
            1 - ((1 - γ / β) ^ (1 - β) - (1 - β) * e) ^ (1 / (1 - β))) :=
          continuous_const.sub
            ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
              fun _ ↦ Or.inr (one_div_pos.mpr (sub_pos.mpr hβlt)).le)
        refine h.congr fun e ↦ ?_
        rw [critX_ne_one h1, one_sub_mul_levelConst_eq h1]
      exact hcont.continuousOn
    · intro ε hε
      exact (hasDerivAt_critX_pos hγ hγβ ⟨hε.1, Or.inl h1lt.le⟩).1.continuousAt.continuousWithinAt

private lemma convex_isConvexRegime (β γ : ℝ) :
    Convex ℝ {ε | IsConvexRegime β γ ε} := by
  by_cases h1 : 1 ≤ β
  · have heq : {ε | IsConvexRegime β γ ε} = Ici 0 := by ext ε; simp [h1]
    rw [heq]
    exact convex_Ici 0
  · have heq : {ε | IsConvexRegime β γ ε} = Icc 0 (thresholdEps β γ) := by
      ext ε; simp [h1, mem_Icc]
    rw [heq]
    exact convex_Icc 0 (thresholdEps β γ)

private lemma isStrictConvexRegime_of_mem_interior {β γ ε : ℝ}
    (hε : ε ∈ interior {e | IsConvexRegime β γ e}) :
    IsStrictConvexRegime β γ ε := by
  by_cases h1 : 1 ≤ β
  · exact ⟨(interior_subset hε).1, Or.inl h1⟩
  · have heq : {e | IsConvexRegime β γ e} = Icc 0 (thresholdEps β γ) := by
      ext e; simp [h1, mem_Icc]
    rw [heq, interior_Icc] at hε
    exact ⟨hε.1.le, Or.inr hε.2⟩

/-- For `0 < γ < β`, `critX β γ` is strictly increasing on `{ε | IsConvexRegime β γ ε}`. -/
theorem strictMonoOn_critX {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    StrictMonoOn (critX β γ) {ε | IsConvexRegime β γ ε} := by
  let f' : ℝ → ℝ := fun ε ↦
    if β = 1 then (1 - γ) * Real.exp (-ε)
    else ((1 - β) * levelConst β γ ε) ^ (β / (1 - β))
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_isConvexRegime β γ)
    (continuousOn_critX_convexRegime hγ hγβ) (f' := f') ?_ ?_
  · intro ε hε
    exact (hasDerivAt_critX_pos hγ hγβ (isStrictConvexRegime_of_mem_interior hε)).1.hasDerivWithinAt
  · intro ε hε
    exact (hasDerivAt_critX_pos hγ hγβ (isStrictConvexRegime_of_mem_interior hε)).2

/-- For `0 < γ < β`, `critY β γ` is strictly increasing on `{ε | IsConvexRegime β γ ε}`. -/
theorem strictMonoOn_critY {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    StrictMonoOn (critY β γ) {ε | IsConvexRegime β γ ε} := by
  intro a ha b hb hab
  rw [critY_def, critY_def]
  exact sub_lt_sub_right (strictMonoOn_critX hγ hγβ ha hb hab) _

end CriticalPoints

/-! ## 5. Linear Upper Bound on `critY` -/

section CritYBound

private lemma critY_deriv_le {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    (if β = 1 then (1 - γ) * Real.exp (-ε)
     else ((1 - β) * levelConst β γ ε) ^ (β / (1 - β))) ≤ (1 - γ / β) ^ β := by
  have hβ0 : 0 < β := hγ.trans hγβ
  by_cases h1 : β = 1
  · subst h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγβ
    have hexp_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hreg.1)
    simp only [↓reduceIte, div_one, Real.rpow_one]
    exact mul_le_of_le_one_right h1γ.le hexp_le
  · have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
    have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hu_pos : 0 < (1 - β) * levelConst β γ ε :=
      one_sub_mul_levelConst_pos hγ hγβ h1 hreg
    have ha_pos : 0 < (1 - γ / β) ^ (1 - β) := Real.rpow_pos_of_pos hpos (1 - β)
    have ha_eq : ((1 - γ / β) ^ (1 - β)) ^ (β / (1 - β)) = (1 - γ / β) ^ β := by
      have hexp : (1 - β) * (β / (1 - β)) = β := by field_simp [h1b]
      rw [← Real.rpow_mul hpos.le, hexp]
    simp only [h1, ↓reduceIte]
    rw [← ha_eq]
    rcases lt_or_gt_of_ne h1 with hβlt | h1lt
    · have hu_le : (1 - β) * levelConst β γ ε ≤ (1 - γ / β) ^ (1 - β) := by
        rw [one_sub_mul_levelConst_eq h1]
        linarith [mul_nonneg (sub_pos.mpr hβlt).le hreg.1]
      exact Real.rpow_le_rpow hu_pos.le hu_le (div_pos hβ0 (sub_pos.mpr hβlt)).le
    · have ha_le : (1 - γ / β) ^ (1 - β) ≤ (1 - β) * levelConst β γ ε := by
        rw [one_sub_mul_levelConst_eq h1]
        linarith [mul_nonneg (by linarith : 0 ≤ -(1 - β)) hreg.1]
      exact Real.rpow_le_rpow_of_nonpos ha_pos ha_le
        (div_neg_of_pos_of_neg hβ0 (sub_neg.mpr h1lt)).le

/-- Throughout the convex regime (`0 < γ < β`), `critY β γ ε ≤ (1 - γ / β) ^ β * ε`. -/
theorem critY_le_pow_mul {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsConvexRegime β γ ε) :
    critY β γ ε ≤ (1 - γ / β) ^ β * ε := by
  have hsub : Icc 0 ε ⊆ {e | IsConvexRegime β γ e} := fun e he ↦
    ⟨he.1, hreg.2.imp id fun hle ↦ he.2.trans hle⟩
  have hcont : ContinuousOn (critY β γ) (Icc 0 ε) :=
    ((continuousOn_critX_convexRegime hγ hγβ).mono hsub).sub continuousOn_const
  let f' : ℝ → ℝ := fun e ↦
    if β = 1 then (1 - γ) * Real.exp (-e)
    else ((1 - β) * levelConst β γ e) ^ (β / (1 - β))
  have hstrict_ico : ∀ e ∈ Ico 0 ε, IsStrictConvexRegime β γ e := fun e he ↦
    ⟨he.1, hreg.2.imp id fun hle ↦ he.2.trans_le hle⟩
  have hderiv : ∀ e ∈ Ico 0 ε, HasDerivWithinAt (critY β γ) (f' e) (Ici e) e :=
    fun e he ↦ (hasDerivAt_critY_pos hγ hγβ (hstrict_ico e he)).1.hasDerivWithinAt
  have ha : critY β γ 0 ≤ (1 - γ / β) ^ β * 0 := by rw [critY_zero hγ hγβ, mul_zero]
  have hB : ContinuousOn (fun e : ℝ ↦ (1 - γ / β) ^ β * e) (Icc 0 ε) :=
    continuousOn_const.mul continuousOn_id
  have hB' : ∀ e ∈ Ico 0 ε,
      HasDerivWithinAt (fun t : ℝ ↦ (1 - γ / β) ^ β * t) ((1 - γ / β) ^ β) (Ici e) e :=
    fun e _ ↦ by simpa using ((hasDerivAt_id' e).const_mul ((1 - γ / β) ^ β)).hasDerivWithinAt
  exact image_le_of_deriv_right_le_deriv_boundary hcont hderiv ha hB hB'
    (fun e he ↦ critY_deriv_le hγ hγβ (hstrict_ico e he)) ⟨hreg.1, le_rfl⟩

end CritYBound

/-! ## 6. Uniform Local Quadratic Upper Bound -/

section QuadraticBound

/-- Quadratic upper-bound constant
`K_ε = (1 / 2) * sup_{x ∈ [x̂_ε - √ε, x̂_ε + √ε]} g''_ε(x)`. -/
noncomputable def quadBoundConst (β γ ε : ℝ) : ℝ :=
  (1 / 2) * sSup
    (levelCurveDeriv2 β γ ε '' Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε))

/-- Defining equality for `quadBoundConst`. -/
theorem quadBoundConst_def (β γ ε : ℝ) :
    quadBoundConst β γ ε = (1 / 2) * sSup
      (levelCurveDeriv2 β γ ε '' Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε)) :=
  rfl

private lemma continuousAt_critX_zero {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ContinuousAt (critX β γ) 0 := by
  have hβ0 : 0 < β := hγ.trans hγβ
  by_cases h1 : β = 1
  · subst h1
    have h : Continuous (critX 1 γ) :=
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp continuous_id.neg))).congr fun e ↦ (critX_one γ e).symm
    exact h.continuousAt
  · have hpos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
    have hu0 : (1 - γ / β) ^ (1 - β) - (1 - β) * (0 : ℝ) ≠ 0 := by
      simpa using (Real.rpow_pos_of_pos hpos (1 - β)).ne'
    have hcont : ContinuousAt
        (fun e : ℝ ↦ 1 - ((1 - γ / β) ^ (1 - β) - (1 - β) * e) ^ (1 / (1 - β))) 0 :=
      continuousAt_const.sub
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl hu0))
    refine hcont.congr (Eventually.of_forall fun e ↦ ?_)
    rw [critX_ne_one h1, one_sub_mul_levelConst_eq h1]

private lemma quadratic_upper_right {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'_a : f' a = 0)
    (hf''_le : ∀ x ∈ Icc a b, f'' x ≤ M) :
    ∀ x ∈ Icc a b, f x ≤ f a + (1 / 2) * M * (x - a) ^ 2 := by
  have hf'_bound : ∀ y ∈ Ico a b, f' y ≤ M * (y - a) := by
    intro y hy
    have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hy.2.le
    have hf'_cont : ContinuousOn f' (Icc a y) :=
      fun z hz ↦ (hf'_deriv z (hsub hz)).continuousAt.continuousWithinAt
    have hf'_d : ∀ z ∈ Ico a y, HasDerivWithinAt f' (f'' z) (Ici z) z :=
      fun z hz ↦ (hf'_deriv z (hsub ⟨hz.1, hz.2.le⟩)).hasDerivWithinAt
    have hB : ContinuousOn (fun t : ℝ ↦ M * (t - a)) (Icc a y) :=
      continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
    have hB' : ∀ z ∈ Ico a y, HasDerivWithinAt (fun t : ℝ ↦ M * (t - a)) M (Ici z) z :=
      fun z _ ↦ by simpa using ((hasDerivAt_id' z).sub_const a).const_mul M |>.hasDerivWithinAt
    exact image_le_of_deriv_right_le_deriv_boundary hf'_cont hf'_d
      (by simp [hf'_a]) hB hB' (fun z hz ↦ hf''_le z (hsub ⟨hz.1, hz.2.le⟩)) ⟨hy.1, le_rfl⟩
  have hB_cont : ContinuousOn (fun t : ℝ ↦ f a + (1 / 2) * M * (t - a) ^ 2) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).pow 2))
  have hB_deriv : ∀ y ∈ Ico a b,
      HasDerivWithinAt (fun t : ℝ ↦ f a + (1 / 2) * M * (t - a) ^ 2) (M * (y - a)) (Ici y) y := by
    intro y _
    have hp : HasDerivAt (fun t : ℝ ↦ f a + (1 / 2) * M * (t - a) ^ 2)
        ((1 / 2) * M * (2 * (y - a) ^ 1 * 1)) y := by
      simpa using ((((hasDerivAt_id' y).sub_const a).pow 2).const_mul
        ((1 / 2) * M)).const_add (f a)
    convert! hp.hasDerivWithinAt using 1
    ring
  exact image_le_of_deriv_right_le_deriv_boundary hf_cont
    (fun y hy ↦ (hf_deriv y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (by simp) hB_cont hB_deriv hf'_bound

private lemma quadratic_upper_symm {f f' f'' : ℝ → ℝ} {l r x₀ M : ℝ}
    (hl : l ≤ x₀) (hr : x₀ ≤ r)
    (hf_cont : ContinuousOn f (Icc l r))
    (hf_deriv : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Icc l r, HasDerivAt f' (f'' x) x)
    (hf'_x₀ : f' x₀ = 0)
    (hf''_le : ∀ x ∈ Icc l r, f'' x ≤ M) :
    ∀ x ∈ Icc l r, f x ≤ f x₀ + (1 / 2) * M * (x - x₀) ^ 2 := by
  intro x hx
  rcases le_or_gt x₀ x with hge | hlt
  · have hsub : Icc x₀ x ⊆ Icc l r := Icc_subset_Icc hl hx.2
    exact quadratic_upper_right (hf_cont.mono hsub) (fun z hz ↦ hf_deriv z (hsub hz))
      (fun z hz ↦ hf'_deriv z (hsub hz)) hf'_x₀ (fun z hz ↦ hf''_le z (hsub hz))
      x ⟨hge, le_rfl⟩
  · let g : ℝ → ℝ := fun t ↦ f (2 * x₀ - t)
    let g' : ℝ → ℝ := fun t ↦ -f' (2 * x₀ - t)
    let g'' : ℝ → ℝ := fun t ↦ f'' (2 * x₀ - t)
    have hmap : ∀ t ∈ Icc x₀ (2 * x₀ - x), 2 * x₀ - t ∈ Icc x x₀ := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsub : Icc x x₀ ⊆ Icc l r := Icc_subset_Icc hx.1 hr
    have hg_cont : ContinuousOn g (Icc x₀ (2 * x₀ - x)) :=
      hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦ hsub (hmap t ht)
    have hg_deriv : ∀ t ∈ Icc x₀ (2 * x₀ - x), HasDerivAt g (g' t) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * x₀ - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (2 * x₀)
      convert! (hf_deriv (2 * x₀ - t) (hsub (hmap t ht))).comp t hlin using 1
      dsimp [g']
      ring
    have hg'_deriv : ∀ t ∈ Icc x₀ (2 * x₀ - x), HasDerivAt g' (g'' t) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * x₀ - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (2 * x₀)
      convert! ((hf'_deriv (2 * x₀ - t) (hsub (hmap t ht))).comp t hlin).neg using 1
      dsimp [g'']
      ring
    have hg'_x₀ : g' x₀ = 0 := by
      simp [g', show 2 * x₀ - x₀ = x₀ by ring, hf'_x₀]
    have hres := quadratic_upper_right hg_cont hg_deriv
      hg'_deriv hg'_x₀ (fun t ht ↦ hf''_le (2 * x₀ - t) (hsub (hmap t ht)))
      (2 * x₀ - x) ⟨by linarith, le_rfl⟩
    have hgx : g (2 * x₀ - x) = f x := by simp [g, show 2 * x₀ - (2 * x₀ - x) = x by ring]
    have hgx₀ : g x₀ = f x₀ := by simp [g, show 2 * x₀ - x₀ = x₀ by ring]
    have hsq : ((2 * x₀ - x) - x₀) ^ 2 = (x - x₀) ^ 2 := by ring
    rwa [hgx, hgx₀, hsq] at hres

private lemma levelCurveDeriv2_uniform_bound {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ M > 0, ∀ ε ∈ Icc 0 ε₀, ∀ x ∈ Icc ((γ / β) / 2) (1 - (1 - γ / β) / 2),
      levelCurveDeriv2 β γ ε x ≤ M := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hb_pos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
  let lo : ℝ := (γ / β) / 2
  let hi : ℝ := 1 - (1 - γ / β) / 2
  have h1hi : 0 < 1 - hi := by dsimp [hi]; linarith
  have h1lo : 0 < 1 - lo := by
    have : γ / β < 1 := (div_lt_one hβ0).mpr hγβ
    dsimp [lo]
    linarith
  by_cases h1 : β = 1
  · subst h1
    refine ⟨(1 - hi)⁻¹, inv_pos.mpr h1hi, fun ε _ x hx ↦ ?_⟩
    simp only [levelCurveDeriv2_one]
    have hx2 : x ≤ hi := hx.2
    exact inv_anti₀ h1hi (by linarith)
  · set U : ℝ := (1 - γ / β) ^ (1 - β) + |1 - β| * ε₀
    set P : ℝ := max ((1 - hi) ^ (β - 2)) ((1 - lo) ^ (β - 2))
    have hU_pos : 0 < U := by
      have h1pos : 0 < (1 - γ / β) ^ (1 - β) := Real.rpow_pos_of_pos hb_pos _
      have h2nonneg : 0 ≤ |1 - β| * ε₀ := mul_nonneg (abs_nonneg _) hε₀.le
      linarith
    have hP_pos : 0 < P := lt_max_of_lt_left (Real.rpow_pos_of_pos h1hi _)
    refine ⟨U * β * P, mul_pos (mul_pos hU_pos hβ0) hP_pos, fun ε hε x hx ↦ ?_⟩
    rw [levelCurveDeriv2_ne_one h1]
    have hmul : levelConst β γ ε * β * (1 - β) * (1 - x) ^ (β - 2) =
        ((1 - β) * levelConst β γ ε) * β * (1 - x) ^ (β - 2) := by ring
    rw [hmul]
    have hu_le : (1 - β) * levelConst β γ ε ≤ U := by
      rw [one_sub_mul_levelConst_eq h1]
      have hneg_le : -(1 - β) * ε ≤ |1 - β| * ε₀ := by
        calc -(1 - β) * ε
            ≤ |-(1 - β)| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε.1
          _ = |1 - β| * ε := by rw [abs_neg]
          _ ≤ |1 - β| * ε₀ := mul_le_mul_of_nonneg_left hε.2 (abs_nonneg _)
      dsimp [U]
      linarith
    have hx1 : lo ≤ x := hx.1
    have hx2 : x ≤ hi := hx.2
    have h1x_lo : 1 - hi ≤ 1 - x := by linarith
    have h1x_hi : 1 - x ≤ 1 - lo := by linarith
    have hpow_le : (1 - x) ^ (β - 2) ≤ P := by
      rcases le_or_gt 2 β with h2 | h2
      · exact (Real.rpow_le_rpow (by linarith) h1x_hi (sub_nonneg.mpr h2)).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos h1hi h1x_lo (sub_neg.mpr h2).le).trans
          (le_max_left _ _)
    have h1x_pos : 0 < 1 - x := lt_of_lt_of_le h1hi h1x_lo
    exact mul_le_mul (mul_le_mul_of_nonneg_right hu_le hβ0.le) hpow_le
      (Real.rpow_pos_of_pos h1x_pos _).le (mul_pos hU_pos hβ0).le

/-- For `0 < γ < β`, there exist `ε₀ > 0` and `K_max > 0` such that for all `ε ∈ [0, ε₀]`,
`levelCurve β γ ε` is in the strictly convex regime, `[x̂_ε - √ε, x̂_ε + √ε] ⊆ (0, 1)`,
`0 < quadBoundConst β γ ε ≤ K_max`, and
`levelCurve β γ ε x ≤ levelCurve β γ ε (critX β γ ε) +
  quadBoundConst β γ ε * (x - critX β γ ε) ^ 2`
for all `x ∈ [x̂_ε - √ε, x̂_ε + √ε]`. -/
theorem levelCurve_quadratic_bound {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ∃ ε₀ > 0, ∃ K_max > 0, ∀ ε ∈ Icc 0 ε₀,
      IsStrictConvexRegime β γ ε ∧
      Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε) ⊆ Ioo 0 1 ∧
      0 < quadBoundConst β γ ε ∧
      quadBoundConst β γ ε ≤ K_max ∧
      ∀ x ∈ Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε),
        levelCurve β γ ε x ≤
          levelCurve β γ ε (critX β γ ε) +
            quadBoundConst β γ ε * (x - critX β γ ε) ^ 2 := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have ha_pos : 0 < γ / β := div_pos hγ hβ0
  have hb_pos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ0).mpr hγβ)
  let lo : ℝ := (γ / β) / 2
  let hi : ℝ := 1 - (1 - γ / β) / 2
  have hlo_pos : 0 < lo := half_pos ha_pos
  have hhi_lt : hi < 1 := by dsimp [hi]; linarith
  have hcont_sum : ContinuousAt (fun e : ℝ ↦ critX β γ e + Real.sqrt e) 0 :=
    (continuousAt_critX_zero hγ hγβ).add Real.continuous_sqrt.continuousAt
  have hval0 : critX β γ 0 + Real.sqrt 0 < hi := by
    rw [critX_zero hγ hγβ, Real.sqrt_zero, add_zero]
    dsimp [hi]
    linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcont_sum.tendsto (hi - (critX β γ 0 + Real.sqrt 0))
      (sub_pos.mpr hval0))
  let ε_thr : ℝ := if hβ : β < 1 then thresholdEps β γ / 2 else 1
  have hε_thr_pos : 0 < ε_thr := by
    dsimp [ε_thr]
    split_ifs with hβ
    · exact half_pos (thresholdEps_pos hγ hγβ hβ)
    · exact zero_lt_one
  let ε₀ : ℝ := min (lo ^ 2) (min (δ₁ / 2) ε_thr)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (sq_pos_of_pos hlo_pos) (lt_min (half_pos hδ₁_pos) hε_thr_pos)
  obtain ⟨M, hM_pos, hM_bound⟩ := levelCurveDeriv2_uniform_bound hγ hγβ ε₀ hε₀_pos
  refine ⟨ε₀, hε₀_pos, (1 / 2) * M, mul_pos (by norm_num) hM_pos, fun ε hε ↦ ?_⟩
  have hreg : IsStrictConvexRegime β γ ε := by
    refine ⟨hε.1, ?_⟩
    by_cases hβ : β < 1
    · refine Or.inr ?_
      have hle_thr : ε ≤ ε_thr := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hthr_eq : ε_thr = thresholdEps β γ / 2 := by simp [ε_thr, hβ]
      linarith [thresholdEps_pos hγ hγβ hβ]
    · exact Or.inl (not_lt.mp hβ)
  have hsub_lohi :
      Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε) ⊆ Icc lo hi := by
    intro x hx
    have hsqrt_le : Real.sqrt ε ≤ lo := by
      calc Real.sqrt ε ≤ Real.sqrt (lo ^ 2) := Real.sqrt_le_sqrt (hε.2.trans (min_le_left _ _))
        _ = lo := Real.sqrt_sq hlo_pos.le
    have hcrit_ge : γ / β ≤ critX β γ ε := (critX_mem_Ico hγ hγβ hreg).1
    have hlo_le : lo ≤ critX β γ ε - Real.sqrt ε := by
      have hlo_eq : lo = (γ / β) / 2 := rfl
      rw [hlo_eq] at hsqrt_le ⊢
      linarith
    have hdist : ε ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
      have hle_d : ε ≤ δ₁ / 2 := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hsum_lt : critX β γ ε + Real.sqrt ε < hi := by
      have hd : dist (critX β γ ε + Real.sqrt ε) (critX β γ 0 + Real.sqrt 0) <
          hi - (critX β γ 0 + Real.sqrt 0) := hδ₁ hdist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    exact ⟨hlo_le.trans hx.1, hx.2.trans hsum_lt.le⟩
  have hsub_ioo :
      Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε) ⊆ Ioo 0 1 :=
    hsub_lohi.trans (Icc_subset_Ioo hlo_pos hhi_lt)
  set S : Set ℝ := Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε)
  have hcrit_mem : critX β γ ε ∈ S := by
    have hs : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    exact ⟨by linarith, by linarith⟩
  have hBdd : BddAbove (levelCurveDeriv2 β γ ε '' S) :=
    ⟨M, fun y ⟨x, hx, hy⟩ ↦ hy ▸ hM_bound ε hε x (hsub_lohi hx)⟩
  have hle_sSup : levelCurveDeriv2 β γ ε (critX β γ ε) ≤ sSup (levelCurveDeriv2 β γ ε '' S) :=
    le_csSup hBdd ⟨critX β γ ε, hcrit_mem, rfl⟩
  have hsSup_le : sSup (levelCurveDeriv2 β γ ε '' S) ≤ M :=
    csSup_le ⟨levelCurveDeriv2 β γ ε (critX β γ ε), critX β γ ε, hcrit_mem, rfl⟩
      fun y ⟨x, hx, hy⟩ ↦ hy ▸ hM_bound ε hε x (hsub_lohi hx)
  have hK_pos : 0 < quadBoundConst β γ ε := by
    rw [quadBoundConst_def]
    linarith [levelCurveDeriv2_pos_of_strict hγ hγβ hreg (critX_mem_Ico hγ hγβ hreg).2]
  have hK_le : quadBoundConst β γ ε ≤ (1 / 2) * M := by rw [quadBoundConst_def]; linarith
  refine ⟨hreg, hsub_ioo, hK_pos, hK_le, fun x hx ↦ ?_⟩
  have hf_cont : ContinuousOn (levelCurve β γ ε) S :=
    (continuousOn_levelCurve hγ hγβ ε).mono (hsub_ioo.trans Ioo_subset_Icc_self)
  have hf_deriv : ∀ z ∈ S, HasDerivAt (levelCurve β γ ε) (levelCurveDeriv β γ ε z) z :=
    fun z hz ↦ hasDerivAt_levelCurve hγβ ε z (hsub_ioo hz).2
  have hf'_deriv : ∀ z ∈ S, HasDerivAt (levelCurveDeriv β γ ε) (levelCurveDeriv2 β γ ε z) z :=
    fun z hz ↦ hasDerivAt_levelCurveDeriv hγβ ε z (hsub_ioo hz).2
  have hf''_le : ∀ z ∈ S, levelCurveDeriv2 β γ ε z ≤ sSup (levelCurveDeriv2 β γ ε '' S) :=
    fun z hz ↦ le_csSup hBdd ⟨z, hz, rfl⟩
  have hquad := quadratic_upper_symm hcrit_mem.1 hcrit_mem.2 hf_cont hf_deriv hf'_deriv
    (levelCurveDeriv_critX hγ hγβ hreg) hf''_le x hx
  rwa [← quadBoundConst_def] at hquad

end QuadraticBound

end Papers.arxiv_2607_25586
