module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiyan Wang, Melinda Wang, "Necessary and
   Sufficient Conditions for Existence of a Unique Solution to Gamma Moment Closure for the
   Stochastic Ricker Equation", arXiv:2601.20523, https://arxiv.org/abs/2601.20523. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GammaExponentialMoments
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Gamma Moment Closure for the Stochastic Ricker Equation

This module formalizes the stochastic Ricker population model, the Gamma distribution exponential
moment identities, the Gamma moment-closure difference equations, and the deterministic Ricker
small-variance limit under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_20523.rickerStep`, `Papers.arxiv_2601_20523.deterministicRicker`:
  stochastic Ricker update $x \exp(r(1 - x)) \varepsilon$ and deterministic Ricker map
  $\mu \exp(r(1 - \mu))$.
- `Papers.arxiv_2601_20523.gammaShape`, `Papers.arxiv_2601_20523.gammaScale`:
  moment-matched Gamma shape $k = \mu^2 / s$ and scale $\theta = s / \mu$.
- `Papers.arxiv_2601_20523.closureMean`, `Papers.arxiv_2601_20523.closureVar`,
  `Papers.arxiv_2601_20523.closureMap`:
  the two-dimensional Gamma moment-closure dynamical system $(G_1, G_2)$, with positivity,
  continuity, and smoothness on the open positive quadrant $(0, \infty)^2$.
- `Papers.arxiv_2601_20523.gamma_mean_eq`, `Papers.arxiv_2601_20523.gamma_var_eq`,
  `Papers.arxiv_2601_20523.gamma_expectation_pow_mul_exp`,
  `Papers.arxiv_2601_20523.gamma_expectation_id_mul_exp`,
  `Papers.arxiv_2601_20523.gamma_expectation_sq_mul_exp`,
  `Papers.arxiv_2601_20523.gamma_expectation_id_mul_exp_of_mean_var`,
  `Papers.arxiv_2601_20523.gamma_expectation_sq_mul_exp_of_mean_var`:
  mean, variance, shape/scale recovery, and exponential-power moment identities for Gamma laws.
- `Papers.arxiv_2601_20523.gamma_moment_closure_equations`,
  `Papers.arxiv_2601_20523.gamma_moment_closure_equations_of_mean_var`,
  `Papers.arxiv_2601_20523.gamma_moment_closure_trajectory`:
  derivation of the closed mean--variance update under the Gamma moment-closure assumption.
- `Papers.arxiv_2601_20523.tendsto_closureMean_det_limit`,
  `Papers.arxiv_2601_20523.tendsto_closureVar_det_limit`,
  `Papers.arxiv_2601_20523.tendsto_closure_seq_det_limit`:
  convergence of the Gamma moment-closure map to the deterministic Ricker map as variance
  $s \to 0^+$ and noise intensity $v \to 1$.

## Source correspondence

- `1-26-26-ricker.tex`:
  - : `rickerStep`, `rickerStep_def`.
  - : `gamma_expectation_pow_mul_exp`.
  - : `gamma_mean_eq`, `gamma_var_eq`, `gamma_shape_eq_mean_sq_div_var`,
    `gamma_scale_eq_var_div_mean`, `gamma_expectation_id_mul_exp`,
    `gamma_expectation_sq_mul_exp`, `gamma_expectation_id_mul_exp_of_mean_var`,
    `gamma_expectation_sq_mul_exp_of_mean_var`.
  - : `gamma_satisfies_closure_exp1`, `gamma_satisfies_closure_exp2`.
  - , , :
    `gammaShape`, `gammaScale`, `closureMean`, `closureVar`, `closureMap`,
    `gamma_moment_closure_equations`, `gamma_moment_closure_equations_of_mean_var`,
    `gamma_moment_closure_trajectory`.
  - , : `deterministicRicker`,
    `tendsto_closureMean_det_limit`, `tendsto_closureVar_det_limit`,
    `tendsto_closure_seq_det_limit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20523

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

/-! ### Section 1: Stochastic Ricker Dynamics and Moment-Closure Map -/

/-- One step of the stochastic Ricker difference equation `x * exp (r * (1 - x)) * eps`. -/
def rickerStep (r x eps : ℝ) : ℝ :=
  x * Real.exp (r * (1 - x)) * eps

/-- Definitional unfolding of `rickerStep`. -/
theorem rickerStep_def (r x eps : ℝ) :
    rickerStep r x eps = x * Real.exp (r * (1 - x)) * eps :=
  rfl

/-- Classical deterministic Ricker map `μ * exp (r * (1 - μ))`. -/
def deterministicRicker (r μ : ℝ) : ℝ :=
  μ * Real.exp (r * (1 - μ))

/-- Definitional unfolding of `deterministicRicker`. -/
theorem deterministicRicker_def (r μ : ℝ) :
    deterministicRicker r μ = μ * Real.exp (r * (1 - μ)) :=
  rfl

/-- Continuity of `deterministicRicker r` in the mean `μ`. -/
theorem continuous_deterministicRicker (r : ℝ) : Continuous (deterministicRicker r) := by
  change Continuous fun μ ↦ μ * Real.exp (r * (1 - μ))
  fun_prop

/-- Positivity of `deterministicRicker r μ` for `0 < μ`. -/
theorem deterministicRicker_pos {r μ : ℝ} (hμ : 0 < μ) : 0 < deterministicRicker r μ := by
  rw [deterministicRicker_def]
  exact mul_pos hμ (Real.exp_pos _)

/-- Moment-matched Gamma shape parameter `k = μ ^ 2 / s`. -/
def gammaShape (μ s : ℝ) : ℝ :=
  μ ^ 2 / s

/-- Definitional unfolding of `gammaShape`. -/
theorem gammaShape_def (μ s : ℝ) : gammaShape μ s = μ ^ 2 / s :=
  rfl

/-- Moment-matched Gamma scale parameter `θ = s / μ`. -/
def gammaScale (μ s : ℝ) : ℝ :=
  s / μ

/-- Definitional unfolding of `gammaScale`. -/
theorem gammaScale_def (μ s : ℝ) : gammaScale μ s = s / μ :=
  rfl

/-- Positivity of `gammaShape μ s` on the positive quadrant. -/
theorem gammaShape_pos {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) : 0 < gammaShape μ s :=
  div_pos (sq_pos_of_pos hμ) hs

/-- Positivity of `gammaScale μ s` on the positive quadrant. -/
theorem gammaScale_pos {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) : 0 < gammaScale μ s :=
  div_pos hs hμ

/-- Product identity `gammaShape μ s * gammaScale μ s = μ` for nonzero `μ` and `s`. -/
theorem gammaShape_mul_gammaScale {μ s : ℝ} (hμ : μ ≠ 0) (hs : s ≠ 0) :
    gammaShape μ s * gammaScale μ s = μ := by
  rw [gammaShape_def, gammaScale_def]
  field_simp

/-- Variance identity `gammaShape μ s * gammaScale μ s ^ 2 = s` for nonzero `μ` and `s`. -/
theorem gammaShape_mul_gammaScale_sq {μ s : ℝ} (hμ : μ ≠ 0) (hs : s ≠ 0) :
    gammaShape μ s * gammaScale μ s ^ 2 = s := by
  rw [gammaShape_def, gammaScale_def]
  field_simp

/-- Gamma moment-closure mean update `G₁(μ, s)`. -/
def closureMean (r μ s : ℝ) : ℝ :=
  Real.exp r * (μ / (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1))

/-- Definitional unfolding of `closureMean`. -/
theorem closureMean_def (r μ s : ℝ) :
    closureMean r μ s = Real.exp r * (μ / (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1)) :=
  rfl

/-- Gamma moment-closure variance update `G₂(μ, s)`. -/
def closureVar (r v μ s : ℝ) : ℝ :=
  v * Real.exp (2 * r) * ((μ ^ 2 + s) / (1 + 2 * r * gammaScale μ s) ^ (gammaShape μ s + 2)) -
    Real.exp (2 * r) * (μ ^ 2 / (1 + r * gammaScale μ s) ^ (2 * (gammaShape μ s + 1)))

/-- Definitional unfolding of `closureVar`. -/
theorem closureVar_def (r v μ s : ℝ) :
    closureVar r v μ s =
      v * Real.exp (2 * r) * ((μ ^ 2 + s) / (1 + 2 * r * gammaScale μ s) ^ (gammaShape μ s + 2)) -
        Real.exp (2 * r) * (μ ^ 2 / (1 + r * gammaScale μ s) ^ (2 * (gammaShape μ s + 1))) :=
  rfl

/-- Joint two-dimensional Gamma moment-closure map `(G₁, G₂)` on `ℝ × ℝ`. -/
def closureMap (r v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (closureMean r p.1 p.2, closureVar r v p.1 p.2)

/-- Definitional unfolding of `closureMap`. -/
theorem closureMap_def (r v : ℝ) (p : ℝ × ℝ) :
    closureMap r v p = (closureMean r p.1 p.2, closureVar r v p.1 p.2) :=
  rfl

/-- Simplification of `closureMap` at an ordered pair. -/
@[simp, grind =]
theorem closureMap_apply (r v : ℝ) (p : ℝ × ℝ) :
    closureMap r v p = (closureMean r p.1 p.2, closureVar r v p.1 p.2) :=
  rfl

/-- Strict positivity of `closureMean` on the positive quadrant for `0 < r`. -/
theorem closureMean_pos {r μ s : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hs : 0 < s) :
    0 < closureMean r μ s := by
  have hden : 0 < 1 + r * gammaScale μ s := by
    have hmul : 0 < r * gammaScale μ s := mul_pos hr (gammaScale_pos hμ hs)
    linarith
  rw [closureMean_def]
  exact mul_pos (Real.exp_pos r) (div_pos hμ (Real.rpow_pos_of_pos hden _))

/-- Strict positivity of `closureVar` on the positive quadrant for `0 < r` and `1 ≤ v`. -/
theorem closureVar_pos {r v μ s : ℝ} (hr : 0 < r) (hv : 1 ≤ v) (hμ : 0 < μ) (hs : 0 < s) :
    0 < closureVar r v μ s := by
  have hgap :=
    ProbabilityTheory.gammaScaleMeasure_exp_second_moment_sub_sq_mean_pos_of_mean_var
      hμ hs hr.le hv
  have hfactor : closureVar r v μ s =
      Real.exp (2 * r) *
        (v * ((μ ^ 2 + s) / (1 + 2 * r * (s / μ)) ^ (μ ^ 2 / s + 2)) -
          μ ^ 2 / (1 + r * (s / μ)) ^ (2 * (μ ^ 2 / s + 1))) := by
    rw [closureVar_def, gammaScale_def, gammaShape_def]
    ring
  rw [hfactor]
  exact mul_pos (Real.exp_pos _) hgap

/-- `closureMap r v` maps the open positive quadrant into itself for `0 < r` and `1 ≤ v`. -/
theorem closureMap_mapsTo_posQuadrant {r v : ℝ} (hr : 0 < r) (hv : 1 ≤ v) :
    MapsTo (closureMap r v) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  fun _ hp ↦ ⟨closureMean_pos hr hp.1 hp.2, closureVar_pos hr hv hp.1 hp.2⟩

private lemma contDiffAt_gammaShape {μ s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ gammaShape p.1 p.2) (μ, s) := by
  change ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 ^ 2 / p.2) (μ, s)
  exact (contDiffAt_fst.pow 2).div contDiffAt_snd hs

private lemma contDiffAt_gammaScale {μ s : ℝ} (hμ : μ ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ gammaScale p.1 p.2) (μ, s) := by
  change ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 / p.1) (μ, s)
  exact contDiffAt_snd.div contDiffAt_fst hμ

private lemma contDiffAt_one_add_mul_gammaScale_rpow {c m μ s : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    (hs : 0 < s) :
    ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ (1 + c * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + m)) (μ, s) := by
  have hbase : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 + c * gammaScale p.1 p.2) (μ, s) :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_gammaScale hμ.ne'))
  have hexp : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ gammaShape p.1 p.2 + m) (μ, s) :=
    (contDiffAt_gammaShape hs.ne').add contDiffAt_const
  have hne : 1 + c * gammaScale μ s ≠ 0 := by
    have hmul : 0 < c * gammaScale μ s := mul_pos hc (gammaScale_pos hμ hs)
    linarith
  exact hbase.rpow hexp hne

/-- `closureMean r` is `C^∞` at every point of the positive quadrant when `0 < r`. -/
theorem contDiffAt_closureMean {r μ s : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hs : 0 < s) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ closureMean r p.1 p.2) (μ, s) := by
  have hpow := contDiffAt_one_add_mul_gammaScale_rpow (m := 1) hr hμ hs
  have hden : (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1) ≠ 0 := by
    have hpos : 0 < 1 + r * gammaScale μ s := by
      have hmul : 0 < r * gammaScale μ s := mul_pos hr (gammaScale_pos hμ hs)
      linarith
    exact (Real.rpow_pos_of_pos hpos _).ne'
  change ContDiffAt ℝ ⊤
    (fun p : ℝ × ℝ ↦ Real.exp r * (p.1 / (1 + r * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 1)))
    (μ, s)
  exact contDiffAt_const.mul (contDiffAt_fst.div hpow hden)

/-- `closureVar r v` is `C^∞` at every point of the positive quadrant when `0 < r`. -/
theorem contDiffAt_closureVar {r v μ s : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hs : 0 < s) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ closureVar r v p.1 p.2) (μ, s) := by
  have hr2 : 0 < 2 * r := mul_pos two_pos hr
  have hpow2 := contDiffAt_one_add_mul_gammaScale_rpow (m := 2) hr2 hμ hs
  have hpos1 : 0 < 1 + r * gammaScale μ s := by
    have hmul : 0 < r * gammaScale μ s := mul_pos hr (gammaScale_pos hμ hs)
    linarith
  have hpos2 : 0 < 1 + 2 * r * gammaScale μ s := by
    have hmul : 0 < 2 * r * gammaScale μ s := mul_pos hr2 (gammaScale_pos hμ hs)
    linarith
  have hden2 : (1 + 2 * r * gammaScale μ s) ^ (gammaShape μ s + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hpos2 _).ne'
  have hden1 : (1 + r * gammaScale μ s) ^ (2 * (gammaShape μ s + 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos hpos1 _).ne'
  have hbase1 : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 + r * gammaScale p.1 p.2) (μ, s) :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_gammaScale hμ.ne'))
  have hexp1 : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ 2 * (gammaShape p.1 p.2 + 1)) (μ, s) :=
    contDiffAt_const.mul ((contDiffAt_gammaShape hs.ne').add contDiffAt_const)
  have hpow1' :
      ContDiffAt ℝ ⊤
        (fun p : ℝ × ℝ ↦ (1 + r * gammaScale p.1 p.2) ^ (2 * (gammaShape p.1 p.2 + 1)))
        (μ, s) :=
    hbase1.rpow hexp1 hpos1.ne'
  change ContDiffAt ℝ ⊤
    (fun p : ℝ × ℝ ↦
      v * Real.exp (2 * r) *
        ((p.1 ^ 2 + p.2) / (1 + 2 * r * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 2)) -
      Real.exp (2 * r) *
        (p.1 ^ 2 / (1 + r * gammaScale p.1 p.2) ^ (2 * (gammaShape p.1 p.2 + 1))))
    (μ, s)
  have hnum2 : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2) (μ, s) :=
    (contDiffAt_fst.pow 2).add contDiffAt_snd
  have hterm1 :
      ContDiffAt ℝ ⊤
        (fun p : ℝ × ℝ ↦
          v * Real.exp (2 * r) *
            ((p.1 ^ 2 + p.2) / (1 + 2 * r * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 2)))
        (μ, s) :=
    contDiffAt_const.mul (hnum2.div hpow2 hden2)
  have hterm2 :
      ContDiffAt ℝ ⊤
        (fun p : ℝ × ℝ ↦
          Real.exp (2 * r) *
            (p.1 ^ 2 / (1 + r * gammaScale p.1 p.2) ^ (2 * (gammaShape p.1 p.2 + 1))))
        (μ, s) :=
    contDiffAt_const.mul ((contDiffAt_fst.pow 2).div hpow1' hden1)
  exact hterm1.sub hterm2

/-- `closureMap r v` is `C^∞` at every point of the positive quadrant when `0 < r`. -/
theorem contDiffAt_closureMap {r v μ s : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hs : 0 < s) :
    ContDiffAt ℝ ⊤ (closureMap r v) (μ, s) :=
  (contDiffAt_closureMean hr hμ hs).prodMk (contDiffAt_closureVar hr hμ hs)

/-- `closureMap r v` is differentiable at every point of the positive quadrant when `0 < r`. -/
theorem differentiableAt_closureMap {r v μ s : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hs : 0 < s) :
    DifferentiableAt ℝ (closureMap r v) (μ, s) :=
  (contDiffAt_closureMap hr hμ hs).differentiableAt (by simp)

/-- `closureMap r v` is differentiable on the positive quadrant when `0 < r`. -/
theorem differentiableOn_closureMap {r v : ℝ} (hr : 0 < r) :
    DifferentiableOn ℝ (closureMap r v) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  fun _ hp ↦ (differentiableAt_closureMap hr hp.1 hp.2).differentiableWithinAt

/-- `closureMap r v` is continuous on the positive quadrant when `0 < r`. -/
theorem continuousOn_closureMap {r v : ℝ} (hr : 0 < r) :
    ContinuousOn (closureMap r v) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  (differentiableOn_closureMap hr).continuousOn

/-! ### Section 2: Gamma Distribution Moment and Exponential-Power Identities -/

/-- The variance of `id` under `gammaScaleMeasure k θ` is `k * θ ^ 2` for `0 < k`, `0 < θ`. -/
theorem variance_id_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    Var[id; gammaScaleMeasure k θ] = k * θ ^ 2 := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.variance_id_gammaMeasure hk (inv_pos.mpr hθ),
    inv_pow, div_inv_eq_mul]

/-- If `X` has law `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`), then `∫ ω, X ω ∂P = k * θ`. -/
theorem gamma_mean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {k θ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    ∫ ω, X ω ∂P = k * θ := by
  rw [hX.integral_eq, integral_id_gammaScaleMeasure hk hθ]

/-- If `X` has law `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`), then `Var[X; P] = k * θ ^ 2`. -/
theorem gamma_var_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {k θ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    Var[X; P] = k * θ ^ 2 := by
  rw [hX.variance_eq, variance_id_gammaScaleMeasure hk hθ]

/-- Shape parameter recovery `k = (∫ ω, X ω ∂P) ^ 2 / Var[X; P]` for `gammaScaleMeasure k θ`. -/
theorem gamma_shape_eq_mean_sq_div_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    k = (∫ ω, X ω ∂P) ^ 2 / Var[X; P] := by
  rw [gamma_mean_eq hk hθ hX, gamma_var_eq hk hθ hX]
  field_simp [hk.ne', hθ.ne']

/-- Scale parameter recovery `θ = Var[X; P] / ∫ ω, X ω ∂P` for `gammaScaleMeasure k θ`. -/
theorem gamma_scale_eq_var_div_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    θ = Var[X; P] / ∫ ω, X ω ∂P := by
  rw [gamma_mean_eq hk hθ hX, gamma_var_eq hk hθ hX]
  field_simp [hk.ne', hθ.ne']

/-- Exponential-power moment identity for a random variable distributed as `gammaScaleMeasure k θ`:
for `n : ℕ` and `0 < τ`,
`∫ ω, X ω ^ n * Real.exp (-(τ * X ω)) ∂P` equals
`(Real.Gamma (k + n) / Real.Gamma k) * θ ^ n / (1 + τ * θ) ^ (k + n)`. -/
theorem gamma_expectation_pow_mul_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k θ τ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hτ : 0 < τ)
    (hX : HasLaw X (gammaScaleMeasure k θ) P) (n : ℕ) :
    ∫ ω, X ω ^ n * Real.exp (-(τ * X ω)) ∂P =
      (Real.Gamma (k + n) / Real.Gamma k) * θ ^ n / (1 + τ * θ) ^ (k + n) := by
  have hτ' : -θ⁻¹ < τ := lt_trans (neg_lt_zero.mpr (inv_pos.mpr hθ)) hτ
  have hcomp :
      ∫ ω, X ω ^ n * Real.exp (-(τ * X ω)) ∂P =
        ∫ x : ℝ, x ^ n * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (by fun_prop)
  rw [hcomp, integral_pow_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ' n]

/-- First-order exponential moment of a Gamma random variable in shape--scale parameters. -/
theorem gamma_expectation_id_mul_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k θ τ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hτ : 0 < τ)
    (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    ∫ ω, X ω * Real.exp (-(τ * X ω)) ∂P = k * θ / (1 + τ * θ) ^ (k + 1) := by
  have hτ' : -θ⁻¹ < τ := lt_trans (neg_lt_zero.mpr (inv_pos.mpr hθ)) hτ
  have hcomp :
      ∫ ω, X ω * Real.exp (-(τ * X ω)) ∂P =
        ∫ x : ℝ, x * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ :=
    hX.integral_comp (f := fun x : ℝ ↦ x * Real.exp (-(τ * x))) (by fun_prop)
  rw [hcomp, integral_id_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ']

/-- Second-order exponential moment of a Gamma random variable in shape--scale parameters. -/
theorem gamma_expectation_sq_mul_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k θ τ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hτ : 0 < τ)
    (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    ∫ ω, X ω ^ 2 * Real.exp (-(τ * X ω)) ∂P = k * (k + 1) * θ ^ 2 / (1 + τ * θ) ^ (k + 2) := by
  have hτ' : -θ⁻¹ < τ := lt_trans (neg_lt_zero.mpr (inv_pos.mpr hθ)) hτ
  have hcomp :
      ∫ ω, X ω ^ 2 * Real.exp (-(τ * X ω)) ∂P =
        ∫ x : ℝ, x ^ 2 * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 2 * Real.exp (-(τ * x))) (by fun_prop)
  rw [hcomp, integral_sq_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ']

/-- First-order exponential moment of a Gamma random variable in mean--variance parameters
`(μ, s)` with `k = gammaShape μ s` and `θ = gammaScale μ s`. -/
theorem gamma_expectation_id_mul_exp_of_mean_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ s τ : ℝ} (hμ : 0 < μ) (hs : 0 < s) (hτ : 0 < τ)
    (hX : HasLaw X (gammaScaleMeasure (gammaShape μ s) (gammaScale μ s)) P) :
    ∫ ω, X ω * Real.exp (-(τ * X ω)) ∂P =
      μ / (1 + τ * gammaScale μ s) ^ (gammaShape μ s + 1) := by
  have hcomp :
      ∫ ω, X ω * Real.exp (-(τ * X ω)) ∂P =
        ∫ x : ℝ, x * Real.exp (-(τ * x)) ∂gammaScaleMeasure (μ ^ 2 / s) (s / μ) :=
    hX.integral_comp (f := fun x : ℝ ↦ x * Real.exp (-(τ * x))) (by fun_prop)
  rw [hcomp, integral_id_mul_exp_neg_mul_gammaScaleMeasure_of_mean_var hμ hs hτ.le,
    gammaScale_def, gammaShape_def]

/-- Second-order exponential moment of a Gamma random variable in mean--variance parameters
`(μ, s)` with `k = gammaShape μ s` and `θ = gammaScale μ s`. -/
theorem gamma_expectation_sq_mul_exp_of_mean_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ s τ : ℝ} (hμ : 0 < μ) (hs : 0 < s) (hτ : 0 < τ)
    (hX : HasLaw X (gammaScaleMeasure (gammaShape μ s) (gammaScale μ s)) P) :
    ∫ ω, X ω ^ 2 * Real.exp (-(τ * X ω)) ∂P =
      (μ ^ 2 + s) / (1 + τ * gammaScale μ s) ^ (gammaShape μ s + 2) := by
  have hcomp :
      ∫ ω, X ω ^ 2 * Real.exp (-(τ * X ω)) ∂P =
        ∫ x : ℝ, x ^ 2 * Real.exp (-(τ * x)) ∂gammaScaleMeasure (μ ^ 2 / s) (s / μ) :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 2 * Real.exp (-(τ * x))) (by fun_prop)
  rw [hcomp, integral_sq_mul_exp_neg_mul_gammaScaleMeasure_of_mean_var hμ hs hτ.le,
    gammaScale_def, gammaShape_def]

/-- A Gamma-distributed random variable satisfies the first-order closure exponential identity
in terms of its own mean and variance. -/
theorem gamma_satisfies_closure_exp1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    ∀ τ > 0, ∫ ω, X ω * Real.exp (-(τ * X ω)) ∂P =
      (∫ ω, X ω ∂P) /
        (1 + τ * gammaScale (∫ ω, X ω ∂P) Var[X; P]) ^
          (gammaShape (∫ ω, X ω ∂P) Var[X; P] + 1) := by
  intro τ hτ
  have heq := gamma_expectation_id_mul_exp hk hθ hτ hX
  have hmean := gamma_mean_eq hk hθ hX
  have hshape : gammaShape (∫ ω, X ω ∂P) Var[X; P] = k :=
    (gamma_shape_eq_mean_sq_div_var hk hθ hX).symm
  have hscale : gammaScale (∫ ω, X ω ∂P) Var[X; P] = θ :=
    (gamma_scale_eq_var_div_mean hk hθ hX).symm
  rw [heq, hshape, hscale, hmean]

/-- A Gamma-distributed random variable satisfies the second-order closure exponential identity
in terms of its own mean and variance. -/
theorem gamma_satisfies_closure_exp2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    ∀ τ > 0, ∫ ω, X ω ^ 2 * Real.exp (-(τ * X ω)) ∂P =
      ((∫ ω, X ω ∂P) ^ 2 + Var[X; P]) /
        (1 + τ * gammaScale (∫ ω, X ω ∂P) Var[X; P]) ^
          (gammaShape (∫ ω, X ω ∂P) Var[X; P] + 2) := by
  intro τ hτ
  have heq := gamma_expectation_sq_mul_exp hk hθ hτ hX
  have hmean := gamma_mean_eq hk hθ hX
  have hvar := gamma_var_eq hk hθ hX
  have hshape : gammaShape (∫ ω, X ω ∂P) Var[X; P] = k :=
    (gamma_shape_eq_mean_sq_div_var hk hθ hX).symm
  have hscale : gammaScale (∫ ω, X ω ∂P) Var[X; P] = θ :=
    (gamma_scale_eq_var_div_mean hk hθ hX).symm
  rw [heq, hshape, hscale, hmean, hvar]
  congr 1
  ring

/-! ### Section 3: Gamma Moment-Closure Difference Equations -/

private lemma integrable_of_integral_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {c : ℝ} (hc : c ≠ 0) (hf : ∫ ω, f ω ∂P = c) : Integrable f P := by
  by_contra hnot
  rw [MeasureTheory.integral_undef hnot] at hf
  exact hc hf.symm

private lemma rickerStep_factor (r x eps : ℝ) :
    rickerStep r x eps = Real.exp r * ((x * Real.exp (-(r * x))) * eps) := by
  rw [rickerStep_def]
  have hexp : Real.exp (r * (1 - x)) = Real.exp r * Real.exp (-(r * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma rickerStep_sq_factor (r x eps : ℝ) :
    rickerStep r x eps ^ 2 =
      Real.exp (2 * r) * ((x ^ 2 * Real.exp (-(2 * r * x))) * eps ^ 2) := by
  rw [rickerStep_def]
  have hexp : (Real.exp (r * (1 - x))) ^ 2 = Real.exp (2 * r) * Real.exp (-(2 * r * x)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  calc
    (x * Real.exp (r * (1 - x)) * eps) ^ 2
        = x ^ 2 * (Real.exp (r * (1 - x))) ^ 2 * eps ^ 2 := by ring
    _ = Real.exp (2 * r) * ((x ^ 2 * Real.exp (-(2 * r * x))) * eps ^ 2) := by
          rw [hexp]
          ring

/-- **Gamma moment-closure equations for the stochastic Ricker step**:
under independence of `X` and `ε` with `E[ε] = 1`, `E[ε²] = v > 1`, positive mean `μ = E[X]` and
variance `s = Var[X]`, and the Gamma moment-closure exponential identities for `X`, the mean and
variance of `rickerStep r X ε` are given by `closureMean r μ s` and `closureVar r v μ s`. -/
theorem gamma_moment_closure_equations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : Ω → ℝ} (hX_meas : AEMeasurable X P) (hε_meas : AEMeasurable ε P)
    (hindep : IndepFun X ε P) {r v : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hε_mean : ∫ ω, ε ω ∂P = 1) (hε_sq : ∫ ω, ε ω ^ 2 ∂P = v)
    (hμ : 0 < ∫ ω, X ω ∂P) (hs : 0 < Var[X; P])
    (h_exp1 : ∀ τ > 0, ∫ ω, X ω * Real.exp (-(τ * X ω)) ∂P =
      (∫ ω, X ω ∂P) /
        (1 + τ * gammaScale (∫ ω, X ω ∂P) Var[X; P]) ^
          (gammaShape (∫ ω, X ω ∂P) Var[X; P] + 1))
    (h_exp2 : ∀ τ > 0, ∫ ω, X ω ^ 2 * Real.exp (-(τ * X ω)) ∂P =
      ((∫ ω, X ω ∂P) ^ 2 + Var[X; P]) /
        (1 + τ * gammaScale (∫ ω, X ω ∂P) Var[X; P]) ^
          (gammaShape (∫ ω, X ω ∂P) Var[X; P] + 2)) :
    ∫ ω, rickerStep r (X ω) (ε ω) ∂P = closureMean r (∫ ω, X ω ∂P) Var[X; P] ∧
      Var[fun ω ↦ rickerStep r (X ω) (ε ω); P] =
        closureVar r v (∫ ω, X ω ∂P) Var[X; P] := by
  let μ := ∫ ω, X ω ∂P
  let s := Var[X; P]
  have h1r : 0 < 1 + r * gammaScale μ s := by
    have hmul : 0 < r * gammaScale μ s := mul_pos hr (gammaScale_pos hμ hs)
    linarith
  have h2r : 0 < 1 + 2 * r * gammaScale μ s := by
    have hmul : 0 < 2 * r * gammaScale μ s :=
      mul_pos (mul_pos two_pos hr) (gammaScale_pos hμ hs)
    linarith
  have h_exp1_r := h_exp1 r hr
  have h_exp2_2r := h_exp2 (2 * r) (mul_pos two_pos hr)
  have hrhs1_pos :
      0 < μ / (1 + r * gammaScale μ s) ^ (gammaShape μ s + 1) :=
    div_pos hμ (Real.rpow_pos_of_pos h1r _)
  have hrhs2_pos :
      0 < (μ ^ 2 + s) / (1 + 2 * r * gammaScale μ s) ^ (gammaShape μ s + 2) :=
    div_pos (add_pos (sq_pos_of_pos hμ) hs) (Real.rpow_pos_of_pos h2r _)
  have hv_pos : 0 < v := zero_lt_one.trans hv
  have hint_exp1 : Integrable (fun ω ↦ X ω * Real.exp (-(r * X ω))) P :=
    integrable_of_integral_ne_zero hrhs1_pos.ne' h_exp1_r
  have hint_ε : Integrable ε P := integrable_of_integral_ne_zero one_ne_zero hε_mean
  have hint_exp2 : Integrable (fun ω ↦ X ω ^ 2 * Real.exp (-(2 * r * X ω))) P :=
    integrable_of_integral_ne_zero hrhs2_pos.ne' h_exp2_2r
  have hint_ε_sq : Integrable (fun ω ↦ ε ω ^ 2) P :=
    integrable_of_integral_ne_zero hv_pos.ne' hε_sq
  have hind1 :
      IndepFun (fun ω ↦ X ω * Real.exp (-(r * X ω))) ε P :=
    hindep.comp (φ := fun x : ℝ ↦ x * Real.exp (-(r * x))) (ψ := id)
      (by fun_prop) measurable_id
  have hind2 :
      IndepFun (fun ω ↦ X ω ^ 2 * Real.exp (-(2 * r * X ω))) (fun ω ↦ ε ω ^ 2) P :=
    hindep.comp (φ := fun x : ℝ ↦ x ^ 2 * Real.exp (-(2 * r * x))) (ψ := fun e : ℝ ↦ e ^ 2)
      (by fun_prop) (by fun_prop)
  have hmeas_exp1 : AEStronglyMeasurable (fun ω ↦ X ω * Real.exp (-(r * X ω))) P :=
    (hX_meas.mul ((hX_meas.const_mul r).neg.exp)).aestronglyMeasurable
  have hmeas_exp2 : AEStronglyMeasurable (fun ω ↦ X ω ^ 2 * Real.exp (-(2 * r * X ω))) P :=
    ((hX_meas.pow_const 2).mul ((hX_meas.const_mul (2 * r)).neg.exp)).aestronglyMeasurable
  have hmeas_ε_sq : AEStronglyMeasurable (fun ω ↦ ε ω ^ 2) P :=
    (hε_meas.pow_const 2).aestronglyMeasurable
  have hmean :
      ∫ ω, rickerStep r (X ω) (ε ω) ∂P = closureMean r μ s := by
    calc
      ∫ ω, rickerStep r (X ω) (ε ω) ∂P
          = ∫ ω, Real.exp r * ((X ω * Real.exp (-(r * X ω))) * ε ω) ∂P := by
              refine integral_congr_ae (ae_of_all P fun ω ↦ rickerStep_factor r (X ω) (ε ω))
      _ = Real.exp r * ∫ ω, (X ω * Real.exp (-(r * X ω))) * ε ω ∂P :=
            integral_const_mul _ _
      _ = Real.exp r * ((∫ ω, X ω * Real.exp (-(r * X ω)) ∂P) * ∫ ω, ε ω ∂P) := by
            rw [hind1.integral_fun_mul_eq_mul_integral hmeas_exp1 hε_meas.aestronglyMeasurable]
      _ = closureMean r μ s := by
            rw [h_exp1_r, hε_mean, mul_one, closureMean_def]
  have hstep_sq_int :
      Integrable (fun ω ↦ rickerStep r (X ω) (ε ω) ^ 2) P := by
    have hmul_int :
        Integrable (fun ω ↦ (X ω ^ 2 * Real.exp (-(2 * r * X ω))) * ε ω ^ 2) P :=
      hind2.integrable_mul hint_exp2 hint_ε_sq
    have heq :
        (fun ω ↦ rickerStep r (X ω) (ε ω) ^ 2) =
          fun ω ↦ Real.exp (2 * r) * ((X ω ^ 2 * Real.exp (-(2 * r * X ω))) * ε ω ^ 2) := by
      ext ω
      exact rickerStep_sq_factor r (X ω) (ε ω)
    rw [heq]
    exact hmul_int.const_mul _
  have hstep_meas :
      AEStronglyMeasurable (fun ω ↦ rickerStep r (X ω) (ε ω)) P := by
    have hae : AEMeasurable (fun ω ↦ rickerStep r (X ω) (ε ω)) P := by
      simp only [rickerStep_def]
      exact (hX_meas.mul (((aemeasurable_const.sub hX_meas).const_mul r).exp)).mul hε_meas
    exact hae.aestronglyMeasurable
  have hmemLp : MemLp (fun ω ↦ rickerStep r (X ω) (ε ω)) 2 P :=
    (memLp_two_iff_integrable_sq hstep_meas).2 hstep_sq_int
  have hsecond :
      ∫ ω, rickerStep r (X ω) (ε ω) ^ 2 ∂P =
        v * Real.exp (2 * r) *
          ((μ ^ 2 + s) / (1 + 2 * r * gammaScale μ s) ^ (gammaShape μ s + 2)) := by
    calc
      ∫ ω, rickerStep r (X ω) (ε ω) ^ 2 ∂P
          = ∫ ω, Real.exp (2 * r) * ((X ω ^ 2 * Real.exp (-(2 * r * X ω))) * ε ω ^ 2) ∂P := by
              refine integral_congr_ae (ae_of_all P fun ω ↦ rickerStep_sq_factor r (X ω) (ε ω))
      _ = Real.exp (2 * r) * ∫ ω, (X ω ^ 2 * Real.exp (-(2 * r * X ω))) * ε ω ^ 2 ∂P :=
            integral_const_mul _ _
      _ = Real.exp (2 * r) *
            ((∫ ω, X ω ^ 2 * Real.exp (-(2 * r * X ω)) ∂P) * ∫ ω, ε ω ^ 2 ∂P) := by
            rw [hind2.integral_fun_mul_eq_mul_integral hmeas_exp2 hmeas_ε_sq]
      _ = v * Real.exp (2 * r) *
            ((μ ^ 2 + s) / (1 + 2 * r * gammaScale μ s) ^ (gammaShape μ s + 2)) := by
            rw [h_exp2_2r, hε_sq]
            ring
  have hmean_sq :
      closureMean r μ s ^ 2 =
        Real.exp (2 * r) * (μ ^ 2 / (1 + r * gammaScale μ s) ^ (2 * (gammaShape μ s + 1))) := by
    rw [closureMean_def]
    have hexp2 : Real.exp r ^ 2 = Real.exp (2 * r) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow2 :
        ((1 + r * gammaScale μ s) ^ (gammaShape μ s + 1)) ^ 2 =
          (1 + r * gammaScale μ s) ^ (2 * (gammaShape μ s + 1)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul h1r.le]
      congr 1
      ring
    rw [mul_pow, div_pow, hexp2, hpow2]
  have hvar : Var[fun ω ↦ rickerStep r (X ω) (ε ω); P] = closureVar r v μ s := by
    rw [variance_eq_sub hmemLp]
    simp only [Pi.pow_apply]
    rw [hsecond, hmean, hmean_sq, closureVar_def]
  exact ⟨hmean, hvar⟩

/-- Explicit `(μ, s)`-parameterized form of `gamma_moment_closure_equations`. -/
theorem gamma_moment_closure_equations_of_mean_var
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : Ω → ℝ} (hX_meas : AEMeasurable X P) (hε_meas : AEMeasurable ε P)
    (hindep : IndepFun X ε P) {r v μ s : ℝ} (hr : 0 < r) (hv : 1 < v) (hμ : 0 < μ) (hs : 0 < s)
    (hε_mean : ∫ ω, ε ω ∂P = 1) (hε_sq : ∫ ω, ε ω ^ 2 ∂P = v)
    (hX_mean : ∫ ω, X ω ∂P = μ) (hX_var : Var[X; P] = s)
    (h_exp1 : ∀ τ > 0, ∫ ω, X ω * Real.exp (-(τ * X ω)) ∂P =
      μ / (1 + τ * gammaScale μ s) ^ (gammaShape μ s + 1))
    (h_exp2 : ∀ τ > 0, ∫ ω, X ω ^ 2 * Real.exp (-(τ * X ω)) ∂P =
      (μ ^ 2 + s) / (1 + τ * gammaScale μ s) ^ (gammaShape μ s + 2)) :
    ∫ ω, rickerStep r (X ω) (ε ω) ∂P = closureMean r μ s ∧
      Var[fun ω ↦ rickerStep r (X ω) (ε ω); P] = closureVar r v μ s := by
  rw [← hX_mean] at hμ h_exp1 h_exp2 ⊢
  rw [← hX_var] at hs h_exp1 h_exp2 ⊢
  exact gamma_moment_closure_equations hX_meas hε_meas hindep hr hv hε_mean hε_sq
    hμ hs h_exp1 h_exp2

/-- Sequence-step corollary for a stochastic Ricker trajectory
`X (n + 1) = rickerStep r (X n) (ε n)`: at any step `n` where `X n` and `ε n` are independent
with `E[ε n] = 1`, `E[(ε n)²] = v > 1`, and `X n` satisfies the Gamma moment-closure exponential
identities, the mean--variance pair updates by `closureMap r v`. -/
theorem gamma_moment_closure_trajectory
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : ℕ → Ω → ℝ} {r v : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hstep : ∀ k ω, X (k + 1) ω = rickerStep r (X k ω) (ε k ω))
    (n : ℕ) (hX_meas : AEMeasurable (X n) P) (hε_meas : AEMeasurable (ε n) P)
    (hindep : IndepFun (X n) (ε n) P)
    (hε_mean : ∫ ω, ε n ω ∂P = 1) (hε_sq : ∫ ω, ε n ω ^ 2 ∂P = v)
    (hμ : 0 < ∫ ω, X n ω ∂P) (hs : 0 < Var[X n; P])
    (h_exp1 : ∀ τ > 0, ∫ ω, X n ω * Real.exp (-(τ * X n ω)) ∂P =
      (∫ ω, X n ω ∂P) /
        (1 + τ * gammaScale (∫ ω, X n ω ∂P) Var[X n; P]) ^
          (gammaShape (∫ ω, X n ω ∂P) Var[X n; P] + 1))
    (h_exp2 : ∀ τ > 0, ∫ ω, X n ω ^ 2 * Real.exp (-(τ * X n ω)) ∂P =
      ((∫ ω, X n ω ∂P) ^ 2 + Var[X n; P]) /
        (1 + τ * gammaScale (∫ ω, X n ω ∂P) Var[X n; P]) ^
          (gammaShape (∫ ω, X n ω ∂P) Var[X n; P] + 2)) :
    (∫ ω, X (n + 1) ω ∂P, Var[X (n + 1); P]) =
      closureMap r v (∫ ω, X n ω ∂P, Var[X n; P]) := by
  have hfn : X (n + 1) = fun ω ↦ rickerStep r (X n ω) (ε n ω) := funext (hstep n)
  obtain ⟨hm, hv'⟩ :=
    gamma_moment_closure_equations hX_meas hε_meas hindep hr hv hε_mean hε_sq hμ hs h_exp1 h_exp2
  rw [hfn, closureMap_apply, hm, hv']

/-! ### Section 4: Deterministic Ricker Limit as Variance Vanishes -/

private lemma tendsto_log_one_add_div_nhdsNE_zero :
    Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.log 1 1 := by
    simpa only [inv_one] using Real.hasDerivAt_log one_ne_zero
  have hslope : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hadd : Tendsto (fun u : ℝ ↦ 1 + u) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Tendsto (fun u : ℝ ↦ (1 : ℝ) + u) (𝓝 (0 : ℝ)) (𝓝 ((1 : ℝ) + 0)) :=
        (continuous_const_add (1 : ℝ)).tendsto 0
      rw [add_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  refine (hslope.comp hadd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u _
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, Real.log_one, sub_zero,
    div_eq_mul_inv]

private lemma tendsto_one_add_mul_gammaScale_rpow {c m μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    Tendsto
      (fun p : ℝ × ℝ ↦ (1 + c * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + m))
      (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 (Real.exp (c * μ₀))) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, add_zero, Real.one_rpow, Real.exp_zero]
    exact tendsto_const_nhds (x := (1 : ℝ))
  · have hμ_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 μ₀ ×ˢ 𝓝[>] 0, 0 < p.1 :=
      tendsto_fst.eventually (isOpen_Ioi.mem_nhds hμ₀)
    have hs_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 μ₀ ×ˢ 𝓝[>] 0, 0 < p.2 :=
      tendsto_snd.eventually self_mem_nhdsWithin
    have hu_tendsto :
        Tendsto (fun p : ℝ × ℝ ↦ c * (p.2 / p.1)) (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have hfst : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 μ₀) :=
        tendsto_fst
      have hsnd : Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 0) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_snd
      simpa [zero_div, mul_zero] using tendsto_const_nhds.mul (hsnd.div hfst hμ₀.ne')
    have hu_nhdsNE :
        Tendsto (fun p : ℝ × ℝ ↦ c * (p.2 / p.1)) (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, ?_⟩
      filter_upwards [hμ_ev, hs_ev] with p hμp hsp
      exact mul_ne_zero hc (div_ne_zero hsp.ne' hμp.ne')
    have hbase_pos :
        ∀ᶠ p : ℝ × ℝ in 𝓝 μ₀ ×ˢ 𝓝[>] 0, 0 < 1 + c * gammaScale p.1 p.2 := by
      filter_upwards [hu_tendsto.eventually (isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < 0))]
        with p hp
      rw [gammaScale_def]
      linarith
    have hlog_ratio :
        Tendsto (fun p : ℝ × ℝ ↦ Real.log (1 + c * (p.2 / p.1)) / (c * (p.2 / p.1)))
          (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 1) :=
      tendsto_log_one_add_div_nhdsNE_zero.comp hu_nhdsNE
    have hmain_arg :
        Tendsto (fun p : ℝ × ℝ ↦ gammaShape p.1 p.2 * Real.log (1 + c * gammaScale p.1 p.2))
          (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 (c * μ₀)) := by
      have hmul :
          Tendsto
            (fun p : ℝ × ℝ ↦
              (c * p.1) * (Real.log (1 + c * (p.2 / p.1)) / (c * (p.2 / p.1))))
            (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 ((c * μ₀) * 1)) :=
        (tendsto_const_nhds.mul tendsto_fst).mul hlog_ratio
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hμ_ev, hs_ev] with p hμp hsp
      rw [gammaShape_def, gammaScale_def]
      field_simp [hμp.ne', hsp.ne', hc]
    have hrem_arg :
        Tendsto (fun p : ℝ × ℝ ↦ m * Real.log (1 + c * gammaScale p.1 p.2))
          (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun p : ℝ × ℝ ↦ 1 + c * gammaScale p.1 p.2) (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 1) := by
        simpa [gammaScale_def] using tendsto_const_nhds.add hu_tendsto
      have hlog :
          Tendsto (fun p : ℝ × ℝ ↦ Real.log (1 + c * gammaScale p.1 p.2))
            (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa using tendsto_const_nhds.mul hlog
    have hexp_arg :
        Tendsto (fun p : ℝ × ℝ ↦ (gammaShape p.1 p.2 + m) * Real.log (1 + c * gammaScale p.1 p.2))
          (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 (c * μ₀)) := by
      simpa [add_mul, add_zero] using hmain_arg.add hrem_arg
    refine (Real.continuous_exp.tendsto (c * μ₀) |>.comp hexp_arg).congr' ?_
    filter_upwards [hbase_pos] with p hp
    simp only [Function.comp_apply, Real.rpow_def_of_pos hp, mul_comm]

/-- Deterministic Ricker limit for the closure mean `closureMean r μ s` as `(μ, s) → (μ₀, 0⁺)`. -/
theorem tendsto_closureMean_det_limit {r μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    Tendsto (fun p : ℝ × ℝ ↦ closureMean r p.1 p.2) (𝓝 μ₀ ×ˢ 𝓝[>] 0)
      (𝓝 (deterministicRicker r μ₀)) := by
  have hden := tendsto_one_add_mul_gammaScale_rpow (c := r) (m := 1) hμ₀
  have hfrac :
      Tendsto
        (fun p : ℝ × ℝ ↦ p.1 / (1 + r * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 1))
        (𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 (μ₀ / Real.exp (r * μ₀))) :=
    tendsto_fst.div hden (Real.exp_ne_zero _)
  have hlim := (tendsto_const_nhds (x := Real.exp r)).mul hfrac
  have heq : Real.exp r * (μ₀ / Real.exp (r * μ₀)) = deterministicRicker r μ₀ := by
    rw [deterministicRicker_def, div_eq_mul_inv, ← Real.exp_neg, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [heq] at hlim
  simpa only [closureMean_def] using hlim

/-- Deterministic zero-variance limit for `closureVar r v μ s` as `(v, μ, s) → (1, μ₀, 0⁺)`. -/
theorem tendsto_closureVar_det_limit {r μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    Tendsto (fun q : ℝ × ℝ × ℝ ↦ closureVar r q.1 q.2.1 q.2.2) (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0)
      (𝓝 0) := by
  have hv : Tendsto (fun q : ℝ × ℝ × ℝ ↦ q.1) (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 1) := tendsto_fst
  have hp : Tendsto (fun q : ℝ × ℝ × ℝ ↦ q.2) (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 μ₀ ×ˢ 𝓝[>] 0) :=
    tendsto_snd
  have hμ : Tendsto (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 μ₀) :=
    tendsto_fst.comp hp
  have hs : Tendsto (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp (tendsto_snd.comp hp)
  have hden2 :
      Tendsto
        (fun q : ℝ × ℝ × ℝ ↦
          (1 + 2 * r * gammaScale q.2.1 q.2.2) ^ (gammaShape q.2.1 q.2.2 + 2))
        (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 (Real.exp (2 * r * μ₀))) := by
    simpa only [Function.comp_def, mul_assoc] using
      (tendsto_one_add_mul_gammaScale_rpow (c := 2 * r) (m := 2) hμ₀).comp hp
  have hden1_base :
      Tendsto
        (fun q : ℝ × ℝ × ℝ ↦
          (1 + r * gammaScale q.2.1 q.2.2) ^ (gammaShape q.2.1 q.2.2 + 1))
        (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 (Real.exp (r * μ₀))) :=
    (tendsto_one_add_mul_gammaScale_rpow (c := r) (m := 1) hμ₀).comp hp
  have hden1 :
      Tendsto
        (fun q : ℝ × ℝ × ℝ ↦
          (1 + r * gammaScale q.2.1 q.2.2) ^ (2 * (gammaShape q.2.1 q.2.2 + 1)))
        (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 (Real.exp (2 * r * μ₀))) := by
    have hsq :
        Tendsto
          (fun q : ℝ × ℝ × ℝ ↦
            ((1 + r * gammaScale q.2.1 q.2.2) ^ (gammaShape q.2.1 q.2.2 + 1)) ^ 2)
          (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 (Real.exp (r * μ₀) ^ 2)) :=
      hden1_base.pow 2
    have hexp : Real.exp (r * μ₀) ^ 2 = Real.exp (2 * r * μ₀) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp] at hsq
    have hbase_pos :
        ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0, 0 ≤ 1 + r * gammaScale q.2.1 q.2.2 := by
      have h1 : Tendsto (fun q : ℝ × ℝ × ℝ ↦ 1 + r * gammaScale q.2.1 q.2.2)
          (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0) (𝓝 1) := by
        simpa [gammaScale_def] using
          tendsto_const_nhds.add (tendsto_const_nhds.mul (hs.div hμ hμ₀.ne'))
      exact h1.eventually (isOpen_Ioi.mem_nhds zero_lt_one) |>.mono fun _ h ↦ h.le
    refine hsq.congr' ?_
    filter_upwards [hbase_pos] with q hq
    rw [← Real.rpow_two, ← Real.rpow_mul hq]
    congr 1
    ring
  have hterm1 :
      Tendsto
        (fun q : ℝ × ℝ × ℝ ↦
          q.1 * Real.exp (2 * r) *
            ((q.2.1 ^ 2 + q.2.2) /
              (1 + 2 * r * gammaScale q.2.1 q.2.2) ^ (gammaShape q.2.1 q.2.2 + 2)))
        (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0)
        (𝓝 (1 * Real.exp (2 * r) * ((μ₀ ^ 2 + 0) / Real.exp (2 * r * μ₀)))) :=
    (hv.mul tendsto_const_nhds).mul (((hμ.pow 2).add hs).div hden2 (Real.exp_ne_zero _))
  have hterm2 :
      Tendsto
        (fun q : ℝ × ℝ × ℝ ↦
          Real.exp (2 * r) *
            (q.2.1 ^ 2 / (1 + r * gammaScale q.2.1 q.2.2) ^ (2 * (gammaShape q.2.1 q.2.2 + 1))))
        (𝓝 1 ×ˢ 𝓝 μ₀ ×ˢ 𝓝[>] 0)
        (𝓝 (Real.exp (2 * r) * (μ₀ ^ 2 / Real.exp (2 * r * μ₀)))) :=
    tendsto_const_nhds.mul ((hμ.pow 2).div hden1 (Real.exp_ne_zero _))
  have hdiff := hterm1.sub hterm2
  have hzero :
      1 * Real.exp (2 * r) * ((μ₀ ^ 2 + 0) / Real.exp (2 * r * μ₀)) -
          Real.exp (2 * r) * (μ₀ ^ 2 / Real.exp (2 * r * μ₀)) = 0 := by
    ring
  rw [hzero] at hdiff
  simpa only [closureVar_def] using hdiff

/-- Sequence form of the deterministic Ricker mean limit: as `μ n → μ₀ > 0` and `s n → 0⁺`,
`closureMean r (μ n) (s n) → deterministicRicker r μ₀`. -/
theorem tendsto_closureMean_seq_det_limit {r μ₀ : ℝ} {μ s : ℕ → ℝ} (hμ₀ : 0 < μ₀)
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hs_pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ closureMean r (μ n) (s n)) atTop (𝓝 (deterministicRicker r μ₀)) := by
  have hs_gt : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hs_pos⟩
  exact (tendsto_closureMean_det_limit hμ₀).comp (hμ.prodMk hs_gt)

/-- Sequence form of the asymptotic proximity
`closureMean r (μ n) (s n) - deterministicRicker r (μ n) → 0`. -/
theorem tendsto_closureMean_sub_deterministicRicker_seq {r μ₀ : ℝ} {μ s : ℕ → ℝ} (hμ₀ : 0 < μ₀)
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hs_pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ closureMean r (μ n) (s n) - deterministicRicker r (μ n)) atTop (𝓝 0) := by
  have h1 := tendsto_closureMean_seq_det_limit (r := r) hμ₀ hμ hs_pos hs
  have h2 : Tendsto (fun n ↦ deterministicRicker r (μ n)) atTop (𝓝 (deterministicRicker r μ₀)) :=
    (continuous_deterministicRicker r).continuousAt.tendsto.comp hμ
  simpa only [sub_self] using h1.sub h2

/-- Sequence form of the deterministic zero-variance limit: as `μ n → μ₀ > 0`, `s n → 0⁺`, and
`v n → 1`, `closureVar r (v n) (μ n) (s n) → 0`. -/
theorem tendsto_closureVar_seq_det_limit {r μ₀ : ℝ} {μ s v : ℕ → ℝ} (hμ₀ : 0 < μ₀)
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hs_pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n ↦ closureVar r (v n) (μ n) (s n)) atTop (𝓝 0) := by
  have hs_gt : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hs_pos⟩
  exact (tendsto_closureVar_det_limit hμ₀).comp (hv.prodMk (hμ.prodMk hs_gt))

/-- Combined sequence form of the deterministic Ricker limit for the Gamma moment-closure system
as `μ n → μ₀ > 0`, `s n → 0⁺`, and `v n → 1`. -/
theorem tendsto_closure_seq_det_limit {r μ₀ : ℝ} {μ s v : ℕ → ℝ} (hμ₀ : 0 < μ₀)
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hs_pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n ↦ closureMean r (μ n) (s n)) atTop (𝓝 (deterministicRicker r μ₀)) ∧
      Tendsto (fun n ↦ closureMean r (μ n) (s n) - deterministicRicker r (μ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ closureVar r (v n) (μ n) (s n)) atTop (𝓝 0) :=
  ⟨tendsto_closureMean_seq_det_limit hμ₀ hμ hs_pos hs,
    tendsto_closureMean_sub_deterministicRicker_seq hμ₀ hμ hs_pos hs,
    tendsto_closureVar_seq_det_limit hμ₀ hμ hs_pos hs hv⟩

end

end Papers.arxiv_2601_20523
