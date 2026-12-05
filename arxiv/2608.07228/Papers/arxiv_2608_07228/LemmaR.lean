module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.Model
public import Papers.arxiv_2608_07228.FixedPointLaw
public import Papers.arxiv_2608_07228.DeployedCost
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Lemma R: Single-Mode, Bernstein, and Finite-Mixture Remainder Bounds

This module formalizes Appendix C (`\label{app:remainders}`, Lemma R) of Idil Gözel, *"Learning
Suffers More Than the Policy Class Under Partial Observability: A Closed-Form Analysis"*
(`arXiv:2608.07228v1`), under standard Lean axioms.

For the exogenous-disturbance variant with stationary Gaussian disturbance of completely monotone
autocovariance `C(τ) = ∫ e^{-γ τ} dμ(γ)` (`L = ∫ γ dμ(γ) < ∞`), the exact finite-`h` moments
`\hat{M}(κ, h)` and `\hat{X}(κ, h)` integrate the closed-form single-mode moments `unitModeM` and
`unitModeX` against the Bernstein representing measure `μ` plus the exact exploration terms.
Differentiating the single-mode closed forms at `γ h = 0` and bounding their deviations by
`min (D(κ) γ h) (B(κ))` yields Lemma R for single modes, arbitrary Bernstein measures, completely
monotone autocovariances via `TauCeti.bernsteinMeasure`, and finite exponential mixtures.

## Main declarations

* `Papers.«arxiv-2608.07228».unitZeroLag`, `unitPosProd`: smooth unit-mode shape functions.
* `unitModeM`, `unitModeCross`, `unitModeX`, `unitModeMDeriv`, `unitModeXDeriv`: exact finite-`h`
  unit-mode moments, lattice-sum connections to `expClosedSecondMoment` and `expIntervalCovPos`,
  exact `h = 0` derivatives, and uniform `O(h²)` Taylor remainders.
* `lemmaRSlopeM`, `lemmaRBoundM`, `lemmaRSlopeX`, `lemmaRBoundX`,
  `abs_unitModeM_sub_le`, `abs_unitModeX_sub_le`: explicit truncated single-mode Lemma R bounds.
* `bernsteinMhat`, `bernsteinXhat`, `abs_bernsteinMhat_sub_le`, `abs_bernsteinXhat_sub_le`,
  `abs_bernsteinMhat_sub_le_of_completelyMonotone`,
  `abs_bernsteinXhat_sub_le_of_completelyMonotone`, `exists_uniform_bernsteinMhat_bound`,
  `exists_uniform_bernsteinXhat_bound`: Lemma R for finite Bernstein measures and completely
  monotone autocovariances via `TauCeti.bernsteinMeasure`.
* `mixtureMhat`, `mixtureXhat`, `mixtureBernsteinMeasure`, `bernsteinMhat_mixtureBernsteinMeasure`,
  `bernsteinXhat_mixtureBernsteinMeasure`, `abs_mixtureMhat_sub_le`, `abs_mixtureXhat_sub_le`:
  finite exponential mixture moments and their Bernstein-measure representation.

## Source correspondence

* `\label{app:remainders}`, Lemma R: `unitModeM`, `unitModeCross`, `unitModeX`, `lemmaRSlopeM`,
  `lemmaRBoundM`, `lemmaRSlopeX`, `lemmaRBoundX`, `abs_unitModeM_sub_le`, `abs_unitModeX_sub_le`,
  `bernsteinMhat`, `bernsteinXhat`, `abs_bernsteinMhat_sub_le`, `abs_bernsteinXhat_sub_le`,
  `abs_bernsteinMhat_sub_le_of_completelyMonotone`,
  `abs_bernsteinXhat_sub_le_of_completelyMonotone`, `mixtureMhat`, `mixtureXhat`.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

/-! ### 1. Elementary Exponential Bounds and Unit-Mode Shape Functions -/

private lemma exp_neg_ge_one_sub {u : ℝ} : 1 - u ≤ Real.exp (-u) := by
  linarith [Real.add_one_le_exp (-u)]

private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert (h1.add h2).sub h3 using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hf_deriv t (interior_subset ht)).deriv]
        linarith [exp_neg_ge_one_sub (u := t)])
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [f] at h0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private lemma exp_neg_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (1 - t + t ^ 2 / 2 - Real.exp (-t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have hc : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
      convert (ha.add hb).sub hc using 1
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        linarith [exp_neg_le_quad (u := t) (interior_subset ht)])
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [g] at h0
  norm_num at h0
  linarith

private lemma abs_exp_sub_cubic_le_local {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 := by
  have hb := Real.exp_bound hx (n := 4) (by decide)
  have hsum :
      (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  exact hb.trans (by
    simpa [mul_one] using mul_le_mul_of_nonneg_left
      (show ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) ≤ 1 by norm_num [Nat.factorial])
      (by positivity : 0 ≤ |x| ^ 4))

private lemma abs_exp_sub_quad_le_local {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have hb := Real.exp_bound hx (n := 3) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  exact hb.trans (by
    simpa [mul_one] using mul_le_mul_of_nonneg_left
      (show ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) ≤ 1 by norm_num [Nat.factorial])
      (by positivity : 0 ≤ |x| ^ 3))

/-- Normalized zero-lag variance shape function `2 (u - 1 + e^{-u}) / u²` extended continuously
by `1` at `u = 0`. -/
noncomputable def unitZeroLag (u : ℝ) : ℝ :=
  if u = 0 then 1 else 2 * (u - 1 + Real.exp (-u)) / u ^ 2

theorem unitZeroLag_def (u : ℝ) :
    unitZeroLag u = if u = 0 then 1 else 2 * (u - 1 + Real.exp (-u)) / u ^ 2 := by rfl

@[simp]
theorem unitZeroLag_zero : unitZeroLag 0 = 1 := by
  simp [unitZeroLag_def]

/-- Normalized positive-lag product shape function `(1 - e^{-u})² / u²` extended continuously
by `1` at `u = 0`. -/
noncomputable def unitPosProd (u : ℝ) : ℝ :=
  if u = 0 then 1 else (1 - Real.exp (-u)) ^ 2 / u ^ 2

theorem unitPosProd_def (u : ℝ) :
    unitPosProd u = if u = 0 then 1 else (1 - Real.exp (-u)) ^ 2 / u ^ 2 := by rfl

@[simp]
theorem unitPosProd_zero : unitPosProd 0 = 1 := by
  simp [unitPosProd_def]

private lemma expPhiFactor_mul_exp_neg (γ h : ℝ) :
    expPhiFactor γ h * Real.exp (-γ * h) = (1 - Real.exp (-γ * h)) ^ 2 / (γ * h) ^ 2 := by
  rw [expPhiFactor_def, Real.cosh_eq, div_mul_eq_mul_div]
  congr 1
  have hcancel : Real.exp (γ * h) * Real.exp (-γ * h) = 1 := by
    rw [← Real.exp_add]; simp
  have hneg : Real.exp (-(γ * h)) = Real.exp (-γ * h) := by ring_nf
  rw [hneg]
  linear_combination hcancel

private lemma unitZeroLag_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ unitZeroLag u := by
  rw [unitZeroLag_def]
  split_ifs with h
  · positivity
  · have h1 : 0 ≤ u - 1 + Real.exp (-u) := by linarith [exp_neg_ge_one_sub (u := u)]
    positivity

private lemma unitZeroLag_le_one {u : ℝ} (hu : 0 ≤ u) : unitZeroLag u ≤ 1 := by
  rw [unitZeroLag_def]
  split_ifs with h
  · exact le_rfl
  · rw [div_le_one (sq_pos_of_ne_zero h)]
    linarith [exp_neg_le_quad hu]

private lemma one_sub_unitZeroLag_le_div_three {u : ℝ} (hu : 0 ≤ u) :
    1 - unitZeroLag u ≤ u / 3 := by
  rw [unitZeroLag_def]
  split_ifs with h
  · subst h; norm_num
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (sq_pos_of_pos hu_pos)]
    have hc := exp_neg_ge_cubic hu
    nlinarith

private lemma abs_unitZeroLag_sub_linear_le {u : ℝ} (hu : |u| ≤ 1) :
    |unitZeroLag u - (1 - u / 3)| ≤ 2 * u ^ 2 := by
  rw [unitZeroLag_def]
  split_ifs with h
  · subst h; norm_num
  · have h3 := abs_exp_sub_cubic_le_local (x := -u) (by simpa using hu)
    rw [abs_neg] at h3
    have halg : 2 * (u - 1 + Real.exp (-u)) / u ^ 2 - (1 - u / 3) =
        2 * (Real.exp (-u) - (1 + -u + (-u) ^ 2 / 2 + (-u) ^ 3 / 6)) / u ^ 2 := by
      field_simp [h]; ring
    rw [halg, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (sq_pos_of_ne_zero h)]
    calc 2 * |Real.exp (-u) - (1 + -u + (-u) ^ 2 / 2 + (-u) ^ 3 / 6)| / u ^ 2
        ≤ 2 * |u| ^ 4 / u ^ 2 := by gcongr
      _ = 2 * u ^ 2 := by
          have h4 : |u| ^ 4 = (u ^ 2) ^ 2 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
          rw [h4]; field_simp [h]

private lemma unitPosProd_nonneg (u : ℝ) : 0 ≤ unitPosProd u := by
  rw [unitPosProd_def]; split_ifs <;> positivity

private lemma unitPosProd_le_one {u : ℝ} (hu : 0 ≤ u) : unitPosProd u ≤ 1 := by
  rw [unitPosProd_def]
  split_ifs with h
  · exact le_rfl
  · rw [div_le_one (sq_pos_of_ne_zero h)]
    have h1 : 0 ≤ 1 - Real.exp (-u) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
    have h2 : 1 - Real.exp (-u) ≤ u := by linarith [exp_neg_ge_one_sub (u := u)]
    nlinarith

private lemma one_sub_unitPosProd_le {u : ℝ} (hu : 0 ≤ u) :
    1 - unitPosProd u ≤ u := by
  rw [unitPosProd_def]
  split_ifs with h
  · subst h; norm_num
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    set e₁ : ℝ := (1 - Real.exp (-u)) / u
    have he₁_nonneg : 0 ≤ e₁ :=
      div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]) hu
    have he₁_le_one : e₁ ≤ 1 :=
      (div_le_one hu_pos).mpr (by linarith [exp_neg_ge_one_sub (u := u)])
    have h1_sub : 1 - e₁ ≤ u / 2 := by
      rw [show 1 - e₁ = (u - (1 - Real.exp (-u))) / u by dsimp [e₁]; field_simp [hu_pos.ne']]
      rw [div_le_iff₀ hu_pos]
      linarith [exp_neg_le_quad hu]
    have hsq : (1 - Real.exp (-u)) ^ 2 / u ^ 2 = e₁ ^ 2 := by dsimp [e₁]; ring
    rw [hsq, show 1 - e₁ ^ 2 = (1 - e₁) * (1 + e₁) by ring]
    nlinarith

private lemma abs_unitPosProd_sub_linear_le {u : ℝ} (hu : |u| ≤ 1) :
    |unitPosProd u - (1 - u)| ≤ 5 * u ^ 2 := by
  rw [unitPosProd_def]
  split_ifs with h
  · subst h; norm_num
  · set e₁ : ℝ := (1 - Real.exp (-u)) / u
    have h2 := abs_exp_sub_quad_le_local (x := -u) (by simpa using hu)
    rw [abs_neg] at h2
    have hδ : |e₁ - (1 - u / 2)| ≤ u ^ 2 := by
      have halg : e₁ - (1 - u / 2) = -(Real.exp (-u) - (1 + -u + (-u) ^ 2 / 2)) / u := by
        dsimp [e₁]; field_simp [h]; ring
      rw [halg, abs_div, abs_neg]
      calc |Real.exp (-u) - (1 + -u + (-u) ^ 2 / 2)| / |u|
          ≤ |u| ^ 3 / |u| := by gcongr
        _ = u ^ 2 := by
            have hu0 : |u| ≠ 0 := abs_ne_zero.mpr h
            rw [show |u| ^ 3 = |u| ^ 2 * |u| by ring, mul_div_cancel_right₀ _ hu0, sq_abs]
    have hu_sq_le : u ^ 2 ≤ 1 := by
      have := mul_le_mul hu hu (abs_nonneg u) zero_le_one
      simpa [sq, sq_abs] using this
    have he₁_bound : |e₁ + (1 - u / 2)| ≤ 4 := by
      have h1 : |e₁ + (1 - u / 2)| = |(e₁ - (1 - u / 2)) + (2 - u)| := by ring_nf
      rw [h1]
      have h2u : |2 - u| ≤ 3 := by
        calc |2 - u| ≤ |2| + |u| := abs_sub 2 u
          _ ≤ 2 + 1 := by norm_num; linarith
          _ = 3 := by norm_num
      calc |(e₁ - (1 - u / 2)) + (2 - u)| ≤ |e₁ - (1 - u / 2)| + |2 - u| := abs_add_le _ _
        _ ≤ u ^ 2 + 3 := add_le_add hδ h2u
        _ ≤ 1 + 3 := by linarith
        _ = 4 := by norm_num
    have hdecomp : (1 - Real.exp (-u)) ^ 2 / u ^ 2 - (1 - u) =
        (e₁ - (1 - u / 2)) * (e₁ + (1 - u / 2)) + u ^ 2 / 4 := by
      dsimp [e₁]; field_simp [h]; ring
    rw [hdecomp]
    have hu4 : 0 ≤ u ^ 2 / 4 := by positivity
    calc |(e₁ - (1 - u / 2)) * (e₁ + (1 - u / 2)) + u ^ 2 / 4|
        ≤ |(e₁ - (1 - u / 2)) * (e₁ + (1 - u / 2))| + |u ^ 2 / 4| := abs_add_le _ _
      _ = |e₁ - (1 - u / 2)| * |e₁ + (1 - u / 2)| + u ^ 2 / 4 := by
          rw [abs_mul, abs_of_nonneg hu4]
      _ ≤ u ^ 2 * 4 + u ^ 2 / 4 := by
          gcongr
      _ ≤ 5 * u ^ 2 := by nlinarith [sq_nonneg u]

/-- Global continuity of `unitZeroLag`. -/
theorem continuous_unitZeroLag : Continuous unitZeroLag := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [ContinuousAt, unitZeroLag_zero]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨min 1 (ε / 3), lt_min one_pos (by positivity), fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    have hx1 : |x| ≤ 1 := (lt_of_lt_of_le hx (min_le_left _ _)).le
    have hx2 : |x| < ε / 3 := lt_of_lt_of_le hx (min_le_right _ _)
    have hsq : x ^ 2 ≤ |x| := by
      have := mul_le_mul_of_nonneg_left hx1 (abs_nonneg x)
      simpa [sq, sq_abs] using this
    rw [Real.dist_eq]
    have hlin := abs_unitZeroLag_sub_linear_le hx1
    calc |unitZeroLag x - 1| = |(unitZeroLag x - (1 - x / 3)) - x / 3| := by ring_nf
      _ ≤ |unitZeroLag x - (1 - x / 3)| + |x / 3| := abs_sub _ _
      _ ≤ 2 * x ^ 2 + |x| / 3 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3)]
          exact add_le_add hlin le_rfl
      _ ≤ 2 * |x| + |x| / 3 := by linarith
      _ < ε := by linarith
  · have h_ev : unitZeroLag =ᶠ[𝓝 u] fun t ↦ 2 * (t - 1 + Real.exp (-t)) / t ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hu] with t ht
      simp [unitZeroLag_def, ht]
    refine ContinuousAt.congr ?_ h_ev.symm
    exact ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).add
      (Real.continuous_exp.comp continuous_neg).continuousAt)).div (continuousAt_id.pow 2)
      (pow_ne_zero 2 hu))

/-- Global continuity of `unitPosProd`. -/
theorem continuous_unitPosProd : Continuous unitPosProd := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [ContinuousAt, unitPosProd_zero]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨min 1 (ε / 7), lt_min one_pos (by positivity), fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    have hx1 : |x| ≤ 1 := (lt_of_lt_of_le hx (min_le_left _ _)).le
    have hx2 : |x| < ε / 7 := lt_of_lt_of_le hx (min_le_right _ _)
    have hsq : x ^ 2 ≤ |x| := by
      have := mul_le_mul_of_nonneg_left hx1 (abs_nonneg x)
      simpa [sq, sq_abs] using this
    rw [Real.dist_eq]
    have hlin := abs_unitPosProd_sub_linear_le hx1
    calc |unitPosProd x - 1| = |(unitPosProd x - (1 - x)) - x| := by ring_nf
      _ ≤ |unitPosProd x - (1 - x)| + |x| := abs_sub _ _
      _ ≤ 5 * x ^ 2 + |x| := add_le_add hlin le_rfl
      _ ≤ 5 * |x| + |x| := by linarith
      _ < ε := by linarith
  · have h_ev : unitPosProd =ᶠ[𝓝 u] fun t ↦ (1 - Real.exp (-t)) ^ 2 / t ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hu] with t ht
      simp [unitPosProd_def, ht]
    refine ContinuousAt.congr ?_ h_ev.symm
    exact (((continuousAt_const.sub
      (Real.continuous_exp.comp continuous_neg).continuousAt).pow 2).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hu))

private lemma one_sub_mul_exp_neg_ge_min {κ u : ℝ} (hu : 0 ≤ u) :
    min κ (2 - κ) ≤ 1 - (1 - κ) * Real.exp (-u) := by
  have hb_pos : 0 ≤ Real.exp (-u) := Real.exp_nonneg _
  have hb_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have habs : |1 - κ| = 1 - min κ (2 - κ) := by
    by_cases h1 : κ ≤ 1
    · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    · push Not at h1
      rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  have h1 : (1 - κ) * Real.exp (-u) ≤ |1 - κ| * 1 := by
    calc (1 - κ) * Real.exp (-u) ≤ |1 - κ| * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hb_pos
      _ ≤ |1 - κ| * 1 := mul_le_mul_of_nonneg_left hb_le (abs_nonneg _)
  linarith

/-- Positivity of the geometric-series denominator `1 - (1 - κ) e^{-u}` for `κ ∈ (0, 2)` and
`u ≥ 0`. -/
theorem one_sub_mul_exp_neg_pos {κ u : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hu : 0 ≤ u) :
    0 < 1 - (1 - κ) * Real.exp (-u) :=
  lt_of_lt_of_le (lt_min hκ.1 (sub_pos.mpr hκ.2)) (one_sub_mul_exp_neg_ge_min hu)

/-! ### 2. Single Unit-Mode Moments, Lattice Sums, Derivatives, and `O(h²)` Remainders -/

/-- Normalized stationary second moment `\hat{M}_1(γ, κ, h)` for a single unit exponential mode
`C(τ) = e^{-γ |τ|}`, extended continuously by `1 / κ²` at `γ h = 0`. -/
noncomputable def unitModeM (γ κ h : ℝ) : ℝ :=
  if γ * h = 0 then 1 / κ ^ 2
  else
    expIntervalVarZero 1 γ h / (1 - (1 - κ) ^ 2) +
      2 * expPhiFactor γ h * (1 - κ) * Real.exp (-γ * h) /
        ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-γ * h)))

theorem unitModeM_def (γ κ h : ℝ) :
    unitModeM γ κ h =
      if γ * h = 0 then 1 / κ ^ 2
      else
        expIntervalVarZero 1 γ h / (1 - (1 - κ) ^ 2) +
          2 * expPhiFactor γ h * (1 - κ) * Real.exp (-γ * h) /
            ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-γ * h))) := by rfl

@[simp]
theorem unitModeM_zero_right (γ κ : ℝ) : unitModeM γ κ 0 = 1 / κ ^ 2 := by
  simp [unitModeM_def]

@[simp]
theorem unitModeM_zero_left (κ h : ℝ) : unitModeM 0 κ h = 1 / κ ^ 2 := by
  simp [unitModeM_def]

/-- Cross-covariance `E[v_n \bar{z}_n] / h` for a single unit exponential mode
`C(τ) = e^{-γ |τ|}`, extended continuously by `1 / κ` at `γ h = 0`. -/
noncomputable def unitModeCross (γ κ h : ℝ) : ℝ :=
  if γ * h = 0 then 1 / κ
  else expPhiFactor γ h * Real.exp (-γ * h) / (1 - (1 - κ) * Real.exp (-γ * h))

theorem unitModeCross_def (γ κ h : ℝ) :
    unitModeCross γ κ h =
      if γ * h = 0 then 1 / κ
      else expPhiFactor γ h * Real.exp (-γ * h) / (1 - (1 - κ) * Real.exp (-γ * h)) := by rfl

@[simp]
theorem unitModeCross_zero_right (γ κ : ℝ) : unitModeCross γ κ 0 = 1 / κ := by
  simp [unitModeCross_def]

@[simp]
theorem unitModeCross_zero_left (κ h : ℝ) : unitModeCross 0 κ h = 1 / κ := by
  simp [unitModeCross_def]

/-- Normalized lag-one cross-moment `\hat{X}_1(γ, κ, h) = (1 - κ) \hat{M}_1 + \text{cross}` for
a single unit exponential mode `C(τ) = e^{-γ |τ|}`. -/
noncomputable def unitModeX (γ κ h : ℝ) : ℝ :=
  (1 - κ) * unitModeM γ κ h + unitModeCross γ κ h

theorem unitModeX_def (γ κ h : ℝ) :
    unitModeX γ κ h = (1 - κ) * unitModeM γ κ h + unitModeCross γ κ h := by rfl

theorem unitModeX_zero_right {γ κ : ℝ} (hκ : κ ≠ 0) : unitModeX γ κ 0 = 1 / κ ^ 2 := by
  rw [unitModeX_def, unitModeM_zero_right, unitModeCross_zero_right]
  field_simp [hκ]; ring

theorem unitModeX_zero_left {κ h : ℝ} (hκ : κ ≠ 0) : unitModeX 0 κ h = 1 / κ ^ 2 := by
  rw [unitModeX_def, unitModeM_zero_left, unitModeCross_zero_left]
  field_simp [hκ]; ring

/-- Representation of `unitModeCross` via the smooth shape function `unitPosProd`. -/
theorem unitModeCross_eq_unitPosProd {γ κ h : ℝ} :
    unitModeCross γ κ h = unitPosProd (γ * h) / (1 - (1 - κ) * Real.exp (-γ * h)) := by
  rw [unitModeCross_def, unitPosProd_def]
  split_ifs with hu
  · rw [show -γ * h = -(γ * h) by ring, hu, neg_zero, Real.exp_zero, mul_one, sub_sub_cancel]
  · rw [expPhiFactor_mul_exp_neg, show -(γ * h) = -γ * h by ring]

/-- Representation of `unitModeM` via the smooth shape functions `unitZeroLag` and `unitPosProd`. -/
theorem unitModeM_eq_unitZeroLag_unitPosProd {γ κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    unitModeM γ κ h =
      unitZeroLag (γ * h) / (1 - (1 - κ) ^ 2) +
        2 * (1 - κ) * unitPosProd (γ * h) /
          ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-γ * h))) := by
  have hκ0 : κ ≠ 0 := hκ.1.ne'
  have h2κ : 2 - κ ≠ 0 := (sub_pos.mpr hκ.2).ne'
  rw [unitModeM_def, unitZeroLag_def, unitPosProd_def]
  split_ifs with hu
  · rw [show -γ * h = -(γ * h) by ring, hu, neg_zero, Real.exp_zero]
    simp only [mul_one, sub_sub_cancel]
    rw [show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]
    field_simp [hκ0, h2κ]; ring
  · rw [expIntervalVarZero_def, show -(γ * h) = -γ * h by ring]
    have hphi := expPhiFactor_mul_exp_neg γ h
    rw [one_mul]
    congr 1
    have hnum : 2 * expPhiFactor γ h * (1 - κ) * Real.exp (-γ * h) =
        2 * (1 - κ) * (expPhiFactor γ h * Real.exp (-γ * h)) := by ring
    rw [hnum, hphi]

/-- Connection between `unitModeM` and the closed-form deployed second moment
`expClosedSecondMoment` from `DeployedCost.lean`: for `γ > 0` and `h > 0`,
`h² * unitModeM γ κ h = expClosedSecondMoment 1 γ κ h`. -/
theorem sq_mul_unitModeM_eq_expClosedSecondMoment {γ κ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    h ^ 2 * unitModeM γ κ h = expClosedSecondMoment 1 γ κ h := by
  rw [unitModeM_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (mul_pos hγ hh).ne',
    expClosedSecondMoment_def]
  ring

/-- Connection between `unitModeCross` and the causal lattice covariance series: for `γ > 0`,
`h > 0`, and `κ ∈ (0, 2)`,
`∑' j : ℕ, (1 - κ)^j * expIntervalCovPos 1 γ h (j + 1) = unitModeCross γ κ h`. -/
theorem tsum_expIntervalCovPos_eq_unitModeCross {γ κ h : ℝ} (hγ : 0 < γ)
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 < h) :
    (∑' j : ℕ, (1 - κ) ^ j * expIntervalCovPos 1 γ h (j + 1)) = unitModeCross γ κ h := by
  have ha : |1 - κ| < 1 := abs_one_sub_loopGain_lt_one_iff.mpr hκ
  have hb_lt : Real.exp (-γ * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hab : |(1 - κ) * Real.exp (-γ * h)| < 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hb_lt.le (abs_nonneg _)).trans_lt (by simpa using ha)
  have hterm :
      (fun j : ℕ ↦ (1 - κ) ^ j * expIntervalCovPos 1 γ h (j + 1)) =
        fun j : ℕ ↦ (expPhiFactor γ h * Real.exp (-γ * h)) *
          ((1 - κ) * Real.exp (-γ * h)) ^ j := by
    ext j
    rw [expIntervalCovPos_def, one_mul, pow_succ', mul_pow]; ring
  rw [hterm, tsum_mul_left, (hasSum_geometric_of_abs_lt_one hab).tsum_eq,
    unitModeCross_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (mul_pos hγ hh).ne',
    div_eq_mul_inv]

/-- Exact derivative of `u ↦ unitModeM (u / h) κ h` with respect to `u = γ h` at `u = 0`. -/
noncomputable def unitModeMDeriv (κ : ℝ) : ℝ :=
  -(1 / (3 * κ * (2 - κ)) + 2 * (1 - κ) / (κ ^ 3 * (2 - κ)))

theorem unitModeMDeriv_def (κ : ℝ) :
    unitModeMDeriv κ = -(1 / (3 * κ * (2 - κ)) + 2 * (1 - κ) / (κ ^ 3 * (2 - κ))) := by rfl

/-- Exact derivative of `u ↦ unitModeX (u / h) κ h` with respect to `u = γ h` at `u = 0`. -/
noncomputable def unitModeXDeriv (κ : ℝ) : ℝ :=
  (1 - κ) * unitModeMDeriv κ - 1 / κ ^ 2

theorem unitModeXDeriv_def (κ : ℝ) :
    unitModeXDeriv κ = (1 - κ) * unitModeMDeriv κ - 1 / κ ^ 2 := by rfl

private lemma abs_unitModeCross_sub_linear_le {γ κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hu : |γ * h| ≤ min 1 (κ / 4)) :
    |unitModeCross γ κ h - (1 / κ - (γ * h) / κ ^ 2)| ≤
      (48 / κ ^ 3) * (γ * h) ^ 2 := by
  set u := γ * h
  have hu1 : |u| ≤ 1 := le_trans hu (min_le_left _ _)
  have huκ : |u| ≤ κ / 4 := le_trans hu (min_le_right _ _)
  have hκ_pos : 0 < κ := hκ.1
  have hb_quad : |Real.exp (-u) - (1 - u)| ≤ u ^ 2 := by
    rw [show Real.exp (-u) - (1 - u) = Real.exp (-u) - 1 - -u by ring]
    simpa using Real.abs_exp_sub_one_sub_id_le (x := -u) (by simpa using hu1)
  have h1mb : |1 - Real.exp (-u)| ≤ 2 * |u| := by
    have hsq : u ^ 2 ≤ |u| := by
      have := mul_le_mul_of_nonneg_left hu1 (abs_nonneg u)
      simpa [sq, sq_abs] using this
    calc |1 - Real.exp (-u)| = |u - (Real.exp (-u) - (1 - u))| := by ring_nf
      _ ≤ |u| + |Real.exp (-u) - (1 - u)| := abs_sub _ _
      _ ≤ |u| + u ^ 2 := add_le_add le_rfl hb_quad
      _ ≤ 2 * |u| := by linarith
  have hden_ge : κ / 2 ≤ 1 - (1 - κ) * Real.exp (-u) := by
    have ha_le : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
    have h1 : |(1 - κ) * (1 - Real.exp (-u))| ≤ 2 * |u| := by
      rw [abs_mul]
      calc |1 - κ| * |1 - Real.exp (-u)| ≤ 1 * (2 * |u|) :=
            mul_le_mul ha_le h1mb (abs_nonneg _) zero_le_one
        _ = 2 * |u| := one_mul _
    have h2 : 1 - (1 - κ) * Real.exp (-u) = κ + (1 - κ) * (1 - Real.exp (-u)) := by ring
    linarith [neg_abs_le ((1 - κ) * (1 - Real.exp (-u)))]
  have hden_pos : 0 < 1 - (1 - κ) * Real.exp (-u) := lt_of_lt_of_le (half_pos hκ_pos) hden_ge
  rw [unitModeCross_eq_unitPosProd, show -γ * h = -u by ring]
  have halg : unitPosProd u / (1 - (1 - κ) * Real.exp (-u)) - (1 / κ - u / κ ^ 2) =
      (κ ^ 2 * (unitPosProd u - (1 - u)) + (1 - κ) * u ^ 2 +
        (1 - κ) * (κ - u) * (Real.exp (-u) - (1 - u))) /
        (κ ^ 2 * (1 - (1 - κ) * Real.exp (-u))) := by
    field_simp [hκ_pos.ne', hden_pos.ne']; ring
  rw [halg, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hκ_pos) hden_pos)]
  have hκ2 : κ ^ 2 ≤ 4 := by nlinarith [hκ.1, hκ.2]
  have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
  have hκu : |κ - u| ≤ 3 := by
    calc |κ - u| ≤ |κ| + |u| := abs_sub κ u
      _ ≤ 2 + 1 := add_le_add (by rw [abs_of_pos hκ_pos]; exact hκ.2.le) hu1
      _ = 3 := by norm_num
  have hnum : |κ ^ 2 * (unitPosProd u - (1 - u)) + (1 - κ) * u ^ 2 +
      (1 - κ) * (κ - u) * (Real.exp (-u) - (1 - u))| ≤ 24 * u ^ 2 := by
    have hG := abs_unitPosProd_sub_linear_le hu1
    calc |κ ^ 2 * (unitPosProd u - (1 - u)) + (1 - κ) * u ^ 2 +
            (1 - κ) * (κ - u) * (Real.exp (-u) - (1 - u))|
        ≤ |κ ^ 2 * (unitPosProd u - (1 - u)) + (1 - κ) * u ^ 2| +
            |(1 - κ) * (κ - u) * (Real.exp (-u) - (1 - u))| := abs_add_le _ _
      _ ≤ |κ ^ 2 * (unitPosProd u - (1 - u))| + |(1 - κ) * u ^ 2| +
            |(1 - κ) * (κ - u) * (Real.exp (-u) - (1 - u))| := by
            linarith [abs_add_le (κ ^ 2 * (unitPosProd u - (1 - u))) ((1 - κ) * u ^ 2)]
      _ = κ ^ 2 * |unitPosProd u - (1 - u)| + |1 - κ| * u ^ 2 +
            |1 - κ| * |κ - u| * |Real.exp (-u) - (1 - u)| := by
            simp only [abs_mul, abs_of_nonneg (sq_nonneg κ), abs_of_nonneg (sq_nonneg u)]
      _ ≤ 4 * (5 * u ^ 2) + 1 * u ^ 2 + 1 * 3 * u ^ 2 := by
            gcongr
      _ = 24 * u ^ 2 := by ring
  calc |κ ^ 2 * (unitPosProd u - (1 - u)) + (1 - κ) * u ^ 2 +
          (1 - κ) * (κ - u) * (Real.exp (-u) - (1 - u))| /
          (κ ^ 2 * (1 - (1 - κ) * Real.exp (-u)))
      ≤ (24 * u ^ 2) / (κ ^ 2 * (κ / 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_left hden_ge (sq_nonneg κ))
    _ = (48 / κ ^ 3) * u ^ 2 := by field_simp [hκ_pos.ne']; ring

/-- Quantitative `O((γ h)²)` Taylor remainder bound for `unitModeM` valid on a two-sided
neighborhood `|γ h| ≤ min 1 (κ / 4)` for any `κ ∈ (0, 2)`. -/
theorem abs_unitModeM_sub_linear_le {γ κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hu : |γ * h| ≤ min 1 (κ / 4)) :
    |unitModeM γ κ h - (1 / κ ^ 2 + γ * h * unitModeMDeriv κ)| ≤
      (2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ))) * (γ * h) ^ 2 := by
  have hκ_pos : 0 < κ := hκ.1
  have h2κ_pos : 0 < 2 - κ := sub_pos.mpr hκ.2
  have hd_pos : 0 < 1 - (1 - κ) ^ 2 := by
    rw [show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]; positivity
  have hu1 : |γ * h| ≤ 1 := le_trans hu (min_le_left _ _)
  rw [unitModeM_eq_unitZeroLag_unitPosProd hκ]
  have hcross := unitModeCross_eq_unitPosProd (γ := γ) (κ := κ) (h := h)
  have halg :
      unitZeroLag (γ * h) / (1 - (1 - κ) ^ 2) +
          2 * (1 - κ) * unitPosProd (γ * h) /
            ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-γ * h))) -
          (1 / κ ^ 2 + γ * h * unitModeMDeriv κ) =
        (unitZeroLag (γ * h) - (1 - γ * h / 3)) / (κ * (2 - κ)) +
          2 * (1 - κ) / (κ * (2 - κ)) *
            (unitModeCross γ κ h - (1 / κ - γ * h / κ ^ 2)) := by
    rw [hcross, unitModeMDeriv_def, show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]
    have hden : 1 - (1 - κ) * Real.exp (-γ * h) ≠ 0 := by
      have hb_quad : |Real.exp (-(γ * h)) - (1 - γ * h)| ≤ (γ * h) ^ 2 := by
        rw [show Real.exp (-(γ * h)) - (1 - γ * h) = Real.exp (-(γ * h)) - 1 - -(γ * h) by ring]
        simpa using Real.abs_exp_sub_one_sub_id_le (x := -(γ * h)) (by simpa using hu1)
      have hsq : (γ * h) ^ 2 ≤ |γ * h| := by
        nlinarith [sq_abs (γ * h), abs_nonneg (γ * h), hu1]
      have h1mb : |1 - Real.exp (-(γ * h))| ≤ 2 * |γ * h| := by
        calc |1 - Real.exp (-(γ * h))| = |γ * h - (Real.exp (-(γ * h)) - (1 - γ * h))| := by
              ring_nf
          _ ≤ |γ * h| + |Real.exp (-(γ * h)) - (1 - γ * h)| := abs_sub _ _
          _ ≤ |γ * h| + (γ * h) ^ 2 := add_le_add le_rfl hb_quad
          _ ≤ 2 * |γ * h| := by linarith
      have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
      have hprod : |(1 - κ) * (1 - Real.exp (-(γ * h)))| ≤ 2 * |γ * h| := by
        rw [abs_mul]; nlinarith [abs_nonneg (1 - Real.exp (-(γ * h)))]
      have hge : κ / 2 ≤ 1 - (1 - κ) * Real.exp (-γ * h) := by
        rw [show -γ * h = -(γ * h) by ring]
        have hrew : 1 - (1 - κ) * Real.exp (-(γ * h)) =
            κ + (1 - κ) * (1 - Real.exp (-(γ * h))) := by ring
        linarith [neg_abs_le ((1 - κ) * (1 - Real.exp (-(γ * h)))),
          le_trans hu (min_le_right _ _)]
      linarith
    field_simp [hκ_pos.ne', h2κ_pos.ne', hden]; ring
  rw [halg]
  have hF := abs_unitZeroLag_sub_linear_le hu1
  have hH := abs_unitModeCross_sub_linear_le hκ hu
  have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
  calc |(unitZeroLag (γ * h) - (1 - γ * h / 3)) / (κ * (2 - κ)) +
          2 * (1 - κ) / (κ * (2 - κ)) * (unitModeCross γ κ h - (1 / κ - γ * h / κ ^ 2))|
      ≤ |(unitZeroLag (γ * h) - (1 - γ * h / 3)) / (κ * (2 - κ))| +
          |2 * (1 - κ) / (κ * (2 - κ)) * (unitModeCross γ κ h - (1 / κ - γ * h / κ ^ 2))| :=
        abs_add_le _ _
    _ = |unitZeroLag (γ * h) - (1 - γ * h / 3)| / (κ * (2 - κ)) +
          2 * |1 - κ| / (κ * (2 - κ)) * |unitModeCross γ κ h - (1 / κ - γ * h / κ ^ 2)| := by
        simp only [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos hκ_pos, abs_of_pos h2κ_pos]
    _ ≤ (2 * (γ * h) ^ 2) / (κ * (2 - κ)) +
          2 * 1 / (κ * (2 - κ)) * ((48 / κ ^ 3) * (γ * h) ^ 2) := by
        gcongr
    _ = (2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ))) * (γ * h) ^ 2 := by
        field_simp [hκ_pos.ne', h2κ_pos.ne']; ring

/-- Quantitative `O((γ h)²)` Taylor remainder bound for `unitModeX` valid on a two-sided
neighborhood `|γ h| ≤ min 1 (κ / 4)` for any `κ ∈ (0, 2)`. -/
theorem abs_unitModeX_sub_linear_le {γ κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hu : |γ * h| ≤ min 1 (κ / 4)) :
    |unitModeX γ κ h - (1 / κ ^ 2 + γ * h * unitModeXDeriv κ)| ≤
      (2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ)) + 48 / κ ^ 3) * (γ * h) ^ 2 := by
  have hM := abs_unitModeM_sub_linear_le hκ hu
  have hH := abs_unitModeCross_sub_linear_le hκ hu
  have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
  have hdecomp : unitModeX γ κ h - (1 / κ ^ 2 + γ * h * unitModeXDeriv κ) =
      (1 - κ) * (unitModeM γ κ h - (1 / κ ^ 2 + γ * h * unitModeMDeriv κ)) +
        (unitModeCross γ κ h - (1 / κ - γ * h / κ ^ 2)) := by
    rw [unitModeX_def, unitModeXDeriv_def]
    field_simp [hκ.1.ne']; ring
  rw [hdecomp]
  calc |(1 - κ) * (unitModeM γ κ h - (1 / κ ^ 2 + γ * h * unitModeMDeriv κ)) +
          (unitModeCross γ κ h - (1 / κ - γ * h / κ ^ 2))|
      ≤ |1 - κ| * |unitModeM γ κ h - (1 / κ ^ 2 + γ * h * unitModeMDeriv κ)| +
          |unitModeCross γ κ h - (1 / κ - γ * h / κ ^ 2)| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ 1 * ((2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ))) * (γ * h) ^ 2) +
          (48 / κ ^ 3) * (γ * h) ^ 2 := by
        gcongr
    _ = (2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ)) + 48 / κ ^ 3) * (γ * h) ^ 2 := by ring

private lemma hasDerivAt_zero_of_quadratic_rem {f : ℝ → ℝ} {f₀ d C : ℝ}
    (hf₀ : f 0 = f₀)
    (hrem : ∀ᶠ h in 𝓝 (0 : ℝ), |f h - (f₀ + d * h)| ≤ C * h ^ 2) :
    HasDerivAt f d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim : Tendsto (fun h : ℝ ↦ C * |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).mul
      (continuous_abs.tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hrem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne
  rw [Real.norm_eq_abs, smul_eq_mul, zero_add, hf₀,
    show h⁻¹ * (f h - f₀) - d = (f h - (f₀ + d * h)) / h by field_simp [hne']; ring,
    abs_div]
  calc |f h - (f₀ + d * h)| / |h|
      ≤ C * h ^ 2 / |h| := div_le_div_of_nonneg_right hh (abs_nonneg h)
    _ = C * |h| := by
        rw [← sq_abs h, sq, mul_div_assoc, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hne')]

/-- Exact derivative of `h ↦ unitModeM γ κ h` at `h = 0` for any `κ ∈ (0, 2)` and `γ : ℝ`. -/
theorem hasDerivAt_unitModeM_zero (γ : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt (fun h ↦ unitModeM γ κ h) (γ * unitModeMDeriv κ) 0 := by
  refine hasDerivAt_zero_of_quadratic_rem (unitModeM_zero_right γ κ)
    (C := (2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ))) * γ ^ 2) ?_
  have hε : 0 < min 1 (κ / 4) := lt_min one_pos (by linarith [hκ.1])
  have hcont : ContinuousAt (fun h : ℝ ↦ |γ * h|) 0 := by fun_prop
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), |γ * h| < min 1 (κ / 4) :=
    hcont.tendsto (Iio_mem_nhds (by simpa using hε))
  filter_upwards [hev] with h hh
  have hbound := abs_unitModeM_sub_linear_le (γ := γ) (h := h) hκ hh.le
  simpa [mul_assoc, mul_pow, mul_left_comm, mul_comm] using hbound

/-- Exact derivative of `h ↦ unitModeX γ κ h` at `h = 0` for any `κ ∈ (0, 2)` and `γ : ℝ`. -/
theorem hasDerivAt_unitModeX_zero (γ : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt (fun h ↦ unitModeX γ κ h) (γ * unitModeXDeriv κ) 0 := by
  refine hasDerivAt_zero_of_quadratic_rem (unitModeX_zero_right hκ.1.ne')
    (C := (2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ)) + 48 / κ ^ 3) * γ ^ 2) ?_
  have hε : 0 < min 1 (κ / 4) := lt_min one_pos (by linarith [hκ.1])
  have hcont : ContinuousAt (fun h : ℝ ↦ |γ * h|) 0 := by fun_prop
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), |γ * h| < min 1 (κ / 4) :=
    hcont.tendsto (Iio_mem_nhds (by simpa using hε))
  filter_upwards [hev] with h hh
  have hbound := abs_unitModeX_sub_linear_le (γ := γ) (h := h) hκ hh.le
  simpa [mul_assoc, mul_pow, mul_left_comm, mul_comm] using hbound

/-- Uniform `O(h²)` Taylor remainder bound for `unitModeM` and `unitModeX` on any compact interval
`[κ₁, κ₂] ⊂ (0, 2)`. -/
theorem exists_uniform_unitMode_quadratic_rem (γ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h : ℝ, |h| ≤ h₀ →
      |unitModeM γ κ h - (1 / κ ^ 2 + γ * h * unitModeMDeriv κ)| ≤ C * h ^ 2 ∧
      |unitModeX γ κ h - (1 / κ ^ 2 + γ * h * unitModeXDeriv κ)| ≤ C * h ^ 2 := by
  let h₀ : ℝ := min 1 (κ₁ / 4) / (|γ| + 1)
  have hh₀ : 0 < h₀ := div_pos (lt_min one_pos (by linarith)) (by positivity)
  let C : ℝ := (2 / (κ₁ * (2 - κ₂)) + 96 / (κ₁ ^ 4 * (2 - κ₂)) + 48 / κ₁ ^ 3) * γ ^ 2
  have h2κ₂ : 0 < 2 - κ₂ := sub_pos.mpr hκ₂
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨h₀, hh₀, C, hC, fun κ hκ h hh ↦ ?_⟩
  have hκ_Ioo : κ ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_of_lt_of_le hκ₁ hκ.1, lt_of_le_of_lt hκ.2 hκ₂⟩
  have h2κ_ge : 2 - κ₂ ≤ 2 - κ := by linarith [hκ.2]
  have hu : |γ * h| ≤ min 1 (κ / 4) := by
    rw [abs_mul]
    have h1 : |γ| * |h| ≤ (|γ| + 1) * h₀ :=
      mul_le_mul (by linarith) hh (abs_nonneg h) (by positivity)
    have h2 : (|γ| + 1) * h₀ = min 1 (κ₁ / 4) := by
      dsimp [h₀]; field_simp [(by positivity : |γ| + 1 ≠ 0)]
    have h3 : min 1 (κ₁ / 4) ≤ min 1 (κ / 4) := min_le_min_left 1 (by linarith [hκ.1])
    linarith
  have hM := abs_unitModeM_sub_linear_le (γ := γ) (h := h) hκ_Ioo hu
  have hX := abs_unitModeX_sub_linear_le (γ := γ) (h := h) hκ_Ioo hu
  have hcoefX : 2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ)) + 48 / κ ^ 3 ≤
      2 / (κ₁ * (2 - κ₂)) + 96 / (κ₁ ^ 4 * (2 - κ₂)) + 48 / κ₁ ^ 3 := by
    have h1 : 2 / (κ * (2 - κ)) ≤ 2 / (κ₁ * (2 - κ₂)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hκ.1 h2κ_ge h2κ₂.le hκ_Ioo.1.le)
    have h2 : 96 / (κ ^ 4 * (2 - κ)) ≤ 96 / (κ₁ ^ 4 * (2 - κ₂)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul (pow_le_pow_left₀ hκ₁.le hκ.1 4) h2κ_ge h2κ₂.le (by positivity))
    have h3 : 48 / κ ^ 3 ≤ 48 / κ₁ ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hκ₁.le hκ.1 3)
    linarith
  have hcoefM : 2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ)) ≤
      2 / (κ₁ * (2 - κ₂)) + 96 / (κ₁ ^ 4 * (2 - κ₂)) + 48 / κ₁ ^ 3 := by
    have : 0 ≤ 48 / κ ^ 3 := div_nonneg (by norm_num) (pow_nonneg hκ_Ioo.1.le 3)
    linarith
  have hγh : (γ * h) ^ 2 = γ ^ 2 * h ^ 2 := mul_pow γ h 2
  constructor
  · exact hM.trans (by rw [hγh]; dsimp [C]; nlinarith [sq_nonneg γ, sq_nonneg h])
  · exact hX.trans (by rw [hγh]; dsimp [C]; nlinarith [sq_nonneg γ, sq_nonneg h])

/-! ### 3. Concrete Lemma R for Single Modes, Bernstein Measures, and Finite Mixtures -/

/-- Explicit slope constant `D_M(κ)` in Lemma R for the second moment `\hat{M}`. -/
noncomputable def lemmaRSlopeM (κ : ℝ) : ℝ :=
  1 / (3 * κ * (2 - κ)) + 2 * (κ + 1) / (κ ^ 2 * (2 - κ) * min κ (2 - κ))

theorem lemmaRSlopeM_def (κ : ℝ) :
    lemmaRSlopeM κ =
      1 / (3 * κ * (2 - κ)) + 2 * (κ + 1) / (κ ^ 2 * (2 - κ) * min κ (2 - κ)) := by rfl

/-- Explicit truncation cap `B_M(κ)` in Lemma R for the second moment `\hat{M}`. -/
noncomputable def lemmaRBoundM (κ : ℝ) : ℝ :=
  1 / (κ * (2 - κ)) + 2 * (κ + 1) / (κ ^ 2 * (2 - κ) * min κ (2 - κ))

theorem lemmaRBoundM_def (κ : ℝ) :
    lemmaRBoundM κ =
      1 / (κ * (2 - κ)) + 2 * (κ + 1) / (κ ^ 2 * (2 - κ) * min κ (2 - κ)) := by rfl

/-- Explicit slope constant `D_X(κ)` in Lemma R for the lag-one cross-moment `\hat{X}`. -/
noncomputable def lemmaRSlopeX (κ : ℝ) : ℝ :=
  lemmaRSlopeM κ + (κ + 1) / (κ * min κ (2 - κ))

theorem lemmaRSlopeX_def (κ : ℝ) :
    lemmaRSlopeX κ = lemmaRSlopeM κ + (κ + 1) / (κ * min κ (2 - κ)) := by rfl

/-- Explicit truncation cap `B_X(κ)` in Lemma R for the lag-one cross-moment `\hat{X}`. -/
noncomputable def lemmaRBoundX (κ : ℝ) : ℝ :=
  lemmaRBoundM κ + (κ + 1) / (κ * min κ (2 - κ))

theorem lemmaRBoundX_def (κ : ℝ) :
    lemmaRBoundX κ = lemmaRBoundM κ + (κ + 1) / (κ * min κ (2 - κ)) := by rfl

/-- All four Lemma R constants are strictly positive on `(0, 2)`. -/
theorem lemmaRSlopeM_pos {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) : 0 < lemmaRSlopeM κ := by
  have h1 : 0 < κ := hκ.1
  have h2 : 0 < 2 - κ := sub_pos.mpr hκ.2
  have hm : 0 < min κ (2 - κ) := lt_min h1 h2
  rw [lemmaRSlopeM_def]; positivity

theorem lemmaRBoundM_pos {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) : 0 < lemmaRBoundM κ := by
  have h1 : 0 < κ := hκ.1
  have h2 : 0 < 2 - κ := sub_pos.mpr hκ.2
  have hm : 0 < min κ (2 - κ) := lt_min h1 h2
  rw [lemmaRBoundM_def]; positivity

theorem lemmaRSlopeX_pos {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) : 0 < lemmaRSlopeX κ := by
  have h1 : 0 < κ := hκ.1
  have hm : 0 < min κ (2 - κ) := lt_min h1 (sub_pos.mpr hκ.2)
  rw [lemmaRSlopeX_def]
  linarith [lemmaRSlopeM_pos hκ, (by positivity : 0 < (κ + 1) / (κ * min κ (2 - κ)))]

theorem lemmaRBoundX_pos {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) : 0 < lemmaRBoundX κ := by
  have h1 : 0 < κ := hκ.1
  have hm : 0 < min κ (2 - κ) := lt_min h1 (sub_pos.mpr hκ.2)
  rw [lemmaRBoundX_def]
  linarith [lemmaRBoundM_pos hκ, (by positivity : 0 < (κ + 1) / (κ * min κ (2 - κ)))]

/-- Continuity of `lemmaRSlopeM` on `(0, 2)`. -/
theorem continuousOn_lemmaRSlopeM : ContinuousOn lemmaRSlopeM (Set.Ioo (0 : ℝ) 2) := by
  have hfun : lemmaRSlopeM = fun κ ↦
      1 / (3 * κ * (2 - κ)) + 2 * (κ + 1) / (κ ^ 2 * (2 - κ) * min κ (2 - κ)) := by
    ext κ; exact lemmaRSlopeM_def κ
  rw [hfun]
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
      fun κ hκ ↦ mul_ne_zero (mul_ne_zero three_ne_zero hκ.1.ne') (sub_pos.mpr hκ.2).ne'
  · exact (continuousOn_const.mul (continuousOn_id.add continuousOn_const)).div
      (((continuousOn_id.pow 2).mul (continuousOn_const.sub continuousOn_id)).mul
        (continuous_id.min (continuous_const.sub continuous_id)).continuousOn)
      fun κ hκ ↦ mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hκ.1.ne') (sub_pos.mpr hκ.2).ne')
        (lt_min hκ.1 (sub_pos.mpr hκ.2)).ne'

/-- Continuity of `lemmaRSlopeX` on `(0, 2)`. -/
theorem continuousOn_lemmaRSlopeX : ContinuousOn lemmaRSlopeX (Set.Ioo (0 : ℝ) 2) := by
  have hfun : lemmaRSlopeX = fun κ ↦ lemmaRSlopeM κ + (κ + 1) / (κ * min κ (2 - κ)) := by
    ext κ; exact lemmaRSlopeX_def κ
  rw [hfun]
  refine continuousOn_lemmaRSlopeM.add ?_
  exact (continuousOn_id.add continuousOn_const).div
    (continuousOn_id.mul
      (continuous_id.min (continuous_const.sub continuous_id)).continuousOn)
    fun κ hκ ↦ mul_ne_zero hκ.1.ne' (lt_min hκ.1 (sub_pos.mpr hκ.2)).ne'

private lemma abs_unitModeCross_sub_le {γ κ h : ℝ} (hγ : 0 ≤ γ) (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hh : 0 ≤ h) :
    |unitModeCross γ κ h - 1 / κ| ≤ ((κ + 1) / (κ * min κ (2 - κ))) * min (γ * h) 1 := by
  set u := γ * h
  have hu : 0 ≤ u := mul_nonneg hγ hh
  have hm_pos : 0 < min κ (2 - κ) := lt_min hκ.1 (sub_pos.mpr hκ.2)
  have hden_ge : min κ (2 - κ) ≤ 1 - (1 - κ) * Real.exp (-u) := one_sub_mul_exp_neg_ge_min hu
  have hden_pos : 0 < 1 - (1 - κ) * Real.exp (-u) := lt_of_lt_of_le hm_pos hden_ge
  rw [unitModeCross_eq_unitPosProd, show -γ * h = -u by ring]
  have halg : unitPosProd u / (1 - (1 - κ) * Real.exp (-u)) - 1 / κ =
      (unitPosProd u - 1) / (1 - (1 - κ) * Real.exp (-u)) -
        (1 - κ) * (1 - Real.exp (-u)) / (κ * (1 - (1 - κ) * Real.exp (-u))) := by
    field_simp [hκ.1.ne', hden_pos.ne']; ring
  rw [halg]
  have hG_diff : |unitPosProd u - 1| ≤ min u 1 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [unitPosProd_le_one hu])]
    exact le_min (one_sub_unitPosProd_le hu) (by linarith [unitPosProd_nonneg u])
  have hb_diff : |1 - Real.exp (-u)| ≤ min u 1 := by
    rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)])]
    exact le_min (by linarith [exp_neg_ge_one_sub (u := u)]) (by linarith [Real.exp_pos (-u)])
  have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
  calc |(unitPosProd u - 1) / (1 - (1 - κ) * Real.exp (-u)) -
          (1 - κ) * (1 - Real.exp (-u)) / (κ * (1 - (1 - κ) * Real.exp (-u)))|
      ≤ |(unitPosProd u - 1) / (1 - (1 - κ) * Real.exp (-u))| +
          |(1 - κ) * (1 - Real.exp (-u)) / (κ * (1 - (1 - κ) * Real.exp (-u)))| := abs_sub _ _
    _ = |unitPosProd u - 1| / (1 - (1 - κ) * Real.exp (-u)) +
          |1 - κ| * |1 - Real.exp (-u)| / (κ * (1 - (1 - κ) * Real.exp (-u))) := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos hden_pos, abs_of_pos (mul_pos hκ.1 hden_pos)]
    _ ≤ min u 1 / min κ (2 - κ) + 1 * min u 1 / (κ * min κ (2 - κ)) := by
        refine add_le_add
          (div_le_div₀ (le_min hu zero_le_one) hG_diff hm_pos hden_ge)
          (div_le_div₀ (by positivity)
            (mul_le_mul ha1 hb_diff (abs_nonneg _) zero_le_one)
            (mul_pos hκ.1 hm_pos) (mul_le_mul_of_nonneg_left hden_ge hκ.1.le))
    _ = ((κ + 1) / (κ * min κ (2 - κ))) * min u 1 := by
        field_simp [hκ.1.ne', hm_pos.ne']

/-- **Single-mode Lemma R for `unitModeM`** (Appendix C): for all `γ ≥ 0`, `h ≥ 0`, and
`κ ∈ (0, 2)`, `|unitModeM γ κ h - 1 / κ²| ≤ min (lemmaRSlopeM κ * (γ * h)) (lemmaRBoundM κ)`. -/
theorem abs_unitModeM_sub_le {γ κ h : ℝ} (hγ : 0 ≤ γ) (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    |unitModeM γ κ h - 1 / κ ^ 2| ≤ min (lemmaRSlopeM κ * (γ * h)) (lemmaRBoundM κ) := by
  set u := γ * h
  have hu : 0 ≤ u := mul_nonneg hγ hh
  have hκ_pos : 0 < κ := hκ.1
  have h2κ_pos : 0 < 2 - κ := sub_pos.mpr hκ.2
  have hm_pos : 0 < min κ (2 - κ) := lt_min hκ_pos h2κ_pos
  have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
  have hcross := abs_unitModeCross_sub_le hγ hκ hh
  have hF_diff : |unitZeroLag u - 1| ≤ min (u / 3) 1 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [unitZeroLag_le_one hu])]
    exact le_min (one_sub_unitZeroLag_le_div_three hu) (by linarith [unitZeroLag_nonneg hu])
  have halg : unitModeM γ κ h - 1 / κ ^ 2 =
      (unitZeroLag u - 1) / (κ * (2 - κ)) +
        2 * (1 - κ) / (κ * (2 - κ)) * (unitModeCross γ κ h - 1 / κ) := by
    rw [unitModeM_eq_unitZeroLag_unitPosProd hκ, unitModeCross_eq_unitPosProd,
      show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]
    have hden := (one_sub_mul_exp_neg_pos hκ hu).ne'
    rw [show -γ * h = -u by ring]
    field_simp [hκ_pos.ne', h2κ_pos.ne', hden]; ring
  have htri : |unitModeM γ κ h - 1 / κ ^ 2| ≤
      |unitZeroLag u - 1| / (κ * (2 - κ)) +
        2 / (κ * (2 - κ)) * |unitModeCross γ κ h - 1 / κ| := by
    rw [halg]
    calc |(unitZeroLag u - 1) / (κ * (2 - κ)) +
            2 * (1 - κ) / (κ * (2 - κ)) * (unitModeCross γ κ h - 1 / κ)|
        ≤ |(unitZeroLag u - 1) / (κ * (2 - κ))| +
            |2 * (1 - κ) / (κ * (2 - κ)) * (unitModeCross γ κ h - 1 / κ)| := abs_add_le _ _
      _ = |unitZeroLag u - 1| / (κ * (2 - κ)) +
            2 * |1 - κ| / (κ * (2 - κ)) * |unitModeCross γ κ h - 1 / κ| := by
          simp only [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos hκ_pos, abs_of_pos h2κ_pos]
      _ ≤ |unitZeroLag u - 1| / (κ * (2 - κ)) +
            2 / (κ * (2 - κ)) * |unitModeCross γ κ h - 1 / κ| := by
          gcongr; linarith
  refine le_min ?_ ?_
  · refine htri.trans ?_
    have h1 : |unitZeroLag u - 1| ≤ u / 3 := hF_diff.trans (min_le_left _ _)
    have h2 : |unitModeCross γ κ h - 1 / κ| ≤ ((κ + 1) / (κ * min κ (2 - κ))) * u :=
      hcross.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    calc |unitZeroLag u - 1| / (κ * (2 - κ)) +
            2 / (κ * (2 - κ)) * |unitModeCross γ κ h - 1 / κ|
        ≤ (u / 3) / (κ * (2 - κ)) +
            2 / (κ * (2 - κ)) * (((κ + 1) / (κ * min κ (2 - κ))) * u) := by gcongr
      _ = lemmaRSlopeM κ * u := by
          rw [lemmaRSlopeM_def]; field_simp [hκ_pos.ne', h2κ_pos.ne', hm_pos.ne']
  · refine htri.trans ?_
    have h1 : |unitZeroLag u - 1| ≤ 1 := hF_diff.trans (min_le_right _ _)
    have h2 : |unitModeCross γ κ h - 1 / κ| ≤ (κ + 1) / (κ * min κ (2 - κ)) := by
      simpa using hcross.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    calc |unitZeroLag u - 1| / (κ * (2 - κ)) +
            2 / (κ * (2 - κ)) * |unitModeCross γ κ h - 1 / κ|
        ≤ 1 / (κ * (2 - κ)) + 2 / (κ * (2 - κ)) * ((κ + 1) / (κ * min κ (2 - κ))) := by gcongr
      _ = lemmaRBoundM κ := by
          rw [lemmaRBoundM_def]; field_simp [hκ_pos.ne', h2κ_pos.ne', hm_pos.ne']

/-- **Single-mode Lemma R for `unitModeX`** (Appendix C): for all `γ ≥ 0`, `h ≥ 0`, and
`κ ∈ (0, 2)`, `|unitModeX γ κ h - 1 / κ²| ≤ min (lemmaRSlopeX κ * (γ * h)) (lemmaRBoundX κ)`. -/
theorem abs_unitModeX_sub_le {γ κ h : ℝ} (hγ : 0 ≤ γ) (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    |unitModeX γ κ h - 1 / κ ^ 2| ≤ min (lemmaRSlopeX κ * (γ * h)) (lemmaRBoundX κ) := by
  have hκ1 : 0 < κ := hκ.1
  have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
  have hM := abs_unitModeM_sub_le hγ hκ hh
  have hH := abs_unitModeCross_sub_le hγ hκ hh
  have hdecomp : unitModeX γ κ h - 1 / κ ^ 2 =
      (1 - κ) * (unitModeM γ κ h - 1 / κ ^ 2) + (unitModeCross γ κ h - 1 / κ) := by
    rw [unitModeX_def]; field_simp [hκ.1.ne']; ring
  have htri : |unitModeX γ κ h - 1 / κ ^ 2| ≤
      |unitModeM γ κ h - 1 / κ ^ 2| + |unitModeCross γ κ h - 1 / κ| := by
    rw [hdecomp]
    calc |(1 - κ) * (unitModeM γ κ h - 1 / κ ^ 2) + (unitModeCross γ κ h - 1 / κ)|
        ≤ |1 - κ| * |unitModeM γ κ h - 1 / κ ^ 2| + |unitModeCross γ κ h - 1 / κ| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ 1 * |unitModeM γ κ h - 1 / κ ^ 2| + |unitModeCross γ κ h - 1 / κ| := by gcongr
      _ = |unitModeM γ κ h - 1 / κ ^ 2| + |unitModeCross γ κ h - 1 / κ| := by ring
  have hhm : 0 < min κ (2 - κ) := lt_min hκ1 (sub_pos.mpr hκ.2)
  refine le_min ?_ ?_
  · refine htri.trans ?_
    have h1 := hM.trans (min_le_left _ _)
    have h2 := hH.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    rw [lemmaRSlopeX_def]; linarith
  · refine htri.trans ?_
    have h1 := hM.trans (min_le_right _ _)
    have h2 : |unitModeCross γ κ h - 1 / κ| ≤ (κ + 1) / (κ * min κ (2 - κ)) := by
      simpa using hH.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    rw [lemmaRBoundX_def]; linarith

/-- Finite-`h` second moment `\hat{M}(κ, h)` for a disturbance whose completely monotone
autocovariance has Bernstein representing measure `μ : Measure ℝ≥0` (Appendix C). -/
noncomputable def bernsteinMhat (μ : Measure ℝ≥0) (s_e κ h : ℝ) : ℝ :=
  (∫ γ : ℝ≥0, unitModeM (γ : ℝ) κ h ∂μ) + s_e / (κ * (2 - κ))

theorem bernsteinMhat_def (μ : Measure ℝ≥0) (s_e κ h : ℝ) :
    bernsteinMhat μ s_e κ h = (∫ γ : ℝ≥0, unitModeM (γ : ℝ) κ h ∂μ) + s_e / (κ * (2 - κ)) := by
  rfl

/-- Finite-`h` lag-one cross-moment `\hat{X}(κ, h)` for a disturbance whose completely monotone
autocovariance has Bernstein representing measure `μ : Measure ℝ≥0` (Appendix C). -/
noncomputable def bernsteinXhat (μ : Measure ℝ≥0) (s_e κ h : ℝ) : ℝ :=
  (∫ γ : ℝ≥0, unitModeX (γ : ℝ) κ h ∂μ) + (1 - κ) * s_e / (κ * (2 - κ))

theorem bernsteinXhat_def (μ : Measure ℝ≥0) (s_e κ h : ℝ) :
    bernsteinXhat μ s_e κ h =
      (∫ γ : ℝ≥0, unitModeX (γ : ℝ) κ h ∂μ) + (1 - κ) * s_e / (κ * (2 - κ)) := by rfl

private lemma continuous_unitModeCross_nnreal {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hh : 0 ≤ h) : Continuous (fun γ : ℝ≥0 ↦ unitModeCross (γ : ℝ) κ h) := by
  have hfun : (fun γ : ℝ≥0 ↦ unitModeCross (γ : ℝ) κ h) =
      fun γ : ℝ≥0 ↦ unitPosProd ((γ : ℝ) * h) / (1 - (1 - κ) * Real.exp (-(γ : ℝ) * h)) := by
    ext γ; exact unitModeCross_eq_unitPosProd
  rw [hfun]
  refine (continuous_unitPosProd.comp (NNReal.continuous_coe.mul continuous_const)).div
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (NNReal.continuous_coe.neg.mul continuous_const))))
    fun γ ↦ ?_
  rw [show -(γ : ℝ) * h = -((γ : ℝ) * h) by ring]
  exact (one_sub_mul_exp_neg_pos hκ (mul_nonneg γ.2 hh)).ne'

private lemma continuous_unitModeM_nnreal {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    Continuous (fun γ : ℝ≥0 ↦ unitModeM (γ : ℝ) κ h) := by
  have hfun : (fun γ : ℝ≥0 ↦ unitModeM (γ : ℝ) κ h) =
      fun γ : ℝ≥0 ↦ unitZeroLag ((γ : ℝ) * h) / (1 - (1 - κ) ^ 2) +
        2 * (1 - κ) * unitModeCross (γ : ℝ) κ h / (1 - (1 - κ) ^ 2) := by
    ext γ
    rw [unitModeM_eq_unitZeroLag_unitPosProd hκ, unitModeCross_eq_unitPosProd,
      ← mul_div_assoc, div_div, mul_comm (1 - (1 - κ) * Real.exp (-(γ : ℝ) * h))]
  rw [hfun]
  exact ((continuous_unitZeroLag.comp
    (NNReal.continuous_coe.mul continuous_const)).div_const _).add
    ((continuous_const.mul (continuous_unitModeCross_nnreal hκ hh)).div_const _)

private lemma continuous_unitModeX_nnreal {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    Continuous (fun γ : ℝ≥0 ↦ unitModeX (γ : ℝ) κ h) := by
  have hfun : (fun γ : ℝ≥0 ↦ unitModeX (γ : ℝ) κ h) =
      fun γ : ℝ≥0 ↦ (1 - κ) * unitModeM (γ : ℝ) κ h + unitModeCross (γ : ℝ) κ h := by
    ext γ; exact unitModeX_def _ _ _
  rw [hfun]
  exact (continuous_const.mul (continuous_unitModeM_nnreal hκ hh)).add
    (continuous_unitModeCross_nnreal hκ hh)

private lemma integrable_unitModeM_nnreal (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    Integrable (fun γ : ℝ≥0 ↦ unitModeM (γ : ℝ) κ h) μ := by
  refine Integrable.of_bound (continuous_unitModeM_nnreal hκ hh).aestronglyMeasurable
    (lemmaRBoundM κ + |1 / κ ^ 2|) (Filter.Eventually.of_forall fun γ ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := (abs_unitModeM_sub_le γ.2 hκ hh).trans (min_le_right _ _)
  calc |unitModeM (γ : ℝ) κ h| = |(unitModeM (γ : ℝ) κ h - 1 / κ ^ 2) + 1 / κ ^ 2| := by ring_nf
    _ ≤ |unitModeM (γ : ℝ) κ h - 1 / κ ^ 2| + |1 / κ ^ 2| := abs_add_le _ _
    _ ≤ lemmaRBoundM κ + |1 / κ ^ 2| := add_le_add h1 le_rfl

private lemma integrable_unitModeX_nnreal (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    Integrable (fun γ : ℝ≥0 ↦ unitModeX (γ : ℝ) κ h) μ := by
  refine Integrable.of_bound (continuous_unitModeX_nnreal hκ hh).aestronglyMeasurable
    (lemmaRBoundX κ + |1 / κ ^ 2|) (Filter.Eventually.of_forall fun γ ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := (abs_unitModeX_sub_le γ.2 hκ hh).trans (min_le_right _ _)
  calc |unitModeX (γ : ℝ) κ h| = |(unitModeX (γ : ℝ) κ h - 1 / κ ^ 2) + 1 / κ ^ 2| := by ring_nf
    _ ≤ |unitModeX (γ : ℝ) κ h - 1 / κ ^ 2| + |1 / κ ^ 2| := abs_add_le _ _
    _ ≤ lemmaRBoundX κ + |1 / κ ^ 2| := add_le_add h1 le_rfl

/-- **Lemma R for finite Bernstein measures (`\hat{M}`)** (Appendix C): for any finite measure `μ`
on `ℝ≥0` with finite first moment `L = ∫ γ dμ(γ) < ∞`, `κ ∈ (0, 2)`, and `h ≥ 0`,
`|bernsteinMhat μ s_e κ h - scalingMomentM (μ.real univ) s_e κ| ≤ h * L * lemmaRSlopeM κ`. -/
theorem abs_bernsteinMhat_sub_le (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ) (s_e : ℝ) {κ h : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    |bernsteinMhat μ s_e κ h - scalingMomentM (μ.real Set.univ) s_e κ| ≤
      h * (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * lemmaRSlopeM κ := by
  have hintM := integrable_unitModeM_nnreal μ hκ hh
  have hintC : Integrable (fun _ : ℝ≥0 ↦ (1 / κ ^ 2 : ℝ)) μ := integrable_const _
  have hdiff : bernsteinMhat μ s_e κ h - scalingMomentM (μ.real Set.univ) s_e κ =
      ∫ γ : ℝ≥0, (unitModeM (γ : ℝ) κ h - 1 / κ ^ 2) ∂μ := by
    rw [bernsteinMhat_def, scalingMomentM_def, integral_sub hintM hintC, integral_const,
      smul_eq_mul]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∫ γ : ℝ≥0, (unitModeM (γ : ℝ) κ h - 1 / κ ^ 2) ∂μ‖
      ≤ ∫ γ : ℝ≥0, ‖unitModeM (γ : ℝ) κ h - 1 / κ ^ 2‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ γ : ℝ≥0, (lemmaRSlopeM κ * h) * (γ : ℝ) ∂μ := by
        refine integral_mono (hintM.sub hintC).norm (hL.const_mul (lemmaRSlopeM κ * h)) fun γ ↦ ?_
        rw [Real.norm_eq_abs]
        exact ((abs_unitModeM_sub_le (NNReal.coe_nonneg γ) hκ hh).trans (min_le_left _ _)).trans_eq
          (by ring)
    _ = h * (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * lemmaRSlopeM κ := by
        rw [integral_const_mul]; ring

/-- **Lemma R for finite Bernstein measures (`\hat{X}`)** (Appendix C): for any finite measure `μ`
on `ℝ≥0` with finite first moment `L = ∫ γ dμ(γ) < ∞`, `κ ∈ (0, 2)`, and `h ≥ 0`,
`|bernsteinXhat μ s_e κ h - scalingMomentX (μ.real univ) s_e κ| ≤ h * L * lemmaRSlopeX κ`. -/
theorem abs_bernsteinXhat_sub_le (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ) (s_e : ℝ) {κ h : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    |bernsteinXhat μ s_e κ h - scalingMomentX (μ.real Set.univ) s_e κ| ≤
      h * (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * lemmaRSlopeX κ := by
  have hintX := integrable_unitModeX_nnreal μ hκ hh
  have hintC : Integrable (fun _ : ℝ≥0 ↦ (1 / κ ^ 2 : ℝ)) μ := integrable_const _
  have hscalingX : scalingMomentX (μ.real Set.univ) s_e κ =
      μ.real Set.univ * (1 / κ ^ 2) + (1 - κ) * s_e / (κ * (2 - κ)) := by
    rw [scalingMomentX_def, scalingMomentM_def]
    field_simp [hκ.1.ne', (sub_pos.mpr hκ.2).ne']; ring
  have hdiff : bernsteinXhat μ s_e κ h - scalingMomentX (μ.real Set.univ) s_e κ =
      ∫ γ : ℝ≥0, (unitModeX (γ : ℝ) κ h - 1 / κ ^ 2) ∂μ := by
    rw [bernsteinXhat_def, hscalingX, integral_sub hintX hintC, integral_const, smul_eq_mul]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∫ γ : ℝ≥0, (unitModeX (γ : ℝ) κ h - 1 / κ ^ 2) ∂μ‖
      ≤ ∫ γ : ℝ≥0, ‖unitModeX (γ : ℝ) κ h - 1 / κ ^ 2‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ γ : ℝ≥0, (lemmaRSlopeX κ * h) * (γ : ℝ) ∂μ := by
        refine integral_mono (hintX.sub hintC).norm (hL.const_mul (lemmaRSlopeX κ * h)) fun γ ↦ ?_
        rw [Real.norm_eq_abs]
        exact ((abs_unitModeX_sub_le (NNReal.coe_nonneg γ) hκ hh).trans (min_le_left _ _)).trans_eq
          (by ring)
    _ = h * (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * lemmaRSlopeX κ := by
        rw [integral_const_mul]; ring

/-- **Lemma R for completely monotone autocovariances (`\hat{M}`)** via Hausdorff–Bernstein–Widder
(`TauCeti.bernsteinMeasure`), matching `(bernsteinMeasure C).real univ = C 0`. -/
theorem abs_bernsteinMhat_sub_le_of_completelyMonotone {C : ℝ → ℝ}
    (hC : TauCeti.IsContinuousCompletelyMonotoneOnIoi C)
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) (TauCeti.bernsteinMeasure C))
    (s_e : ℝ) {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    |bernsteinMhat (TauCeti.bernsteinMeasure C) s_e κ h - scalingMomentM (C 0) s_e κ| ≤
      h * (∫ γ : ℝ≥0, (γ : ℝ) ∂(TauCeti.bernsteinMeasure C)) * lemmaRSlopeM κ := by
  simpa [TauCeti.bernsteinMeasure_real_univ hC] using
    abs_bernsteinMhat_sub_le (TauCeti.bernsteinMeasure C) hL s_e hκ hh

/-- **Lemma R for completely monotone autocovariances (`\hat{X}`)** via Hausdorff–Bernstein–Widder
(`TauCeti.bernsteinMeasure`), matching `(bernsteinMeasure C).real univ = C 0`. -/
theorem abs_bernsteinXhat_sub_le_of_completelyMonotone {C : ℝ → ℝ}
    (hC : TauCeti.IsContinuousCompletelyMonotoneOnIoi C)
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) (TauCeti.bernsteinMeasure C))
    (s_e : ℝ) {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    |bernsteinXhat (TauCeti.bernsteinMeasure C) s_e κ h - scalingMomentX (C 0) s_e κ| ≤
      h * (∫ γ : ℝ≥0, (γ : ℝ) ∂(TauCeti.bernsteinMeasure C)) * lemmaRSlopeX κ := by
  simpa [TauCeti.bernsteinMeasure_real_univ hC] using
    abs_bernsteinXhat_sub_le (TauCeti.bernsteinMeasure C) hL s_e hκ hh

/-- Uniform Lemma R bound for `bernsteinMhat` on any compact interval `[κ₁, κ₂] ⊂ (0, 2)`. -/
theorem exists_uniform_bernsteinMhat_bound (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ) (s_e : ℝ) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2) :
    ∃ D > 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h ≥ 0,
      |bernsteinMhat μ s_e κ h - scalingMomentM (μ.real Set.univ) s_e κ| ≤
        h * (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * D := by
  have hsub : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦
    ⟨lt_of_lt_of_le hκ₁ hκ.1, lt_of_le_of_lt hκ.2 hκ₂⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_lemmaRSlopeM.mono hsub)
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right B 1), fun κ hκ h hh ↦ ?_⟩
  have hL_nonneg : 0 ≤ ∫ γ : ℝ≥0, (γ : ℝ) ∂μ := integral_nonneg fun γ ↦ γ.2
  have hD : lemmaRSlopeM κ ≤ max B 1 := by
    have h1 := hB κ hκ
    rw [Real.norm_eq_abs, abs_of_pos (lemmaRSlopeM_pos (hsub hκ))] at h1
    exact h1.trans (le_max_left B 1)
  exact (abs_bernsteinMhat_sub_le μ hL s_e (hsub hκ) hh).trans
    (mul_le_mul_of_nonneg_left hD (mul_nonneg hh hL_nonneg))

/-- Uniform Lemma R bound for `bernsteinXhat` on any compact interval `[κ₁, κ₂] ⊂ (0, 2)`. -/
theorem exists_uniform_bernsteinXhat_bound (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ) (s_e : ℝ) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2) :
    ∃ D > 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h ≥ 0,
      |bernsteinXhat μ s_e κ h - scalingMomentX (μ.real Set.univ) s_e κ| ≤
        h * (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * D := by
  have hsub : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦
    ⟨lt_of_lt_of_le hκ₁ hκ.1, lt_of_le_of_lt hκ.2 hκ₂⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_lemmaRSlopeX.mono hsub)
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right B 1), fun κ hκ h hh ↦ ?_⟩
  have hL_nonneg : 0 ≤ ∫ γ : ℝ≥0, (γ : ℝ) ∂μ := integral_nonneg fun γ ↦ γ.2
  have hD : lemmaRSlopeX κ ≤ max B 1 := by
    have h1 := hB κ hκ
    rw [Real.norm_eq_abs, abs_of_pos (lemmaRSlopeX_pos (hsub hκ))] at h1
    exact h1.trans (le_max_left B 1)
  exact (abs_bernsteinXhat_sub_le μ hL s_e (hsub hκ) hh).trans
    (mul_le_mul_of_nonneg_left hD (mul_nonneg hh hL_nonneg))

/-- Finite-`h` second moment `\hat{M}(κ, h)` for a finite exponential mixture
`C(τ) = Θ ∑_{i ∈ s} c_i e^{-γ_i τ}` plus exploration intensity `s_e`. -/
noncomputable def mixtureMhat {ι : Type*} (Θ : ℝ) (s : Finset ι) (c γ : ι → ℝ)
    (s_e κ h : ℝ) : ℝ :=
  Θ * (∑ i ∈ s, c i * unitModeM (γ i) κ h) + s_e / (κ * (2 - κ))

theorem mixtureMhat_def {ι : Type*} (Θ : ℝ) (s : Finset ι) (c γ : ι → ℝ) (s_e κ h : ℝ) :
    mixtureMhat Θ s c γ s_e κ h =
      Θ * (∑ i ∈ s, c i * unitModeM (γ i) κ h) + s_e / (κ * (2 - κ)) := by rfl

/-- Finite-`h` lag-one cross-moment `\hat{X}(κ, h)` for a finite exponential mixture
`C(τ) = Θ ∑_{i ∈ s} c_i e^{-γ_i τ}` plus exploration intensity `s_e`. -/
noncomputable def mixtureXhat {ι : Type*} (Θ : ℝ) (s : Finset ι) (c γ : ι → ℝ)
    (s_e κ h : ℝ) : ℝ :=
  Θ * (∑ i ∈ s, c i * unitModeX (γ i) κ h) + (1 - κ) * s_e / (κ * (2 - κ))

theorem mixtureXhat_def {ι : Type*} (Θ : ℝ) (s : Finset ι) (c γ : ι → ℝ) (s_e κ h : ℝ) :
    mixtureXhat Θ s c γ s_e κ h =
      Θ * (∑ i ∈ s, c i * unitModeX (γ i) κ h) + (1 - κ) * s_e / (κ * (2 - κ)) := by rfl

/-- Atomic Bernstein measure `∑_{i ∈ s} (Θ c_i) δ_{max(γ_i, 0)}` on `ℝ≥0` associated with a finite
exponential mixture `C(τ) = Θ ∑_{i ∈ s} c_i e^{-γ_i τ}`. -/
noncomputable def mixtureBernsteinMeasure {ι : Type*} (Θ : ℝ) (s : Finset ι) (c γ : ι → ℝ) :
    Measure ℝ≥0 :=
  ∑ i ∈ s, ENNReal.ofReal (Θ * c i) • Measure.dirac (Real.toNNReal (γ i))

theorem mixtureBernsteinMeasure_def {ι : Type*} (Θ : ℝ) (s : Finset ι) (c γ : ι → ℝ) :
    mixtureBernsteinMeasure Θ s c γ =
      ∑ i ∈ s, ENNReal.ofReal (Θ * c i) • Measure.dirac (Real.toNNReal (γ i)) := by
  rfl

private lemma isFiniteMeasure_mixtureBernsteinMeasure {ι : Type*} (Θ : ℝ) (s : Finset ι)
    (c γ : ι → ℝ) : IsFiniteMeasure (mixtureBernsteinMeasure Θ s c γ) := by
  rw [mixtureBernsteinMeasure_def]
  refine ⟨?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ by
    simp [ENNReal.ofReal_lt_top]

private lemma integral_mixtureBernsteinMeasure {ι : Type*} {Θ : ℝ} {s : Finset ι} {c γ : ι → ℝ}
    (hΘ : 0 ≤ Θ) (hc : ∀ i ∈ s, 0 ≤ c i) (hγ : ∀ i ∈ s, 0 ≤ γ i)
    {f : ℝ → ℝ} (hf : Continuous (fun x : ℝ≥0 ↦ f (x : ℝ))) :
    (∫ x : ℝ≥0, f (x : ℝ) ∂(mixtureBernsteinMeasure Θ s c γ)) =
      Θ * ∑ i ∈ s, c i * f (γ i) := by
  classical
  have hterm : ∀ i ∈ s,
      Integrable (fun x : ℝ≥0 ↦ f (x : ℝ))
        (ENNReal.ofReal (Θ * c i) • Measure.dirac (Real.toNNReal (γ i))) :=
    fun i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [mixtureBernsteinMeasure_def, integral_finsetSum_measure hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable, smul_eq_mul,
    ENNReal.toReal_ofReal (mul_nonneg hΘ (hc i hi)), Real.coe_toNNReal _ (hγ i hi), mul_assoc]

private lemma mixtureBernsteinMeasure_real_univ {ι : Type*} {Θ : ℝ} {s : Finset ι} {c γ : ι → ℝ}
    (hΘ : 0 ≤ Θ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (mixtureBernsteinMeasure Θ s c γ).real Set.univ = Θ * zeroLagIntensity s c := by
  rw [Measure.real, mixtureBernsteinMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), zeroLagIntensity_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ ENNReal.toReal_ofReal (mul_nonneg hΘ (hc i hi))

/-- `bernsteinMhat` specialized to the atomic measure `mixtureBernsteinMeasure` equals
`mixtureMhat`. -/
theorem bernsteinMhat_mixtureBernsteinMeasure {ι : Type*} {Θ : ℝ} {s : Finset ι} {c γ : ι → ℝ}
    (hΘ : 0 ≤ Θ) (hc : ∀ i ∈ s, 0 ≤ c i) (hγ : ∀ i ∈ s, 0 ≤ γ i)
    (s_e : ℝ) {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    bernsteinMhat (mixtureBernsteinMeasure Θ s c γ) s_e κ h = mixtureMhat Θ s c γ s_e κ h := by
  rw [bernsteinMhat_def, mixtureMhat_def]
  congr 1
  exact integral_mixtureBernsteinMeasure hΘ hc hγ (f := fun x ↦ unitModeM x κ h)
    (continuous_unitModeM_nnreal hκ hh)

/-- `bernsteinXhat` specialized to the atomic measure `mixtureBernsteinMeasure` equals
`mixtureXhat`. -/
theorem bernsteinXhat_mixtureBernsteinMeasure {ι : Type*} {Θ : ℝ} {s : Finset ι} {c γ : ι → ℝ}
    (hΘ : 0 ≤ Θ) (hc : ∀ i ∈ s, 0 ≤ c i) (hγ : ∀ i ∈ s, 0 ≤ γ i)
    (s_e : ℝ) {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    bernsteinXhat (mixtureBernsteinMeasure Θ s c γ) s_e κ h = mixtureXhat Θ s c γ s_e κ h := by
  rw [bernsteinXhat_def, mixtureXhat_def]
  congr 1
  exact integral_mixtureBernsteinMeasure hΘ hc hγ (f := fun x ↦ unitModeX x κ h)
    (continuous_unitModeX_nnreal hκ hh)

/-- **Lemma R for finite exponential mixtures (`\hat{M}`)** with Lipschitz constant
`L = Θ * K(0) * γ̄`. -/
theorem abs_mixtureMhat_sub_le {ι : Type*} {Θ : ℝ} {s : Finset ι} {c γ : ι → ℝ}
    (hΘ : 0 ≤ Θ) (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i) (hγ : ∀ i ∈ s, 0 ≤ γ i)
    (s_e : ℝ) {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    |mixtureMhat Θ s c γ s_e κ h - scalingMomentM (Θ * zeroLagIntensity s c) s_e κ| ≤
      h * (Θ * zeroLagIntensity s c * weightedMeanDecay s c γ) * lemmaRSlopeM κ := by
  have hc0 : ∀ i ∈ s, 0 ≤ c i := fun i hi ↦ (hc i hi).le
  have : IsFiniteMeasure (mixtureBernsteinMeasure Θ s c γ) :=
    isFiniteMeasure_mixtureBernsteinMeasure Θ s c γ
  have hL : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (mixtureBernsteinMeasure Θ s c γ) := by
    rw [mixtureBernsteinMeasure_def]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hL_val : (∫ x : ℝ≥0, (x : ℝ) ∂(mixtureBernsteinMeasure Θ s c γ)) =
      Θ * zeroLagIntensity s c * weightedMeanDecay s c γ := by
    rw [integral_mixtureBernsteinMeasure hΘ hc0 hγ (f := fun x ↦ x) NNReal.continuous_coe,
      weightedMeanDecay_def]
    have hK0 : zeroLagIntensity s c ≠ 0 := (zeroLagIntensity_pos hs hc).ne'
    field_simp [hK0]
  rw [← bernsteinMhat_mixtureBernsteinMeasure hΘ hc0 hγ s_e hκ hh, ← hL_val,
    ← mixtureBernsteinMeasure_real_univ (γ := γ) hΘ hc0]
  exact abs_bernsteinMhat_sub_le (mixtureBernsteinMeasure Θ s c γ) hL s_e hκ hh

/-- **Lemma R for finite exponential mixtures (`\hat{X}`)** with Lipschitz constant
`L = Θ * K(0) * γ̄`. -/
theorem abs_mixtureXhat_sub_le {ι : Type*} {Θ : ℝ} {s : Finset ι} {c γ : ι → ℝ}
    (hΘ : 0 ≤ Θ) (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i) (hγ : ∀ i ∈ s, 0 ≤ γ i)
    (s_e : ℝ) {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    |mixtureXhat Θ s c γ s_e κ h - scalingMomentX (Θ * zeroLagIntensity s c) s_e κ| ≤
      h * (Θ * zeroLagIntensity s c * weightedMeanDecay s c γ) * lemmaRSlopeX κ := by
  have hc0 : ∀ i ∈ s, 0 ≤ c i := fun i hi ↦ (hc i hi).le
  have : IsFiniteMeasure (mixtureBernsteinMeasure Θ s c γ) :=
    isFiniteMeasure_mixtureBernsteinMeasure Θ s c γ
  have hL : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (mixtureBernsteinMeasure Θ s c γ) := by
    rw [mixtureBernsteinMeasure_def]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hL_val : (∫ x : ℝ≥0, (x : ℝ) ∂(mixtureBernsteinMeasure Θ s c γ)) =
      Θ * zeroLagIntensity s c * weightedMeanDecay s c γ := by
    rw [integral_mixtureBernsteinMeasure hΘ hc0 hγ (f := fun x ↦ x) NNReal.continuous_coe,
      weightedMeanDecay_def]
    have hK0 : zeroLagIntensity s c ≠ 0 := (zeroLagIntensity_pos hs hc).ne'
    field_simp [hK0]
  rw [← bernsteinXhat_mixtureBernsteinMeasure hΘ hc0 hγ s_e hκ hh, ← hL_val,
    ← mixtureBernsteinMeasure_real_univ (γ := γ) hΘ hc0]
  exact abs_bernsteinXhat_sub_le (mixtureBernsteinMeasure Θ s c γ) hL s_e hκ hh

end Papers.arxiv_2608_07228

end
