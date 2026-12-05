module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.System

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Singular Steady-State ODE Analysis and Invariant Domain (Appendix C)

This module formalizes Appendix C (`\label{app:estimVx}`, Lemma C.1 `\label{lem:appendix}`) of
Hayat and Lichtlé (`arXiv:2603.06411v1`), establishing positive invariance, existence, uniqueness,
Duhamel-Grönwall bounds, and positivity of `z_x` at zeros of `z` for the reduced steady-state
velocity ODE system in `(y, z) = (V*, V*_x)` coordinates.

## Main declarations

* `invariantDomain`: the positively invariant state region `Ω(ε)` in `(y, z) = (V*, V*_x)`
  coordinates.
* `steadyStateC0`, `steadyStateDamping`: leading boundary-layer coefficient `C₀` and damping rate
  `Γ(y) = g Q₀ / y² - y`.
* `steadyStateODE_boundary_counterexample`, `steadyStateODE_lemmaC1_counterexample`,
  `steadyStateODE_strict_margin_counterexample`: counterexamples showing that trajectories starting
  on `y₀ = c_y` with `z₀ < 0` leave `Ω(ε)` immediately, and that even under strict `y₀ > c_y` no
  uniform threshold `μ* > 0` independent of `(y₀, z₀)` exists without a positive margin `η > 0`.
* `steadyStateODE_existence_and_bounds`, `steadyStateODE_lemmaC1_repaired_witness`: existence,
  uniqueness, positivity of `z_x` at zeros of `z`, Duhamel-Grönwall bounds, and concrete witness
  for the singular steady-state ODE system on `[0, L]` under an interior margin `c_y + η ≤ y₀`.

## Source correspondence

* Section 2, Equations (7)–(8): `steadyStateC0`, `steadyStateDamping`.
* Appendix C, Equations (59)–(68), Lemma C.1:
  `invariantDomain`, `steadyStateODE_boundary_counterexample`,
  `steadyStateODE_lemmaC1_counterexample`, `steadyStateODE_strict_margin_counterexample`,
  `steadyStateODE_existence_and_bounds`, `steadyStateODE_lemmaC1_repaired_witness`.

## Formalization Notes

In Appendix C, Lemma C.1 (`\label{lem:appendix}` in `arXiv:2603.06411v1`), `Ω(ε)` imposes the
closed lower bound `y ≥ c_y` without margin and quantifies `∃ μ* > 0` prior to `∀ (y₀, z₀) ∈ Ω(2ε)`.
At `(y₀, z₀) = (c_y, z₀) ∈ Ω(2ε)` with `z₀ < 0`, `y'(0) = z₀ < 0` immediately drives `y(x) < c_y`
(`steadyStateODE_boundary_counterexample`, `steadyStateODE_lemmaC1_counterexample`); moreover, even
if `y₀ > c_y` is assumed strictly, fixing `μ > 0` before `(y₀, z₀)` still fails for `y₀` close to
`c_y` (`steadyStateODE_strict_margin_counterexample`). Adding a uniform margin `c_y + η ≤ y₀`
(`η > 0` fixed prior to `μ*`) restores invariance (`steadyStateODE_existence_and_bounds`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2603_06411

/-! ## Invariant Domain, Asymptotic Coefficients, and Boundary Counterexample -/

/-- The invariant domain `Ω(ε) = {(y, z) | 0 < y ∧ g Q₀ / y² - y > ε ∧ y ≥ c_y ∧ |z| ≤ C_z}` for
the reduced steady-state ODE system in `(y, z) = (V*, V*_x)` coordinates. -/
def invariantDomain (g Q₀ c_y C_z ε : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ g * Q₀ / p.1 ^ 2 - p.1 > ε ∧ p.1 ≥ c_y ∧ |p.2| ≤ C_z}

/-- Membership characterization for `invariantDomain`. -/
@[simp]
theorem mem_invariantDomain_iff (g Q₀ c_y C_z ε : ℝ) (p : ℝ × ℝ) :
    p ∈ invariantDomain g Q₀ c_y C_z ε ↔
      0 < p.1 ∧ g * Q₀ / p.1 ^ 2 - p.1 > ε ∧ p.1 ≥ c_y ∧ |p.2| ≤ C_z :=
  Iff.rfl

/-- Leading boundary-layer coefficient `C₀ = (1 / μ) (V₀ f(H₀, V₀) / (H₀ (g H₀ - V₀²)))` in the
asymptotic expansion of `V*_x` and `V*_{xx}`. -/
def steadyStateC0 (g κ μ H₀ V₀ : ℝ) : ℝ :=
  (1 / μ) * (V₀ * frictionTerm κ μ H₀ V₀ / (H₀ * (g * H₀ - V₀ ^ 2)))

/-- Unfolding lemma for `steadyStateC0`. -/
theorem steadyStateC0_def (g κ μ H₀ V₀ : ℝ) :
    steadyStateC0 g κ μ H₀ V₀ =
      (1 / μ) * (V₀ * frictionTerm κ μ H₀ V₀ / (H₀ * (g * H₀ - V₀ ^ 2))) :=
  rfl

/-- Positivity of `steadyStateC0` in the subcritical regime. -/
theorem steadyStateC0_pos {g κ μ H₀ V₀ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub : IsSubcritical g H₀ V₀) :
    0 < steadyStateC0 g κ μ H₀ V₀ := by
  rw [steadyStateC0_def, isSubcritical_iff] at *
  have hf := frictionTerm_pos hκ hμ hH₀ hV₀
  have hden : 0 < H₀ * (g * H₀ - V₀ ^ 2) := mul_pos hH₀ (sub_pos.mpr hsub)
  positivity

/-- Uniform upper bound on `steadyStateC0` independent of `μ > 0` and `κ > 0`. -/
theorem steadyStateC0_le {g κ μ H₀ V₀ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub : IsSubcritical g H₀ V₀) :
    steadyStateC0 g κ μ H₀ V₀ ≤ 3 * V₀ ^ 2 / (H₀ ^ 2 * (g * H₀ - V₀ ^ 2)) := by
  rw [steadyStateC0_def, frictionTerm_eq_mul_div hμ.ne' (by positivity)]
  rw [isSubcritical_iff] at hsub
  have hsub' : 0 < g * H₀ - V₀ ^ 2 := sub_pos.mpr hsub
  have hclean :
      (1 / μ) * (V₀ * (3 * μ * κ * V₀ / (3 * μ + κ * H₀)) / (H₀ * (g * H₀ - V₀ ^ 2))) =
        3 * κ * V₀ ^ 2 / ((3 * μ + κ * H₀) * H₀ * (g * H₀ - V₀ ^ 2)) := by
    field_simp
  rw [hclean]
  have hden : 0 < (κ * H₀) * H₀ * (g * H₀ - V₀ ^ 2) := by positivity
  have hle :
      3 * κ * V₀ ^ 2 / ((3 * μ + κ * H₀) * H₀ * (g * H₀ - V₀ ^ 2)) ≤
        3 * κ * V₀ ^ 2 / ((κ * H₀) * H₀ * (g * H₀ - V₀ ^ 2)) := by
    gcongr
    linarith
  have hrhs :
      3 * κ * V₀ ^ 2 / ((κ * H₀) * H₀ * (g * H₀ - V₀ ^ 2)) =
        3 * V₀ ^ 2 / (H₀ ^ 2 * (g * H₀ - V₀ ^ 2)) := by
    field_simp
  linarith

/-- Spatial damping function `Γ(y) = g Q₀ / y² - y` appearing in the integrating factor
`exp(-(1 / (4 μ)) ∫₀ˣ Γ(V*(s)) ds)`. -/
def steadyStateDamping (g Q₀ y : ℝ) : ℝ :=
  g * Q₀ / y ^ 2 - y

/-- Unfolding lemma for `steadyStateDamping`. -/
theorem steadyStateDamping_def (g Q₀ y : ℝ) :
    steadyStateDamping g Q₀ y = g * Q₀ / y ^ 2 - y :=
  rfl

/-- Equivalence `Γ(V*) = g H* / V* - V*` along the discharge invariant `H* V* = Q₀`. -/
theorem steadyStateDamping_eq {g Q₀ H V : ℝ} (hV : V ≠ 0) (hQ : H * V = Q₀) :
    steadyStateDamping g Q₀ V = g * H / V - V := by
  rw [steadyStateDamping_def, ← hQ]
  field_simp

/-- Boundary counterexample to the unguarded statement of Lemma C.1:
at `(y₀, z₀) = (c_y, z₀) ∈ Ω(2ε)` with `z₀ < 0` and `|z₀| ≤ C_z`, any `C¹` curve `y` satisfying
`y(0) = c_y` and `y'(0) = z₀` violates `y(x) ≥ c_y` and hence exits `Ω(ε)` for all sufficiently
small `x > 0`. -/
theorem steadyStateODE_boundary_counterexample
    {g Q₀ c_y C_z ε z₀ : ℝ} (hc_y : 0 < c_y) (hz₀_neg : z₀ < 0) (hz₀_bd : |z₀| ≤ C_z)
    (hdom : g * Q₀ / c_y ^ 2 - c_y > 2 * ε) :
    (c_y, z₀) ∈ invariantDomain g Q₀ c_y C_z (2 * ε) ∧
      ∀ y z : ℝ → ℝ, ContDiff ℝ 1 y → y 0 = c_y → deriv y 0 = z₀ →
        ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ, (y x, z x) ∉ invariantDomain g Q₀ c_y C_z ε := by
  refine ⟨⟨hc_y, hdom, le_rfl, hz₀_bd⟩, fun y z hy hy0 hdy0 ↦ ?_⟩
  have hd : HasDerivAt y z₀ 0 := hdy0 ▸ (hy.differentiable one_ne_zero 0).hasDerivAt
  have ht : Filter.Tendsto (fun x ↦ (x - 0)⁻¹ * (y x - y 0)) (𝓝[>] 0) (𝓝 z₀) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (ht.eventually (gt_mem_nhds hz₀_neg))
  refine ⟨δ, hδ, fun x hx hmem ↦ ?_⟩
  have hlt := hsub ⟨by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2, hx.1⟩
  rw [sub_zero, hy0] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hx.1
  rw [mul_inv_cancel_left₀ hx.1.ne'] at hmul
  linarith [hmul, hmem.2.2.1]

/-- Concrete counterexample to Lemma C.1 at `g = 1`, `Q₀ = 1`,
`c_y = 1 / 2`, `C_z = 2`, `ε = 1`, `y₀ = 1 / 2`, `z₀ = -1`: `(1 / 2, -1) ∈ Ω(2ε)` (`7 / 2 > 2`),
yet on `[0, L]` (`L > 0`) no `C¹` curve `(y, z)` with `y' = z` stays in `Ω(ε)`. -/
theorem steadyStateODE_lemmaC1_counterexample :
    ((1 / 2 : ℝ), (-1 : ℝ)) ∈ invariantDomain 1 1 (1 / 2) 2 (2 * 1) ∧
      ∀ ⦃L : ℝ⦄, 0 < L → ¬ ∃ y z : ℝ → ℝ,
        ContDiff ℝ 1 y ∧ y 0 = 1 / 2 ∧ z 0 = -1 ∧
        (∀ x ∈ Icc (0 : ℝ) L, deriv y x = z x) ∧
        (∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain 1 1 (1 / 2) 2 1) := by
  have hbc := steadyStateODE_boundary_counterexample (g := 1) (Q₀ := 1) (c_y := 1 / 2)
    (C_z := 2) (ε := 1) (z₀ := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hbc.1, fun L hL ⟨y, z, hy, hy0, hz0, hdy, hinv⟩ ↦ ?_⟩
  obtain ⟨δ, hδ, hout⟩ := hbc.2 y z hy hy0 ((hdy 0 ⟨le_rfl, hL.le⟩).trans hz0)
  let x := min (L / 2) (δ / 2)
  have hx_pos : 0 < x := lt_min (half_pos hL) (half_pos hδ)
  exact hout x ⟨hx_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)⟩
    (hinv x ⟨hx_pos.le, le_trans (min_le_left _ _) (half_lt_self hL).le⟩)

/-- Necessity of a uniform interior margin `c_y + η ≤ y₀` when `μ*` is chosen prior to `(y₀, z₀)`:
at `g = 1`, `Q₀ = 1`, `c_y = 1 / 2`, `C_z = 2`, `ε = 1`, for every `L > 0`, `κ > 0`, and `μ > 0`,
there exists `y₀ > 1 / 2` with `(y₀, -1) ∈ Ω(2ε)` for which no `C¹` solution `(y, z)` of the
reduced steady-state ODE on `[0, L]` remains in `Ω(ε)`. -/
theorem steadyStateODE_strict_margin_counterexample {L κ μ : ℝ}
    (hL : 0 < L) (hκ : 0 < κ) (hμ : 0 < μ) :
    ∃ y₀ > (1 / 2 : ℝ), (y₀, (-1 : ℝ)) ∈ invariantDomain 1 1 (1 / 2) 2 (2 * 1) ∧
      ¬ ∃ y z : ℝ → ℝ, ContDiff ℝ 1 y ∧ ContDiff ℝ 1 z ∧ y 0 = y₀ ∧ z 0 = -1 ∧
        (∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain 1 1 (1 / 2) 2 1) ∧
        (∀ x ∈ Icc (0 : ℝ) L, deriv y x = z x ∧
          μ * deriv z x = z x * (y x - 1 * 1 / y x ^ 2) / 4 +
            3 * μ * reducedFriction κ μ 1 (y x) * y x / (4 * 1) + μ * z x ^ 2 / y x) := by
  let M : ℝ := 2 / μ + 9
  have hM : 0 < M := by dsimp [M]; positivity
  let x₁ : ℝ := min L (1 / (2 * M))
  have hx₁_pos : 0 < x₁ := lt_min hL (by positivity)
  have hx₁_L : x₁ ≤ L := min_le_left _ _
  let δ : ℝ := min (1 / 10) (x₁ / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_10 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ_x1 : δ ≤ x₁ / 4 := min_le_right _ _
  set y₀ : ℝ := 1 / 2 + δ with hy₀_def
  refine ⟨y₀, by linarith, ⟨by linarith, ?_, by linarith, by norm_num⟩, ?_⟩
  · have hy₀_pos : 0 < y₀ := by linarith
    rw [gt_iff_lt, lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos hy₀_pos)]
    nlinarith
  · rintro ⟨y, z, hy, hz, hy0, hz0, hinv, hode⟩
    have hdz_le : ∀ s ∈ Icc (0 : ℝ) x₁, deriv z s ≤ M := fun s hs ↦ by
      have hsL : s ∈ Icc (0 : ℝ) L := ⟨hs.1, le_trans hs.2 hx₁_L⟩
      obtain ⟨hy_pos, hdom, hy_ge, hz_abs⟩ := hinv s hsL
      change 0 < y s at hy_pos; change 1 * 1 / y s ^ 2 - y s > 1 at hdom
      change y s ≥ 1 / 2 at hy_ge; change |z s| ≤ 2 at hz_abs
      have hy_le : y s ≤ 1 := by
        rw [gt_iff_lt, lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos hy_pos)] at hdom; nlinarith
      have ht1 : z s * (y s - 1 * 1 / y s ^ 2) / 4 ≤ 2 := by
        have hinv_le : 1 * 1 / y s ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hy_pos)]; nlinarith
        have hinv_nn : 0 ≤ 1 * 1 / y s ^ 2 := by positivity
        nlinarith [abs_le.mp hz_abs]
      have ht2 : 3 * μ * reducedFriction κ μ 1 (y s) * y s / (4 * 1) ≤ μ := by
        rw [reducedFriction_def, mul_one]
        have hys2 : y s ^ 2 ≤ 1 := by nlinarith
        have hrf_le : y s ^ 2 * κ / (3 * μ * y s + κ) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have hrf_nn : 0 ≤ y s ^ 2 * κ / (3 * μ * y s + κ) := by positivity
        have hprod : (y s ^ 2 * κ / (3 * μ * y s + κ)) * y s ≤ 1 := by nlinarith
        nlinarith
      have ht3 : μ * z s ^ 2 / y s ≤ 8 * μ := by
        have hzs2 : z s ^ 2 ≤ 4 := by nlinarith [abs_le.mp hz_abs]
        rw [div_le_iff₀ hy_pos]; nlinarith
      have hmul : μ * deriv z s ≤ μ * M := by
        have h2 := (hode s hsL).2
        have hM_eq : μ * M = 2 + 9 * μ := by dsimp [M]; field_simp [hμ.ne']
        linarith
      exact le_of_mul_le_mul_left hmul hμ
    have hcd_z : Continuous (deriv z) := ((contDiff_succ_iff_deriv (n := 0)).mp hz).2.2.continuous
    have hz_le : ∀ x ∈ Icc (0 : ℝ) x₁, deriv y x ≤ -1 / 2 := fun x hx ↦ by
      rw [(hode x ⟨hx.1, le_trans hx.2 hx₁_L⟩).1]
      have hdz_x : ∀ s ∈ Icc (0 : ℝ) x, deriv z s ≤ M := fun s hs ↦
        hdz_le s ⟨hs.1, le_trans hs.2 hx.2⟩
      have hftc := intervalIntegral.integral_deriv_eq_sub
        (fun s _ ↦ hz.differentiable one_ne_zero s) (hcd_z.intervalIntegrable 0 x)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hx.1
        (hcd_z.intervalIntegrable 0 x) intervalIntegrable_const hdz_x
      rw [hftc, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hxM : x * M ≤ 1 / 2 := by
        have hx1M : x₁ * M ≤ 1 / 2 := by
          have : x₁ ≤ 1 / (2 * M) := min_le_right _ _
          rw [le_div_iff₀ (by positivity)] at this; linarith
        nlinarith [hx.2]
      linarith [hmono, hxM, hz0]
    have hcd_y : Continuous (deriv y) := ((contDiff_succ_iff_deriv (n := 0)).mp hy).2.2.continuous
    have hftc_y := intervalIntegral.integral_deriv_eq_sub
      (fun s _ ↦ hy.differentiable one_ne_zero s) (hcd_y.intervalIntegrable 0 x₁)
    have hmono_y := intervalIntegral.integral_mono_on (μ := volume) hx₁_pos.le
      (hcd_y.intervalIntegrable 0 x₁) intervalIntegrable_const hz_le
    rw [hftc_y, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono_y
    have hyx1_ge : 1 / 2 ≤ y x₁ := (hinv x₁ ⟨hx₁_pos.le, hx₁_L⟩).2.2.1
    linarith

/-! ## Box-Clamped Vector Field and Global Picard-Lindelöf Existence -/

private def boxClamp (a b x : ℝ) : ℝ :=
  max a (min b x)

private lemma boxClamp_eq_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) : boxClamp a b x = x := by
  simp [boxClamp, hx.1, hx.2]

private lemma boxClamp_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : boxClamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma lipschitzWith_boxClamp (a b : ℝ) : LipschitzWith 1 (boxClamp a b) :=
  (LipschitzWith.id.const_min b).const_max a

private def smoothSteadyField (g κ Q₀ μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2,
    p.2 * (p.1 - g * Q₀ / p.1 ^ 2) / (4 * μ) +
      3 * reducedFriction κ μ Q₀ p.1 * p.1 / (4 * Q₀) +
      p.2 ^ 2 / p.1)

private def clampedSteadyField (g κ Q₀ c_y C_z μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y_hi := g * Q₀ / c_y ^ 2 + c_y + 1
  smoothSteadyField g κ Q₀ μ
    (boxClamp (c_y / 2) y_hi p.1, boxClamp (-(2 * C_z)) (2 * C_z) p.2)

private lemma invariantDomain_y_le {g Q₀ c_y C_z ε y z : ℝ}
    (hg : 0 < g) (hQ₀ : 0 < Q₀) (hc_y : 0 < c_y) (hε : 0 ≤ ε)
    (hmem : (y, z) ∈ invariantDomain g Q₀ c_y C_z ε) :
    y ≤ g * Q₀ / c_y ^ 2 := by
  obtain ⟨hy, hdom, hcy, _⟩ := hmem
  have hsq : c_y ^ 2 ≤ y ^ 2 := by nlinarith
  have hdiv : g * Q₀ / y ^ 2 ≤ g * Q₀ / c_y ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_y) hsq
  linarith

private lemma clampedSteadyField_eq_of_mem {g κ Q₀ c_y C_z ε μ : ℝ}
    (hg : 0 < g) (hQ₀ : 0 < Q₀) (hc_y : 0 < c_y) (hC_z : 0 < C_z) (hε : 0 ≤ ε)
    {p : ℝ × ℝ} (hp : p ∈ invariantDomain g Q₀ c_y C_z ε) :
    clampedSteadyField g κ Q₀ c_y C_z μ p = smoothSteadyField g κ Q₀ μ p := by
  have hy_le := invariantDomain_y_le hg hQ₀ hc_y hε hp
  have hy_mem : p.1 ∈ Icc (c_y / 2) (g * Q₀ / c_y ^ 2 + c_y + 1) :=
    ⟨by linarith [hp.2.2.1], by linarith⟩
  have hz_mem : p.2 ∈ Icc (-(2 * C_z)) (2 * C_z) := by
    have habs := abs_le.mp hp.2.2.2
    exact ⟨by linarith, by linarith⟩
  simp [clampedSteadyField, boxClamp_eq_of_mem hy_mem, boxClamp_eq_of_mem hz_mem]

private lemma contDiffOn_smoothSteadyField {g κ Q₀ μ : ℝ}
    (hκ : 0 < κ) (hQ₀ : 0 < Q₀) (hμ : 0 < μ) :
    ContDiffOn ℝ 2 (smoothSteadyField g κ Q₀ μ) (Ioi (0 : ℝ) ×ˢ univ) := by
  intro p hp
  have hy : p.1 ≠ 0 := hp.1.ne'
  have hden : 3 * μ * p.1 + κ * Q₀ ≠ 0 := by
    have : 0 < p.1 := hp.1
    positivity
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.1) p := contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.2) p := contDiffAt_snd
  have hdiv1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ g * Q₀ / q.1 ^ 2) p :=
    contDiffAt_const.div (h1.pow 2) (pow_ne_zero 2 hy)
  have hrf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ reducedFriction κ μ Q₀ q.1) p := by
    simp only [reducedFriction_def]
    exact ((h1.pow 2).mul contDiffAt_const).div
      ((contDiffAt_const.mul h1).add contDiffAt_const) hden
  have hdiv2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.2 ^ 2 / q.1) p :=
    (h2.pow 2).div h1 hy
  have hsnd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      q.2 * (q.1 - g * Q₀ / q.1 ^ 2) / (4 * μ) +
        3 * reducedFriction κ μ Q₀ q.1 * q.1 / (4 * Q₀) +
        q.2 ^ 2 / q.1) p :=
    (((h2.mul (h1.sub hdiv1)).div_const (4 * μ)).add
      (((contDiffAt_const.mul hrf).mul h1).div_const (4 * Q₀))).add hdiv2
  have hprod : ContDiffAt ℝ 2 (smoothSteadyField g κ Q₀ μ) p := h2.prodMk hsnd
  exact hprod.contDiffWithinAt

private lemma exists_lipschitz_bound_clampedSteadyField
    {g κ Q₀ c_y C_z μ : ℝ}
    (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀) (hc_y : 0 < c_y) (hC_z : 0 < C_z) (hμ : 0 < μ) :
    ∃ K L_bd : ℝ≥0,
      LipschitzWith K (clampedSteadyField g κ Q₀ c_y C_z μ) ∧
      ∀ p : ℝ × ℝ, ‖clampedSteadyField g κ Q₀ c_y C_z μ p‖ ≤ L_bd := by
  let y_hi := g * Q₀ / c_y ^ 2 + c_y + 1
  let box : Set (ℝ × ℝ) := Icc (c_y / 2) y_hi ×ˢ Icc (-(2 * C_z)) (2 * C_z)
  have hbox_sub : box ⊆ Ioi (0 : ℝ) ×ˢ univ := by
    rintro p ⟨hp1, _⟩
    have hc2 : 0 < c_y / 2 := by positivity
    exact ⟨lt_of_lt_of_le hc2 hp1.1, trivial⟩
  have hbox_conv : Convex ℝ box := (convex_Icc _ _).prod (convex_Icc _ _)
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hcd : ContDiffOn ℝ 1 (smoothSteadyField g κ Q₀ μ) box :=
    ((contDiffOn_smoothSteadyField hκ hQ₀ hμ).of_le one_le_two).mono hbox_sub
  obtain ⟨K, hK⟩ := (hcd.locallyLipschitzOn hbox_conv).exists_lipschitzOnWith_of_compact hbox_comp
  obtain ⟨B, hB⟩ := hbox_comp.exists_bound_of_continuousOn hcd.continuousOn
  let clampMap : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ (boxClamp (c_y / 2) y_hi p.1, boxClamp (-(2 * C_z)) (2 * C_z) p.2)
  have hy_le : c_y / 2 ≤ y_hi := by
    dsimp [y_hi]; linarith [show 0 ≤ g * Q₀ / c_y ^ 2 by positivity]
  have hclamp_mem : ∀ p : ℝ × ℝ, clampMap p ∈ box := fun p ↦
    ⟨boxClamp_mem hy_le p.1, boxClamp_mem (by linarith) p.2⟩
  have hclamp_lip : LipschitzWith 1 clampMap := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, max_le_iff]
    exact ⟨le_trans ((lipschitzWith_boxClamp _ _).dist_le_mul p.1 q.1)
            (by rw [NNReal.coe_one, one_mul]; exact le_max_left _ _),
           le_trans ((lipschitzWith_boxClamp _ _).dist_le_mul p.2 q.2)
            (by rw [NNReal.coe_one, one_mul]; exact le_max_right _ _)⟩
  refine ⟨K, Real.toNNReal (max B 0), LipschitzWith.of_dist_le_mul fun p q ↦ ?_, fun p ↦
    le_trans (hB (clampMap p) (hclamp_mem p)) (le_trans (le_max_left B 0) (Real.le_coe_toNNReal _))⟩
  calc dist (clampedSteadyField g κ Q₀ c_y C_z μ p) (clampedSteadyField g κ Q₀ c_y C_z μ q)
      ≤ K * dist (clampMap p) (clampMap q) :=
        hK.dist_le_mul (clampMap p) (hclamp_mem p) (clampMap q) (hclamp_mem q)
    _ ≤ K * (1 * dist p q) := by gcongr; exact hclamp_lip.dist_le_mul p q
    _ = K * dist p q := by ring

private lemma exists_clamped_Icc_solution {L g κ Q₀ c_y C_z μ y₀ z₀ : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀)
    (hc_y : 0 < c_y) (hC_z : 0 < C_z) (hμ : 0 < μ) :
    ∃ α : ℝ → ℝ × ℝ, α 0 = (y₀, z₀) ∧ ∀ t ∈ Icc (-1 : ℝ) (L + 1),
      HasDerivWithinAt α (clampedSteadyField g κ Q₀ c_y C_z μ (α t)) (Icc (-1 : ℝ) (L + 1)) t := by
  obtain ⟨K, L_bd, hlip, hbd⟩ := exists_lipschitz_bound_clampedSteadyField hg hκ hQ₀ hc_y hC_z hμ
  let a : ℝ≥0 := L_bd * Real.toNNReal (L + 1) + 1
  have hL1 : (0 : ℝ) ≤ L + 1 := by linarith
  have hpl : IsPicardLindelof (fun _ ↦ clampedSteadyField g κ Q₀ c_y C_z μ)
      (⟨(0 : ℝ), ⟨by norm_num, hL1⟩⟩ : Icc (-1 : ℝ) (L + 1)) (y₀, z₀) a 0 L_bd K := by
    refine IsPicardLindelof.of_time_independent (fun p _ ↦ hbd p) hlip.lipschitzOnWith ?_
    simp only [sub_zero, zero_sub, neg_neg, NNReal.coe_zero, max_eq_left (by linarith : 1 ≤ L + 1),
      a, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ hL1]
    linarith
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-! ## Duhamel Integrating Factor and Lemma C.1 (`steadyStateODE_existence_and_bounds`) -/

private lemma integral_exp_sub_scale {a x : ℝ} (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..x, Real.exp (-a * (x - s)) = (1 / a) * (1 - Real.exp (-a * x)) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun t ↦ (1 / a) * Real.exp (-a * (x - t))) (Real.exp (-a * (x - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun t ↦ -a * (x - t)) a s := by
      convert ((hasDerivAt_id s).const_sub x).const_mul (-a) using 1; · rfl
      ring
    convert (hlin.exp).const_mul (1 / a) using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]; ring

private lemma integral_one_sub_exp_scale {a x : ℝ} (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..x, (1 - Real.exp (-a * s)) = x - (1 / a) * (1 - Real.exp (-a * x)) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun t ↦ t + (1 / a) * Real.exp (-a * t)) (1 - Real.exp (-a * s)) s := by
    intro s _
    have h_id : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have hlin : HasDerivAt (fun t ↦ -a * t) (-a) s := by simpa using h_id.const_mul (-a)
    convert h_id.add ((hlin.exp).const_mul (1 / a)) using 1; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_add]; ring

private def steadySourceTerm (κ Q₀ μ y z : ℝ) : ℝ :=
  3 * reducedFriction κ μ Q₀ y * y / (4 * Q₀) + z ^ 2 / y

private def steadyC1Bound (g Q₀ c_y C_z : ℝ) : ℝ :=
  3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) + C_z ^ 2 / c_y + 1

private lemma steadyC1Bound_pos {g Q₀ c_y C_z : ℝ} (hg : 0 < g) (hQ₀ : 0 < Q₀) (hc_y : 0 < c_y) :
    0 < steadyC1Bound g Q₀ c_y C_z := by unfold steadyC1Bound; positivity

private lemma steadySourceTerm_bounds {g κ Q₀ c_y C_z ε μ y z : ℝ}
    (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀) (hc_y : 0 < c_y) (hε : 0 ≤ ε) (hμ : 0 < μ)
    (hmem : (y, z) ∈ invariantDomain g Q₀ c_y C_z ε) :
    0 ≤ steadySourceTerm κ Q₀ μ y z ∧
      steadySourceTerm κ Q₀ μ y z ≤ steadyC1Bound g Q₀ c_y C_z := by
  have hy_pos : 0 < y := hmem.1
  have hcy : c_y ≤ y := hmem.2.2.1
  have hy_le : y ≤ g * Q₀ / c_y ^ 2 := invariantDomain_y_le hg hQ₀ hc_y hε hmem
  have hz_le : |z| ≤ C_z := hmem.2.2.2
  have hrf_nn : 0 ≤ reducedFriction κ μ Q₀ y := by
    rw [reducedFriction_def]; positivity
  have hrf_le : reducedFriction κ μ Q₀ y ≤ y ^ 2 / Q₀ := by
    rw [reducedFriction_def]
    have hden : κ * Q₀ ≤ 3 * μ * y + κ * Q₀ := by linarith [show 0 < 3 * μ * y by positivity]
    calc
      y ^ 2 * κ / (3 * μ * y + κ * Q₀) ≤ y ^ 2 * κ / (κ * Q₀) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = y ^ 2 / Q₀ := by field_simp
  refine ⟨by unfold steadySourceTerm; positivity, ?_⟩
  unfold steadySourceTerm steadyC1Bound
  have ht1 : 3 * reducedFriction κ μ Q₀ y * y / (4 * Q₀) ≤
      3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) := by
    calc
      3 * reducedFriction κ μ Q₀ y * y / (4 * Q₀)
        ≤ 3 * (y ^ 2 / Q₀) * y / (4 * Q₀) := by gcongr
      _ = 3 * y ^ 3 / (4 * Q₀ ^ 2) := by ring
      _ ≤ 3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) := by gcongr
  have ht2 : z ^ 2 / y ≤ C_z ^ 2 / c_y := by
    have hz2 : z ^ 2 ≤ C_z ^ 2 := by nlinarith [abs_nonneg z, sq_abs z]
    exact div_le_div₀ (sq_nonneg C_z) hz2 hc_y hcy
  linarith

private lemma damping_continuousOn {g Q₀ c_y T : ℝ}
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_lb : ∀ s ∈ Icc (0 : ℝ) T, c_y ≤ y s) (hc_y : 0 < c_y) :
    ContinuousOn (fun s ↦ steadyStateDamping g Q₀ (y s)) (Icc 0 T) := by
  unfold steadyStateDamping
  exact (continuousOn_const.div (hy_cont.pow 2)
    fun s hs ↦ pow_ne_zero 2 (by linarith [hy_lb s hs])).sub hy_cont

/-- Linear integrating-factor Duhamel representation on `[0, T]` for any `C¹` function `u`
solving `u' = -(Γ(y) / (4μ)) u + R`. -/
private lemma linear_duhamel_Icc {g c_y Q₀ μ u₀ T : ℝ}
    (hc_y : 0 < c_y) (hT : 0 ≤ T)
    {y u R : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_lb : ∀ s ∈ Icc (0 : ℝ) T, c_y ≤ y s)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hR_cont : ContinuousOn R (Icc 0 T))
    (hu0 : u 0 = u₀)
    (hu_deriv : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt u (-(steadyStateDamping g Q₀ (y s) / (4 * μ)) * u s + R s) (Icc 0 T) s) :
    ∀ x ∈ Icc (0 : ℝ) T,
      u x =
        u₀ * Real.exp (-(1 / (4 * μ)) * ∫ s in (0 : ℝ)..x, steadyStateDamping g Q₀ (y s)) +
        ∫ s in (0 : ℝ)..x,
          Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) * R s := by
  let y_ext : ℝ → ℝ := fun s ↦ max c_y (y (projIcc 0 T hT s))
  have hy_ext_cont : Continuous y_ext :=
    continuous_const.max (hy_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc 0 T hT s).2)
  have hy_ext_eq : ∀ s ∈ Icc (0 : ℝ) T, y_ext s = y s := fun s hs ↦ by
    simp [y_ext, projIcc_of_mem hT hs, max_eq_right (hy_lb s hs)]
  let Γ_ext : ℝ → ℝ := fun s ↦ steadyStateDamping g Q₀ (y_ext s)
  have hΓ_ext_cont : Continuous Γ_ext := by
    unfold Γ_ext steadyStateDamping
    exact (continuous_const.div (hy_ext_cont.pow 2)
      fun s ↦ pow_ne_zero 2 (by linarith [le_max_left c_y (y (projIcc 0 T hT s))])).sub
      hy_ext_cont
  have hΓ_eq : ∀ s ∈ Icc (0 : ℝ) T, Γ_ext s = steadyStateDamping g Q₀ (y s) := fun s hs ↦ by
    simp [Γ_ext, hy_ext_eq s hs]
  let Φ : ℝ → ℝ := fun t ↦ (1 / (4 * μ)) * ∫ s in (0 : ℝ)..t, Γ_ext s
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Γ_ext t / (4 * μ)) t := fun t ↦ by
    convert ((hΓ_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul (1 / (4 * μ)) using 1
    ring
  let w : ℝ → ℝ := fun t ↦ Real.exp (Φ t) * u t
  have hw_deriv : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt w (Real.exp (Φ s) * R s) (Icc 0 T) s := by
    intro s hs
    have h1 := ((hΦ_deriv s).exp).hasDerivWithinAt (s := Icc 0 T)
    have h2 := hu_deriv s hs
    convert h1.mul h2 using 1
    rw [hΓ_eq s hs]
    ring
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (Real.continuous_exp.comp (by fun_prop : Continuous Φ)).continuousOn.mul hu_cont
  have hR'_cont : ContinuousOn (fun s ↦ Real.exp (Φ s) * R s) (Icc 0 T) :=
    (Real.continuous_exp.comp (by fun_prop : Continuous Φ)).continuousOn.mul hR_cont
  intro x hx
  have hsub_icc : Icc (0 : ℝ) x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
  have hftc : ∫ s in (0 : ℝ)..x, Real.exp (Φ s) * R s = w x - w 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
      (hw_cont.mono hsub_icc) (fun s hs ↦ ?_)
      ((hR'_cont.mono (uIcc_of_le hx.1 ▸ hsub_icc)).intervalIntegrable)
    exact ((hw_deriv s (Ioo_subset_Icc_self.trans hsub_icc hs)).hasDerivAt
      (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hx.2))).hasDerivWithinAt
  have hw0 : w 0 = u₀ := by simp [w, Φ, hu0]
  have hint_eq1 : ∫ s in (0 : ℝ)..x, Γ_ext s =
      ∫ s in (0 : ℝ)..x, steadyStateDamping g Q₀ (y s) :=
    intervalIntegral.integral_congr fun s hs ↦
      hΓ_eq s (hsub_icc ((uIcc_of_le hx.1).symm ▸ hs))
  have hint_eq2 : ∀ s ∈ Icc (0 : ℝ) x,
      Φ x - Φ s = (1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ) := by
    intro s hs
    have hsub2 : uIcc s x ⊆ Icc 0 T :=
      (uIcc_subset_Icc (hsub_icc hs) hx).trans (Subset.refl _)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hΓ_ext_cont.intervalIntegrable 0 s : IntervalIntegrable _ volume 0 s)
      (hΓ_ext_cont.intervalIntegrable s x : IntervalIntegrable _ volume s x)
    have hcongr : ∫ τ in s..x, Γ_ext τ = ∫ τ in s..x, steadyStateDamping g Q₀ (y τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ hΓ_eq τ (hsub2 hτ)
    dsimp [Φ]
    rw [← mul_sub, ← hsplit, add_sub_cancel_left, hcongr]
  have hwx : w x = u₀ + ∫ s in (0 : ℝ)..x, Real.exp (Φ s) * R s := by linarith
  have hux : u x = Real.exp (-Φ x) * (u₀ + ∫ s in (0 : ℝ)..x, Real.exp (Φ s) * R s) := by
    calc
      u x = Real.exp (-Φ x) * w x := by
        dsimp [w]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-Φ x) * (u₀ + ∫ s in (0 : ℝ)..x, Real.exp (Φ s) * R s) := by rw [hwx]
  rw [hux, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · dsimp [Φ]
    rw [hint_eq1]
    ring_nf
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ) x := (uIcc_of_le hx.1).symm ▸ hs
    rw [← mul_assoc, ← Real.exp_add, neg_add_eq_sub, ← neg_sub, hint_eq2 s hs']
    ring_nf

private lemma duhamel_bounds_of_invariant
    {g κ Q₀ c_y C_z ε μ y₀ z₀ T : ℝ}
    (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀) (hε : 0 < ε) (hc_y : 0 < c_y) (hμ : 0 < μ)
    (hT : 0 ≤ T)
    {y z : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hz_cont : ContinuousOn z (Icc 0 T))
    (hy0 : y 0 = y₀) (hz0 : z 0 = z₀)
    (hinv : ∀ s ∈ Icc (0 : ℝ) T, (y s, z s) ∈ invariantDomain g Q₀ c_y C_z ε)
    (hode : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt y (z s) (Icc 0 T) s ∧
      HasDerivWithinAt z
        (z s * (y s - g * Q₀ / y s ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ (y s) (z s))
        (Icc 0 T) s) :
    let C₁ := steadyC1Bound g Q₀ c_y C_z
    (∀ x ∈ Icc (0 : ℝ) T,
      |z x| ≤ |z₀| * Real.exp (-ε * x / (4 * μ)) +
        C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ)))) ∧
    (∀ x ∈ Icc (0 : ℝ) T,
      |y x - y₀| ≤ (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) * |z₀| +
        C₁ * (4 * μ / ε) * (x - (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))))) := by
  intro C₁
  have hy_lb : ∀ s ∈ Icc (0 : ℝ) T, c_y ≤ y s := fun s hs ↦ (hinv s hs).2.2.1
  have hΓ_cont := damping_continuousOn (g := g) (Q₀ := Q₀) hy_cont hy_lb hc_y
  have hR_cont : ContinuousOn (fun s ↦ steadySourceTerm κ Q₀ μ (y s) (z s)) (Icc 0 T) := by
    intro s hs
    unfold steadySourceTerm
    simp only [reducedFriction_def]
    refine (((continuousOn_const.mul
      (((hy_cont.pow 2).mul continuousOn_const).div
        ((continuousOn_const.mul hy_cont).add continuousOn_const)
        fun t ht ↦ ne_of_gt (by
          have ht1 : 0 < y t := (hinv t ht).1
          simp only [Pi.add_apply, Pi.mul_apply]
          nlinarith [ht1]))).mul hy_cont).div_const
      (4 * Q₀) s hs).add
      (((hz_cont.pow 2).div hy_cont fun t ht ↦ (hinv t ht).1.ne') s hs)
  have hz_ode : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt z
        (-(steadyStateDamping g Q₀ (y s) / (4 * μ)) * z s +
          steadySourceTerm κ Q₀ μ (y s) (z s))
        (Icc 0 T) s := by
    intro s hs
    convert (hode s hs).2 using 1
    unfold steadyStateDamping
    ring
  have hduh := linear_duhamel_Icc (g := g) (Q₀ := Q₀) hc_y hT hy_cont hy_lb
    hz_cont hR_cont hz0 hz_ode
  have ha_ne : (ε / (4 * μ)) ≠ 0 := by positivity
  have hz_bd : ∀ x ∈ Icc (0 : ℝ) T,
      |z x| ≤ |z₀| * Real.exp (-ε * x / (4 * μ)) +
        C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
    intro x hx
    rw [hduh x hx]
    have hsub_icc : Icc (0 : ℝ) x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
    have hΓ_ge : ∀ τ ∈ Icc (0 : ℝ) x, ε ≤ steadyStateDamping g Q₀ (y τ) := fun τ hτ ↦
      le_of_lt (hinv τ (hsub_icc hτ)).2.1
    have hint0 : ε * x ≤ ∫ s in (0 : ℝ)..x, steadyStateDamping g Q₀ (y s) := by
      have := intervalIntegral.integral_mono_on (μ := volume) hx.1 intervalIntegrable_const
        ((hΓ_cont.mono (uIcc_of_le hx.1 ▸ hsub_icc)).intervalIntegrable) hΓ_ge
      simpa [mul_comm] using this
    have hexp0 : Real.exp (-(1 / (4 * μ)) * ∫ s in (0 : ℝ)..x, steadyStateDamping g Q₀ (y s)) ≤
        Real.exp (-ε * x / (4 * μ)) := by
      apply Real.exp_le_exp.mpr
      have : -(1 / (4 * μ)) * (ε * x) = -ε * x / (4 * μ) := by ring
      nlinarith [show 0 < 1 / (4 * μ) by positivity]
    have hint_dom : ∀ s ∈ Icc (0 : ℝ) x,
        Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
          steadySourceTerm κ Q₀ μ (y s) (z s) ≤
        C₁ * Real.exp (-(ε / (4 * μ)) * (x - s)) := by
      intro s hs
      have hsx : Icc s x ⊆ Icc 0 x := Icc_subset_Icc_left hs.1
      have hint_s := intervalIntegral.integral_mono_on (μ := volume) hs.2 intervalIntegrable_const
        ((hΓ_cont.mono (uIcc_of_le hs.2 ▸ (hsx.trans hsub_icc))).intervalIntegrable)
        (fun τ hτ ↦ hΓ_ge τ (hsx hτ))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hint_s
      have hexp_s : Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) ≤
          Real.exp (-(ε / (4 * μ)) * (x - s)) := by
        apply Real.exp_le_exp.mpr
        have : -(1 / (4 * μ)) * ((x - s) * ε) = -(ε / (4 * μ)) * (x - s) := by ring
        nlinarith [show 0 < 1 / (4 * μ) by positivity]
      obtain ⟨hR0, hR1⟩ := steadySourceTerm_bounds hg hκ hQ₀ hc_y hε.le hμ (hinv s (hsub_icc hs))
      calc
        Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
            steadySourceTerm κ Q₀ μ (y s) (z s)
          ≤ Real.exp (-(ε / (4 * μ)) * (x - s)) * C₁ :=
            mul_le_mul hexp_s hR1 hR0 (Real.exp_nonneg _)
        _ = C₁ * Real.exp (-(ε / (4 * μ)) * (x - s)) := mul_comm _ _
    have hint_bd :
        |∫ s in (0 : ℝ)..x,
          Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
            steadySourceTerm κ Q₀ μ (y s) (z s)| ≤
        C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
      have hnonneg : ∀ s ∈ Icc (0 : ℝ) x,
          0 ≤ Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
            steadySourceTerm κ Q₀ μ (y s) (z s) := fun s hs ↦
        mul_nonneg (Real.exp_nonneg _)
          (steadySourceTerm_bounds hg hκ hQ₀ hc_y hε.le hμ (hinv s (hsub_icc hs))).1
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..x,
          Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
            steadySourceTerm κ Q₀ μ (y s) (z s) :=
        intervalIntegral.integral_nonneg hx.1 hnonneg
      rw [abs_of_nonneg hint_nn]
      have hdom_int : IntervalIntegrable (fun s ↦ C₁ * Real.exp (-(ε / (4 * μ)) * (x - s)))
          volume 0 x := Continuous.intervalIntegrable (by fun_prop) 0 x
      have hlhs_int : IntervalIntegrable
          (fun s ↦ Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
            steadySourceTerm κ Q₀ μ (y s) (z s)) volume 0 x := by
        have h1 : ContinuousOn (fun s ↦
            Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ))) (Icc 0 x) := by
          let y_e : ℝ → ℝ := fun τ ↦ max c_y (y (projIcc 0 T hT τ))
          have hy_ec : Continuous y_e :=
            continuous_const.max (hy_cont.comp_continuous
              (continuous_subtype_val.comp continuous_projIcc) fun τ ↦ (projIcc 0 T hT τ).2)
          let Γ_e : ℝ → ℝ := fun τ ↦ steadyStateDamping g Q₀ (y_e τ)
          have hΓ_ec : Continuous Γ_e := by
            unfold Γ_e steadyStateDamping
            exact (continuous_const.div (hy_ec.pow 2)
              fun τ ↦ pow_ne_zero 2 (by linarith [le_max_left c_y (y (projIcc 0 T hT τ))])).sub
              hy_ec
          have hdiff_int : ∀ s : ℝ, ∫ τ in s..x, Γ_e τ =
              (∫ τ in (0 : ℝ)..x, Γ_e τ) - ∫ τ in (0 : ℝ)..s, Γ_e τ := fun s ↦ by
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (hΓ_ec.intervalIntegrable 0 s : IntervalIntegrable _ volume 0 s)
              (hΓ_ec.intervalIntegrable s x : IntervalIntegrable _ volume s x)
            linarith
          have hprim : Continuous (fun s ↦ ∫ τ in s..x, Γ_e τ) := by
            have hfn : (fun s ↦ ∫ τ in s..x, Γ_e τ) =
                fun s ↦ (∫ τ in (0 : ℝ)..x, Γ_e τ) - ∫ τ in (0 : ℝ)..s, Γ_e τ :=
              funext hdiff_int
            rw [hfn]
            exact continuous_const.sub
              (intervalIntegral.continuous_primitive (fun a b ↦ hΓ_ec.intervalIntegrable a b) 0)
          have hce : ContinuousOn (fun s ↦ Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, Γ_e τ))
              (Icc 0 x) :=
            (Real.continuous_exp.comp (continuous_const.mul hprim)).continuousOn
          refine hce.congr fun s hs ↦ ?_
          congr 2
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          have hτ' : τ ∈ Icc 0 T := hsub_icc (uIcc_subset_Icc hs ⟨hx.1, le_rfl⟩ hτ)
          simp [Γ_e, y_e, projIcc_of_mem hT hτ', max_eq_right (hinv τ hτ').2.2.1]
        exact ((h1.mul (hR_cont.mono hsub_icc)).mono
          (uIcc_of_le hx.1 ▸ Subset.refl _)).intervalIntegrable
      calc
        ∫ s in (0 : ℝ)..x,
            Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
              steadySourceTerm κ Q₀ μ (y s) (z s)
          ≤ ∫ s in (0 : ℝ)..x, C₁ * Real.exp (-(ε / (4 * μ)) * (x - s)) :=
            intervalIntegral.integral_mono_on hx.1 hlhs_int hdom_int hint_dom
        _ = C₁ * ∫ s in (0 : ℝ)..x, Real.exp (-(ε / (4 * μ)) * (x - s)) :=
            intervalIntegral.integral_const_mul _ _
        _ = C₁ * ((1 / (ε / (4 * μ))) * (1 - Real.exp (-(ε / (4 * μ)) * x))) := by
            rw [integral_exp_sub_scale ha_ne]
        _ = C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
            have h1 : 1 / (ε / (4 * μ)) = 4 * μ / ε := by field_simp
            have h2 : -(ε / (4 * μ)) * x = -ε * x / (4 * μ) := by ring
            rw [h1, h2]
            ring
    calc
      |z₀ * Real.exp (-(1 / (4 * μ)) * ∫ s in (0 : ℝ)..x, steadyStateDamping g Q₀ (y s)) +
          ∫ s in (0 : ℝ)..x,
            Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
              steadySourceTerm κ Q₀ μ (y s) (z s)|
        ≤ |z₀ * Real.exp (-(1 / (4 * μ)) * ∫ s in (0 : ℝ)..x, steadyStateDamping g Q₀ (y s))| +
            |∫ s in (0 : ℝ)..x,
              Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
                steadySourceTerm κ Q₀ μ (y s) (z s)| := abs_add_le _ _
      _ = |z₀| * Real.exp (-(1 / (4 * μ)) * ∫ s in (0 : ℝ)..x, steadyStateDamping g Q₀ (y s)) +
            |∫ s in (0 : ℝ)..x,
              Real.exp (-(1 / (4 * μ)) * ∫ τ in s..x, steadyStateDamping g Q₀ (y τ)) *
                steadySourceTerm κ Q₀ μ (y s) (z s)| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |z₀| * Real.exp (-ε * x / (4 * μ)) +
            C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
            gcongr
  refine ⟨hz_bd, fun x hx ↦ ?_⟩
  have hsub_icc : Icc (0 : ℝ) x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
  have hy_ftc : ∫ s in (0 : ℝ)..x, z s = y x - y₀ := by
    rw [← hy0]
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
      (hy_cont.mono hsub_icc) (fun s hs ↦ ?_)
      ((hz_cont.mono (uIcc_of_le hx.1 ▸ hsub_icc)).intervalIntegrable)
    exact ((hode s (Ioo_subset_Icc_self.trans hsub_icc hs)).1.hasDerivAt
      (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hx.2))).hasDerivWithinAt
  have hy_eq : y x - y₀ = ∫ s in (0 : ℝ)..x, z s := hy_ftc.symm
  rw [hy_eq]
  have h_abs_int : |∫ s in (0 : ℝ)..x, z s| ≤ ∫ s in (0 : ℝ)..x, |z s| :=
    intervalIntegral.abs_integral_le_integral_abs hx.1
  have h_rhs_int : IntervalIntegrable
      (fun s ↦ |z₀| * Real.exp (-ε * s / (4 * μ)) +
        C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * s / (4 * μ)))) volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) 0 x
  have h_int_le := intervalIntegral.integral_mono_on hx.1
    ((hz_cont.abs.mono (uIcc_of_le hx.1 ▸ hsub_icc)).intervalIntegrable) h_rhs_int
    (fun s hs ↦ hz_bd s (hsub_icc hs))
  have h_eval : ∫ s in (0 : ℝ)..x,
      (|z₀| * Real.exp (-ε * s / (4 * μ)) +
        C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * s / (4 * μ)))) =
      (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) * |z₀| +
        C₁ * (4 * μ / ε) * (x - (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ)))) := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 x)
        (Continuous.intervalIntegrable (by fun_prop) 0 x),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have he1 : ∫ s in (0 : ℝ)..x, Real.exp (-ε * s / (4 * μ)) =
        (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun t ↦ -(4 * μ / ε) * Real.exp (-ε * t / (4 * μ)))
            (Real.exp (-ε * s / (4 * μ))) s := fun s _ ↦ by
        have hl : HasDerivAt (fun t ↦ -ε * t / (4 * μ)) (-ε / (4 * μ)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-ε)).div_const (4 * μ)
        convert (hl.exp).const_mul (-(4 * μ / ε)) using 1; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 x)]
      simp only [mul_zero, zero_div, Real.exp_zero, mul_one]; ring
    have he2 : ∫ s in (0 : ℝ)..x, (1 - Real.exp (-ε * s / (4 * μ))) =
        x - (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) := by
      have hrew : (fun s : ℝ ↦ 1 - Real.exp (-ε * s / (4 * μ))) =
          fun s : ℝ ↦ 1 - Real.exp (-(ε / (4 * μ)) * s) := by ext s; ring_nf
      rw [hrew, integral_one_sub_exp_scale ha_ne]
      have h1 : 1 / (ε / (4 * μ)) = 4 * μ / ε := by field_simp
      have h2 : -(ε / (4 * μ)) * x = -ε * x / (4 * μ) := by ring
      rw [h1, h2]
    rw [he1, he2]; ring
  linarith

private lemma damping_lipschitz_bound {g Q₀ c_y y₀ y : ℝ}
    (hg : 0 < g) (hQ₀ : 0 < Q₀) (hc_y : 0 < c_y)
    (hy₀_lo : c_y ≤ y₀) (hy₀_hi : y₀ ≤ g * Q₀ / c_y ^ 2)
    (hy_lo : c_y ≤ y) (hy_hi : y ≤ g * Q₀ / c_y ^ 2) :
    |steadyStateDamping g Q₀ y - steadyStateDamping g Q₀ y₀| ≤
      (2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6 + 1) * |y - y₀| := by
  have hy₀_ne : y₀ ≠ 0 := by linarith
  have hy_ne : y ≠ 0 := by linarith
  have hdiff :
      steadyStateDamping g Q₀ y - steadyStateDamping g Q₀ y₀ =
        g * Q₀ * ((y₀ - y) * (y₀ + y)) / (y ^ 2 * y₀ ^ 2) - (y - y₀) := by
    unfold steadyStateDamping
    field_simp
    ring
  rw [hdiff]
  have habs_sub : |y₀ - y| = |y - y₀| := abs_sub_comm y₀ y
  have hsum_le : y₀ + y ≤ 2 * (g * Q₀ / c_y ^ 2) := by linarith
  have hden_ge : c_y ^ 4 ≤ y ^ 2 * y₀ ^ 2 := by
    have h1 : c_y ^ 2 ≤ y ^ 2 := by nlinarith
    have h2 : c_y ^ 2 ≤ y₀ ^ 2 := by nlinarith
    calc
      c_y ^ 4 = c_y ^ 2 * c_y ^ 2 := by ring
      _ ≤ y ^ 2 * y₀ ^ 2 := mul_le_mul h1 h2 (sq_nonneg c_y) (sq_nonneg y)
  have hfrac :
      |g * Q₀ * ((y₀ - y) * (y₀ + y)) / (y ^ 2 * y₀ ^ 2)| ≤
        (2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6) * |y - y₀| := by
    have hden_pos : 0 < y ^ 2 * y₀ ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith : 0 < y)) (sq_pos_of_pos (by linarith : 0 < y₀))
    rw [abs_div, abs_mul, abs_mul, abs_mul (y₀ - y), abs_of_pos hg, abs_of_pos hQ₀,
      abs_of_pos hden_pos, abs_of_pos (by linarith : 0 < y₀ + y), habs_sub]
    calc
      g * Q₀ * (|y - y₀| * (y₀ + y)) / (y ^ 2 * y₀ ^ 2)
        ≤ g * Q₀ * (|y - y₀| * (2 * (g * Q₀ / c_y ^ 2))) / c_y ^ 4 := by
          gcongr
      _ = (2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6) * |y - y₀| := by
          field_simp
  calc
    |g * Q₀ * ((y₀ - y) * (y₀ + y)) / (y ^ 2 * y₀ ^ 2) - (y - y₀)|
      ≤ |g * Q₀ * ((y₀ - y) * (y₀ + y)) / (y ^ 2 * y₀ ^ 2)| + |y - y₀| := abs_sub _ _
    _ ≤ (2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6) * |y - y₀| + |y - y₀| := by gcongr
    _ = (2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6 + 1) * |y - y₀| := by ring

private lemma mem_invariantDomain_step_z_boundary
    {L g κ Q₀ c_y C_z ε μ y₀ z₀ : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀)
    (hε : 0 < ε) (hc_y : 0 < c_y) (hC_z : 0 < C_z) (hμ : 0 < μ)
    (hμ4 : 4 * μ * steadyC1Bound g Q₀ c_y C_z ≤ ε * C_z)
    (hinit : (y₀, z₀) ∈ invariantDomain g Q₀ c_y C_z (2 * ε))
    {z : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc 0 L))
    (hz0 : z 0 = z₀) (hz0_abs : |z₀| = C_z)
    (hd0 : HasDerivWithinAt z
      (z₀ * (y₀ - g * Q₀ / y₀ ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ y₀ z₀)
      (Icc 0 L) 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), |z r| ≤ C_z := by
  obtain ⟨hR0, hR1⟩ := steadySourceTerm_bounds hg hκ hQ₀ hc_y (by positivity) hμ hinit
  have hΓ0 : 2 * ε < g * Q₀ / y₀ ^ 2 - y₀ := hinit.2.1
  have hsub0 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 L \ {0}] 0 :=
    nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsGT hL) fun r hr ↦
      ⟨⟨hr.1.le, hr.2.le⟩, hr.1.ne'⟩)
  have hsl : Filter.Tendsto (fun r ↦ (r - 0)⁻¹ * (z r - z 0)) (𝓝[>] 0)
      (𝓝 (z₀ * (y₀ - g * Q₀ / y₀ ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ y₀ z₀)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left hsub0
  have hzc0 : Filter.Tendsto z (𝓝[>] 0) (𝓝 z₀) := by
    rw [← hz0]
    exact (hz_cont 0 ⟨le_rfl, hL.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsGT hL)
        fun r hr ↦ ⟨hr.1.le, hr.2.le⟩))
  rcases (abs_eq hC_z.le).mp hz0_abs with hz0_pos | hz0_neg
  · have hderiv_neg :
        z₀ * (y₀ - g * Q₀ / y₀ ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ y₀ z₀ < 0 := by
      rw [hz0_pos] at hR1 ⊢
      have h1 : C_z * (y₀ - g * Q₀ / y₀ ^ 2) < -(2 * ε * C_z) := by nlinarith
      have h2 : C_z * (y₀ - g * Q₀ / y₀ ^ 2) / (4 * μ) < -(2 * ε * C_z) / (4 * μ) :=
        div_lt_div_of_pos_right h1 (by positivity)
      have h3 : steadySourceTerm κ Q₀ μ y₀ C_z ≤ ε * C_z / (4 * μ) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hR1 (by positivity : (0 : ℝ) ≤ 4 * μ)
        linarith
      have h4 : -(2 * ε * C_z) / (4 * μ) + ε * C_z / (4 * μ) < 0 := by
        have : -(2 * ε * C_z) / (4 * μ) + ε * C_z / (4 * μ) = -(ε * C_z) / (4 * μ) := by ring
        rw [this]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    filter_upwards [self_mem_nhdsWithin, hsl.eventually (gt_mem_nhds hderiv_neg),
      hzc0.eventually (lt_mem_nhds (by linarith : 0 < z₀))] with r (hr_pos : 0 < r) hslope hr_gt0
    rw [sub_zero, hz0] at hslope
    have hzr_lt : z r < z₀ := by
      have := mul_lt_mul_of_pos_left hslope hr_pos
      rw [mul_inv_cancel_left₀ hr_pos.ne'] at this
      linarith
    rw [abs_of_pos hr_gt0]
    linarith
  · have hderiv_pos :
        0 < z₀ * (y₀ - g * Q₀ / y₀ ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ y₀ z₀ := by
      rw [hz0_neg] at hR0 ⊢
      have h1 : 2 * ε * C_z < (-C_z) * (y₀ - g * Q₀ / y₀ ^ 2) := by nlinarith
      have h2 : 0 < (-C_z) * (y₀ - g * Q₀ / y₀ ^ 2) / (4 * μ) :=
        div_pos (by nlinarith [h1, hε, hC_z]) (by positivity)
      exact add_pos_of_pos_of_nonneg h2 hR0
    filter_upwards [self_mem_nhdsWithin, hsl.eventually (lt_mem_nhds hderiv_pos),
      hzc0.eventually (gt_mem_nhds (by linarith : z₀ < 0))] with r (hr_pos : 0 < r) hslope hr_lt0
    rw [sub_zero, hz0] at hslope
    have hzr_gt : z₀ < z r := by
      have := mul_lt_mul_of_pos_left hslope hr_pos
      rw [mul_inv_cancel_left₀ hr_pos.ne'] at this
      linarith
    rw [abs_of_neg hr_lt0]
    linarith [hz0_neg]

private lemma mem_invariantDomain_step
    {L g κ Q₀ c_y C_z ε η μ y₀ z₀ t u : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀)
    (hε : 0 < ε) (hc_y : 0 < c_y) (hC_z : 0 < C_z) (hη : 0 < η) (hμ : 0 < μ)
    (hμ1 : (4 * μ / ε) * (C_z + steadyC1Bound g Q₀ c_y C_z * L) ≤ η / 4)
    (hμ2 : (2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6 + 1) *
      ((4 * μ / ε) * (C_z + steadyC1Bound g Q₀ c_y C_z * L)) ≤ ε / 4)
    (hμ3 : steadyC1Bound g Q₀ c_y C_z * (4 * μ / ε) ≤ C_z / 2)
    (hμ4 : 4 * μ * steadyC1Bound g Q₀ c_y C_z ≤ ε * C_z)
    (hinit : (y₀, z₀) ∈ invariantDomain g Q₀ c_y C_z (2 * ε))
    (hmargin : c_y + η ≤ y₀)
    {y z : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 L)) (hz_cont : ContinuousOn z (Icc 0 L))
    (hy0 : y 0 = y₀) (hz0 : z 0 = z₀)
    (hode_if : ∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain g Q₀ c_y C_z ε →
      HasDerivWithinAt y (z x) (Icc 0 L) x ∧
      HasDerivWithinAt z
        (z x * (y x - g * Q₀ / y x ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ (y x) (z x))
        (Icc 0 L) x)
    (ht_ico : t ∈ Ico 0 L) (hu : u ∈ Ioi t)
    (htS : ∀ r ∈ Icc 0 t,
      c_y + η / 4 ≤ y r ∧ (5 / 4) * ε * y r ^ 2 ≤ g * Q₀ - y r ^ 3 ∧ |z r| ≤ C_z) :
    ∃ w ∈ Ioc t u, ∀ r ∈ Icc 0 w,
      c_y + η / 4 ≤ y r ∧ (5 / 4) * ε * y r ^ 2 ≤ g * Q₀ - y r ^ 3 ∧ |z r| ≤ C_z := by
  let P : ℝ → Prop := fun r ↦
    c_y + η / 4 ≤ y r ∧ (5 / 4) * ε * y r ^ 2 ≤ g * Q₀ - y r ^ 3 ∧ |z r| ≤ C_z
  have hP_to_inv : ∀ r, P r → (y r, z r) ∈ invariantDomain g Q₀ c_y C_z ε := by
    intro r hr
    have hy_pos : 0 < y r := by linarith [hr.1]
    have hdiv : ε < g * Q₀ / y r ^ 2 - y r := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos hy_pos)]
      nlinarith [sq_pos_of_pos hy_pos, hr.2.1]
    exact ⟨hy_pos, hdiv, by linarith [hr.1], hr.2.2⟩
  have ht_icc : t ∈ Icc 0 L := Ico_subset_Icc_self ht_ico
  have hsub_t : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc_right ht_icc.2
  have hinv_t : ∀ s ∈ Icc 0 t, (y s, z s) ∈ invariantDomain g Q₀ c_y C_z ε := fun s hs ↦
    hP_to_inv s (htS s hs)
  have hode_t : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt y (z s) (Icc 0 t) s ∧
      HasDerivWithinAt z
        (z s * (y s - g * Q₀ / y s ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ (y s) (z s))
        (Icc 0 t) s := fun s hs ↦
    ⟨(hode_if s (hsub_t hs) (hinv_t s hs)).1.mono hsub_t,
     (hode_if s (hsub_t hs) (hinv_t s hs)).2.mono hsub_t⟩
  obtain ⟨hz_bd, hy_bd⟩ := duhamel_bounds_of_invariant hg hκ hQ₀ hε hc_y hμ ht_icc.1
    (hy_cont.mono hsub_t) (hz_cont.mono hsub_t) hy0 hz0 hinv_t hode_t
  set C₁ := steadyC1Bound g Q₀ c_y C_z
  have hexp_ge : 0 ≤ Real.exp (-ε * t / (4 * μ)) := Real.exp_nonneg _
  have hexp_le : Real.exp (-ε * t / (4 * μ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [ht_icc.1]) (by positivity))
  have hy_diff : |y t - y₀| ≤ (4 * μ / ε) * (C_z + C₁ * L) := by
    have hyt := hy_bd t ⟨ht_icc.1, le_rfl⟩
    have h1 : (4 * μ / ε) * (1 - Real.exp (-ε * t / (4 * μ))) * |z₀| ≤ (4 * μ / ε) * C_z := by
      have : (1 - Real.exp (-ε * t / (4 * μ))) * |z₀| ≤ 1 * C_z :=
        mul_le_mul (by linarith) hinit.2.2.2 (abs_nonneg _) zero_le_one
      nlinarith [show 0 < 4 * μ / ε by positivity]
    have h2 : C₁ * (4 * μ / ε) * (t - (4 * μ / ε) * (1 - Real.exp (-ε * t / (4 * μ)))) ≤
        (4 * μ / ε) * (C₁ * L) := by
      have hC1_pos : 0 < C₁ := steadyC1Bound_pos hg hQ₀ hc_y
      have hsub_le : t - (4 * μ / ε) * (1 - Real.exp (-ε * t / (4 * μ))) ≤ L := by
        have : 0 ≤ (4 * μ / ε) * (1 - Real.exp (-ε * t / (4 * μ))) := by
          have : 0 < 4 * μ / ε := by positivity
          nlinarith
        linarith [ht_icc.2]
      have hmul := mul_le_mul_of_nonneg_left hsub_le
        (mul_nonneg hC1_pos.le (by positivity : (0 : ℝ) ≤ 4 * μ / ε))
      linarith
    linarith
  have hy_strict1 : c_y + η / 4 < y t := by
    have h1 := (abs_le.mp hy_diff).1
    change -(4 * μ / ε * (C_z + C₁ * L)) ≤ y t - y₀ at h1
    linarith [neg_le_neg hμ1]
  have hy_t_hi : y t ≤ g * Q₀ / c_y ^ 2 :=
    invariantDomain_y_le hg hQ₀ hc_y hε.le (hinv_t t ⟨ht_icc.1, le_rfl⟩)
  have hy₀_t_hi : y₀ ≤ g * Q₀ / c_y ^ 2 :=
    invariantDomain_y_le hg hQ₀ hc_y (by positivity) hinit
  have hΓ_diff := damping_lipschitz_bound hg hQ₀ hc_y hinit.2.2.1 hy₀_t_hi
    (by linarith : c_y ≤ y t) hy_t_hi
  have hΓ_strict : (5 / 4) * ε < steadyStateDamping g Q₀ (y t) := by
    have h1 := (abs_le.mp hΓ_diff).1
    have h2 : steadyStateDamping g Q₀ y₀ > 2 * ε := hinit.2.1
    have h3 : (2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6 + 1) * |y t - y₀| ≤ ε / 4 :=
      le_trans (mul_le_mul_of_nonneg_left hy_diff (by positivity)) hμ2
    linarith [neg_le_neg h3]
  have hpoly_strict : (5 / 4) * ε * y t ^ 2 < g * Q₀ - y t ^ 3 := by
    have hy_pos : 0 < y t := by linarith
    have hΓ' : (5 / 4) * ε < g * Q₀ / y t ^ 2 - y t := hΓ_strict
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos hy_pos)] at hΓ'
    nlinarith [sq_pos_of_pos hy_pos]
  have hIoo_nhds : Ioo t L ∈ 𝓝[>] t := Ioo_mem_nhdsGT ht_ico.2
  have hIoo_sub : Ioo t L ⊆ Icc 0 L := fun r hr ↦ ⟨le_trans ht_icc.1 hr.1.le, hr.2.le⟩
  have hev_y : ∀ᶠ r in 𝓝[>] t,
      c_y + η / 4 ≤ y r ∧ (5 / 4) * ε * y r ^ 2 ≤ g * Q₀ - y r ^ 3 := by
    have hc1 : Filter.Tendsto y (𝓝[>] t) (𝓝 (y t)) :=
      (hy_cont t ht_icc).tendsto.mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset hIoo_nhds hIoo_sub))
    have hc2 : Filter.Tendsto (fun r ↦ g * Q₀ - y r ^ 3 - (5 / 4) * ε * y r ^ 2) (𝓝[>] t)
        (𝓝 (g * Q₀ - y t ^ 3 - (5 / 4) * ε * y t ^ 2)) :=
      (tendsto_const_nhds.sub (hc1.pow 3)).sub (tendsto_const_nhds.mul (hc1.pow 2))
    filter_upwards [hc1.eventually (lt_mem_nhds hy_strict1),
      hc2.eventually (lt_mem_nhds (sub_pos.mpr hpoly_strict))]
      with r hr1 hr2
    exact ⟨hr1.le, by linarith⟩
  have hev_z : ∀ᶠ r in 𝓝[>] t, |z r| ≤ C_z := by
    by_cases hzt_lt : |z t| < C_z
    · have hzc : Filter.Tendsto (fun r ↦ |z r|) (𝓝[>] t) (𝓝 (|z t|)) :=
        ((hz_cont t ht_icc).abs).tendsto.mono_left
          (nhdsWithin_le_of_mem (Filter.mem_of_superset hIoo_nhds hIoo_sub))
      filter_upwards [hzc.eventually (gt_mem_nhds hzt_lt)] with r hr
      exact hr.le
    · push Not at hzt_lt
      have hzt_eq : |z t| = C_z := le_antisymm (htS t ⟨ht_icc.1, le_rfl⟩).2.2 hzt_lt
      have ht0 : t = 0 := by
        by_contra ht_ne
        have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 (Ne.symm ht_ne)
        have hexp_lt : Real.exp (-ε * t / (4 * μ)) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith) (by positivity))
        have hzt_bd := hz_bd t ⟨ht_icc.1, le_rfl⟩
        have h1 : |z₀| * Real.exp (-ε * t / (4 * μ)) ≤ C_z * Real.exp (-ε * t / (4 * μ)) :=
          mul_le_mul_of_nonneg_right hinit.2.2.2 hexp_ge
        have h2 : C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * t / (4 * μ))) ≤
            (C_z / 2) * (1 - Real.exp (-ε * t / (4 * μ))) :=
          mul_le_mul_of_nonneg_right hμ3 (by linarith)
        have h3 : C_z * Real.exp (-ε * t / (4 * μ)) +
            (C_z / 2) * (1 - Real.exp (-ε * t / (4 * μ))) < C_z := by nlinarith
        linarith
      subst ht0
      have hz0_abs : |z₀| = C_z := by simpa [hz0] using hzt_eq
      have hd0 := (hode_if 0 ⟨le_rfl, hL.le⟩ (hinv_t 0 ⟨le_rfl, le_rfl⟩)).2
      rw [hy0, hz0] at hd0
      exact mem_invariantDomain_step_z_boundary hL hg hκ hQ₀ hε hc_y hC_z hμ hμ4
        hinit hz_cont hz0 hz0_abs hd0
  have hev_P : ∀ᶠ r in 𝓝[>] t, P r := by
    filter_upwards [hev_y, hev_z] with r hry hrz
    exact ⟨hry.1, hry.2, hrz⟩
  obtain ⟨δ, hδ, hsub_δ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev_P
  let w := min u (t + δ / 2)
  have hw_gt : t < w := lt_min hu (by linarith)
  have hw_le : w ≤ u := min_le_left _ _
  refine ⟨w, ⟨hw_gt, hw_le⟩, fun r hr ↦ ?_⟩
  rcases le_or_gt r t with hrt | hrt
  · exact htS r ⟨hr.1, hrt⟩
  · refine hsub_δ ⟨?_, hrt⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hrt)]
    linarith [min_le_right u (t + δ / 2), hr.2]

/-- Invariance bootstrap on `[0, L]`: any `C¹` solution `(y, z)` on `[0, L]` starting in
`Ω(2ε)` with `y₀ ≥ c_y + η` remains inside `Ω(ε)` on all of `[0, L]` whenever `μ` is below the
explicit threshold. -/
private lemma mem_invariantDomain_Icc
    {L g κ Q₀ c_y C_z ε η μ y₀ z₀ : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀)
    (hε : 0 < ε) (hc_y : 0 < c_y) (hC_z : 0 < C_z) (hη : 0 < η) (hμ : 0 < μ)
    (hμ1 : (4 * μ / ε) * (C_z + steadyC1Bound g Q₀ c_y C_z * L) ≤ η / 4)
    (hμ2 : (2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6 + 1) *
      ((4 * μ / ε) * (C_z + steadyC1Bound g Q₀ c_y C_z * L)) ≤ ε / 4)
    (hμ3 : steadyC1Bound g Q₀ c_y C_z * (4 * μ / ε) ≤ C_z / 2)
    (hμ4 : 4 * μ * steadyC1Bound g Q₀ c_y C_z ≤ ε * C_z)
    (hinit : (y₀, z₀) ∈ invariantDomain g Q₀ c_y C_z (2 * ε))
    (hmargin : c_y + η ≤ y₀)
    {y z : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 L)) (hz_cont : ContinuousOn z (Icc 0 L))
    (hy0 : y 0 = y₀) (hz0 : z 0 = z₀)
    (hode_if : ∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain g Q₀ c_y C_z ε →
      HasDerivWithinAt y (z x) (Icc 0 L) x ∧
      HasDerivWithinAt z
        (z x * (y x - g * Q₀ / y x ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ (y x) (z x))
        (Icc 0 L) x) :
    ∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain g Q₀ c_y C_z ε := by
  let P : ℝ → Prop := fun r ↦
    c_y + η / 4 ≤ y r ∧ (5 / 4) * ε * y r ^ 2 ≤ g * Q₀ - y r ^ 3 ∧ |z r| ≤ C_z
  have hP_to_inv : ∀ r, P r → (y r, z r) ∈ invariantDomain g Q₀ c_y C_z ε := by
    intro r hr
    have hy_pos : 0 < y r := by linarith [hr.1]
    have hdiv : ε < g * Q₀ / y r ^ 2 - y r := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos hy_pos)]
      nlinarith [sq_pos_of_pos hy_pos, hr.2.1]
    exact ⟨hy_pos, hdiv, by linarith [hr.1], hr.2.2⟩
  have hP_closed : IsClosed ({r : ℝ | P r} ∩ Icc 0 L) := by
    refine isSeqClosed_iff_isClosed.mp fun u t hu hlim ↦ ?_
    have ht_icc : t ∈ Icc 0 L :=
      isClosed_Icc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hu n).2)
    have h_in : ∀ n, u n ∈ Icc (0 : ℝ) L := fun n ↦ (hu n).2
    have hy_lim : Filter.Tendsto (fun n ↦ y (u n)) Filter.atTop (𝓝 (y t)) :=
      (hy_cont t ht_icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall h_in))
    have hz_lim : Filter.Tendsto (fun n ↦ z (u n)) Filter.atTop (𝓝 (z t)) :=
      (hz_cont t ht_icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall h_in))
    refine ⟨⟨?_, ?_, ?_⟩, ht_icc⟩
    · exact ge_of_tendsto' hy_lim fun n ↦ (hu n).1.1
    · have h_lhs : Filter.Tendsto (fun n ↦ (5 / 4) * ε * y (u n) ^ 2) Filter.atTop
          (𝓝 ((5 / 4) * ε * y t ^ 2)) := tendsto_const_nhds.mul (hy_lim.pow 2)
      have h_rhs : Filter.Tendsto (fun n ↦ g * Q₀ - y (u n) ^ 3) Filter.atTop
          (𝓝 (g * Q₀ - y t ^ 3)) := tendsto_const_nhds.sub (hy_lim.pow 3)
      exact le_of_tendsto_of_tendsto' h_lhs h_rhs fun n ↦ (hu n).1.2.1
    · exact le_of_tendsto' hz_lim.abs fun n ↦ (hu n).1.2.2
  let S : Set ℝ := {t : ℝ | ∀ r ∈ Icc 0 t, P r}
  have hS_closed : IsClosed (S ∩ Icc 0 L) := by
    refine isSeqClosed_iff_isClosed.mp fun u t hu hlim ↦ ?_
    have ht_icc : t ∈ Icc 0 L :=
      isClosed_Icc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hu n).2)
    refine ⟨fun r hr ↦ ?_, ht_icc⟩
    rcases lt_or_eq_of_le hr.2 with hlt | rfl
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (t - r) (sub_pos.mpr hlt)
      have hdist := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at hdist
      exact (hu N).1 r ⟨hr.1, by linarith⟩
    · exact (hP_closed.mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun n ↦ ⟨(hu n).1 (u n) ⟨(hu n).2.1, le_rfl⟩, (hu n).2⟩)).1
  have hP0 : P 0 := by
    dsimp only [P]
    rw [hy0, hz0]
    refine ⟨by linarith, ?_, hinit.2.2.2⟩
    have hy₀_pos : 0 < y₀ := hinit.1
    have hdom0 : 2 * ε < g * Q₀ / y₀ ^ 2 - y₀ := hinit.2.1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos hy₀_pos)] at hdom0
    nlinarith [sq_pos_of_pos hy₀_pos]
  have h0S : 0 ∈ S := fun r hr ↦ by
    have : r = 0 := le_antisymm hr.2 hr.1
    subst this; exact hP0
  have hstep : ∀ t ∈ S ∩ Ico 0 L, ∀ u ∈ Ioi t, (S ∩ Ioc t u).Nonempty := by
    intro t ⟨htS, ht_ico⟩ u hu
    obtain ⟨w, hw_ioc, hw_all⟩ := mem_invariantDomain_step hL hg hκ hQ₀ hε hc_y hC_z hη hμ
      hμ1 hμ2 hμ3 hμ4 hinit hmargin hy_cont hz_cont hy0 hz0 hode_if ht_ico hu htS
    exact ⟨w, ⟨hw_all, hw_ioc⟩⟩
  have hS_icc : Icc 0 L ⊆ S :=
    hS_closed.Icc_subset_of_forall_exists_gt h0S hstep
  exact fun x hx ↦ hP_to_inv x (hS_icc hx x ⟨hx.1, le_rfl⟩)

/-- Existence, uniqueness, invariant-domain confinement, Duhamel-Grönwall bounds, and positivity
of `z_x` at zeros of `z` for the reduced steady-state ODE system (63) (`\label{lem:appendix}` in
Appendix C, repaired with interior margin `y₀ ≥ c_y + η`). -/
theorem steadyStateODE_existence_and_bounds
    {L g κ Q₀ ε c_y C_z η : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀)
    (hε : 0 < ε) (hc_y : 0 < c_y) (hC_z : 0 < C_z) (hη : 0 < η) :
    ∃ μ_star > 0, ∃ C₁ > 0, ∀ μ ∈ Ioo (0 : ℝ) μ_star, ∀ y₀ z₀ : ℝ,
      (y₀, z₀) ∈ invariantDomain g Q₀ c_y C_z (2 * ε) → c_y + η ≤ y₀ →
      ∃ y z : ℝ → ℝ,
        ContDiff ℝ 2 y ∧ ContDiff ℝ 1 z ∧
        y 0 = y₀ ∧ z 0 = z₀ ∧
        (∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain g Q₀ c_y C_z ε) ∧
        (∀ x ∈ Icc (0 : ℝ) L,
          deriv y x = z x ∧
          μ * deriv z x =
            z x * (y x - g * Q₀ / y x ^ 2) / 4 +
            3 * μ * reducedFriction κ μ Q₀ (y x) * y x / (4 * Q₀) +
            μ * z x ^ 2 / y x) ∧
        (∀ y' z' : ℝ → ℝ, ContDiff ℝ 2 y' → ContDiff ℝ 1 z' →
          y' 0 = y₀ → z' 0 = z₀ →
          (∀ x ∈ Icc (0 : ℝ) L, (y' x, z' x) ∈ invariantDomain g Q₀ c_y C_z ε) →
          (∀ x ∈ Icc (0 : ℝ) L,
            deriv y' x = z' x ∧
            μ * deriv z' x =
              z' x * (y' x - g * Q₀ / y' x ^ 2) / 4 +
              3 * μ * reducedFriction κ μ Q₀ (y' x) * y' x / (4 * Q₀) +
              μ * z' x ^ 2 / y' x) →
          EqOn y' y (Icc (0 : ℝ) L) ∧ EqOn z' z (Icc (0 : ℝ) L)) ∧
        (∀ x ∈ Icc (0 : ℝ) L,
          |y x - y₀| ≤
            (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))) * |z₀| +
            C₁ * (4 * μ / ε) *
              (x - (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ))))) ∧
        (∀ x ∈ Icc (0 : ℝ) L,
          |z x| ≤
            |z₀| * Real.exp (-ε * x / (4 * μ)) +
            C₁ * (4 * μ / ε) * (1 - Real.exp (-ε * x / (4 * μ)))) ∧
        (∀ x₀ ∈ Icc (0 : ℝ) L, z x₀ = 0 → 0 < deriv z x₀) := by
  let C₁ := steadyC1Bound g Q₀ c_y C_z
  have hC1_pos : 0 < C₁ := steadyC1Bound_pos hg hQ₀ hc_y
  let L_lip := 2 * g ^ 2 * Q₀ ^ 2 / c_y ^ 6 + 1
  have hL_lip_pos : 0 < L_lip := by dsimp [L_lip]; positivity
  let μ_star := min 1 (min (ε * η / (16 * (C_z + C₁ * L)))
    (min (ε ^ 2 / (16 * L_lip * (C_z + C₁ * L))) (ε * C_z / (8 * C₁))))
  have hμ_star_pos : 0 < μ_star := by
    dsimp [μ_star]
    refine lt_min zero_lt_one (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  refine ⟨μ_star, hμ_star_pos, C₁, hC1_pos, fun μ hμ y₀ z₀ hinit hmargin ↦ ?_⟩
  have hμ_pos : 0 < μ := hμ.1
  have hμ_lt : μ < μ_star := hμ.2
  have hμ1 : (4 * μ / ε) * (C_z + C₁ * L) ≤ η / 4 := by
    have h1 : μ ≤ ε * η / (16 * (C_z + C₁ * L)) :=
      le_trans hμ_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hε (by norm_num : (0 : ℝ) < 4)]
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hμ2 : L_lip * ((4 * μ / ε) * (C_z + C₁ * L)) ≤ ε / 4 := by
    have h1 : μ ≤ ε ^ 2 / (16 * L_lip * (C_z + C₁ * L)) :=
      le_trans hμ_lt.le
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : L_lip * (4 * μ * (C_z + C₁ * L)) / ε ≤ ε / 4 := by
      rw [div_le_div_iff₀ hε (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    convert h2 using 1
    ring
  have hμ3 : C₁ * (4 * μ / ε) ≤ C_z / 2 := by
    have h1 : μ ≤ ε * C_z / (8 * C₁) :=
      le_trans hμ_lt.le
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [mul_div_assoc', div_le_div_iff₀ hε (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hμ4 : 4 * μ * C₁ ≤ ε * C_z := by
    have h1 : μ ≤ ε * C_z / (8 * C₁) :=
      le_trans hμ_lt.le
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨α, hα0, hα_deriv⟩ := exists_clamped_Icc_solution (y₀ := y₀) (z₀ := z₀)
    hL hg hκ hQ₀ hc_y hC_z hμ_pos
  have hα_cont : ContinuousOn α (Icc (-1 : ℝ) (L + 1)) :=
    fun t ht ↦ (hα_deriv t ht).continuousWithinAt
  have hsub_big : Icc (0 : ℝ) L ⊆ Icc (-1 : ℝ) (L + 1) := Icc_subset_Icc (by linarith) (by linarith)
  have hα_inv : ∀ x ∈ Icc (0 : ℝ) L, α x ∈ invariantDomain g Q₀ c_y C_z ε := by
    refine mem_invariantDomain_Icc hL hg hκ hQ₀ hε hc_y hC_z hη hμ_pos
      hμ1 hμ2 hμ3 hμ4 hinit hmargin
      ((continuous_fst.comp_continuousOn hα_cont).mono hsub_big)
      ((continuous_snd.comp_continuousOn hα_cont).mono hsub_big)
      (by simp [hα0]) (by simp [hα0]) fun x hx hmem ↦ ?_
    have hd := (hα_deriv x (hsub_big hx)).mono hsub_big
    rw [clampedSteadyField_eq_of_mem hg hQ₀ hc_y hC_z hε.le hmem] at hd
    have hd1 : HasDerivWithinAt (fun t ↦ (α t).1)
        (smoothSteadyField g κ Q₀ μ (α x)).1 (Icc 0 L) x := hd.fst
    have hd2 : HasDerivWithinAt (fun t ↦ (α t).2)
        (smoothSteadyField g κ Q₀ μ (α x)).2 (Icc 0 L) x := hd.snd
    refine ⟨hd1, ?_⟩
    convert hd2 using 1
    dsimp [smoothSteadyField, steadySourceTerm]
    ring
  let W : Set (ℝ × ℝ) :=
    Ioo (c_y / 2) (g * Q₀ / c_y ^ 2 + c_y + 1) ×ˢ Ioo (-(2 * C_z)) (2 * C_z)
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hinv_W : ∀ x ∈ Icc (0 : ℝ) L, α x ∈ W := fun x hx ↦ by
    have hm := hα_inv x hx
    have hyle := invariantDomain_y_le hg hQ₀ hc_y hε.le hm
    have habs := abs_lt.mp (lt_of_le_of_lt hm.2.2.2 (by linarith : C_z < 2 * C_z))
    exact ⟨⟨by linarith [hm.2.2.1], by linarith⟩, habs⟩
  have hIoo_sub : ∀ r ∈ Ioo (0 : ℝ) 1, Ioo (-r) (L + r) ⊆ Ioo (-1 : ℝ) (L + 1) := fun r hr t ht ↦
    ⟨by linarith [hr.2, ht.1], by linarith [hr.2, ht.2]⟩
  have h_tube : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (-r) (L + r), α t ∈ W := by
    have hcont_ioo : ContinuousOn α (Ioo (-1 : ℝ) (L + 1)) := hα_cont.mono Ioo_subset_Icc_self
    have hpre_open : IsOpen ((Ioo (-1 : ℝ) (L + 1)) ∩ α ⁻¹' W) :=
      hcont_ioo.isOpen_inter_preimage isOpen_Ioo hW_open
    have hsub_pre : Icc (0 : ℝ) L ⊆ (Ioo (-1 : ℝ) (L + 1)) ∩ α ⁻¹' W := fun x hx ↦
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hinv_W x hx⟩
    obtain ⟨δ, hδ_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hpre_open hsub_pre
    let r := min (1 / 2) (δ / 2)
    refine ⟨r, ⟨lt_min (by norm_num) (half_pos hδ_pos),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, fun t ht ↦ ?_⟩
    have ht_thick : t ∈ Metric.thickening δ (Icc (0 : ℝ) L) := by
      rw [Metric.mem_thickening_iff]
      rcases le_total t 0 with ht0 | ht0
      · refine ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonpos ht0]
        linarith [ht.1, min_le_right (1 / 2 : ℝ) (δ / 2)]
      · rcases le_total t L with htL | htL
        · exact ⟨t, ⟨ht0, htL⟩, by simpa using hδ_pos⟩
        · refine ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htL)]
          linarith [ht.2, min_le_right (1 / 2 : ℝ) (δ / 2)]
    exact (hthick ht_thick).2
  obtain ⟨r, hr, hα_W⟩ := h_tube
  have hα_U_deriv : ∀ t ∈ Ioo (-r) (L + r), HasDerivAt α (smoothSteadyField g κ Q₀ μ (α t)) t := by
    intro t ht
    have ht1 : t ∈ Ioo (-1 : ℝ) (L + 1) := hIoo_sub r hr ht
    have hd := (hα_deriv t (Ioo_subset_Icc_self ht1)).hasDerivAt (Icc_mem_nhds ht1.1 ht1.2)
    have hW := hα_W t ht
    have hclamp : clampedSteadyField g κ Q₀ c_y C_z μ (α t) = smoothSteadyField g κ Q₀ μ (α t) := by
      simp [clampedSteadyField, boxClamp_eq_of_mem (Ioo_subset_Icc_self hW.1),
        boxClamp_eq_of_mem (Ioo_subset_Icc_self hW.2)]
    rwa [hclamp] at hd
  have hα_U_cd1 : ContDiffOn ℝ 1 α (Ioo (-r) (L + r)) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr ?_
    refine ⟨fun t ht ↦ (hα_U_deriv t ht).differentiableAt.differentiableWithinAt, ?_⟩
    have heq : EqOn (deriv α) (smoothSteadyField g κ Q₀ μ ∘ α) (Ioo (-r) (L + r)) := fun t ht ↦
      (hα_U_deriv t ht).deriv
    rw [contDiffOn_zero]
    refine ⟨by simp, (((contDiffOn_smoothSteadyField hκ hQ₀ hμ.1).continuousOn).comp
      (HasDerivAt.continuousOn hα_U_deriv) fun t ht ↦ ?_).congr heq⟩
    have hW := hα_W t ht
    exact ⟨lt_trans (half_pos hc_y) hW.1.1, trivial⟩
  have hα_U_cd2 : ContDiffOn ℝ 2 α (Ioo (-r) (L + r)) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mpr ?_
    refine ⟨hα_U_cd1.differentiableOn one_ne_zero, ?_⟩
    have heq : EqOn (deriv α) (smoothSteadyField g κ Q₀ μ ∘ α) (Ioo (-r) (L + r)) := fun t ht ↦
      (hα_U_deriv t ht).deriv
    refine ⟨by simp, (((contDiffOn_smoothSteadyField hκ hQ₀ hμ.1).of_le one_le_two).comp
      hα_U_cd1 fun t ht ↦ ?_).congr heq⟩
    have hW := hα_W t ht
    exact ⟨lt_trans (half_pos hc_y) hW.1.1, trivial⟩
  let χ : ContDiffBump (L / 2) :=
    ⟨L / 2 + r / 3, L / 2 + 2 * r / 3, by have := hr.1; linarith, by linarith [hr.1]⟩
  let y : ℝ → ℝ := fun t ↦ y₀ + χ t * ((α t).1 - y₀)
  let z : ℝ → ℝ := fun t ↦ z₀ + χ t * ((α t).2 - z₀)
  have hyz_eq_ball : ∀ t ∈ Metric.ball (L / 2) χ.rIn, y t = (α t).1 ∧ z t = (α t).2 := by
    intro t ht
    simp [y, z, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)]
  have hyz_eq_Icc : ∀ x ∈ Icc (0 : ℝ) L, y x = (α x).1 ∧ z x = (α x).2 := by
    intro x hx
    apply hyz_eq_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [χ]; constructor <;> linarith [hr.1, hx.1, hx.2]
  have hy_cd2 : ContDiff ℝ 2 y := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases htU : t ∈ Ioo (-r) (L + r)
    · have hU : ContDiffOn ℝ 2 y (Ioo (-r) (L + r)) :=
        contDiffOn_const.add ((χ.contDiff (n := 2)).contDiffOn.mul
          ((contDiff_fst.comp_contDiffOn hα_U_cd2).sub contDiffOn_const))
      exact hU.contDiffAt (isOpen_Ioo.mem_nhds htU)
    · let V := (Metric.closedBall (L / 2) (L / 2 + 2 * r / 3))ᶜ
      have htV : t ∈ V := by
        intro hmem
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
        exact htU ⟨by linarith [hr.1, hmem.1], by linarith [hr.1, hmem.2]⟩
      have hV_eq : EqOn y (fun _ ↦ y₀) V := fun s hs ↦ by
        have hnsupp : s ∉ Function.support χ := by
          rw [χ.support_eq]
          exact fun hb ↦ hs (Metric.ball_subset_closedBall hb)
        simp [y, Function.notMem_support.mp hnsupp]
      exact (contDiffOn_const.congr hV_eq).contDiffAt
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds htV)
  have hz_cd1 : ContDiff ℝ 1 z := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases htU : t ∈ Ioo (-r) (L + r)
    · have hU : ContDiffOn ℝ 1 z (Ioo (-r) (L + r)) :=
        contDiffOn_const.add ((χ.contDiff (n := 1)).contDiffOn.mul
          ((contDiff_snd.comp_contDiffOn hα_U_cd1).sub contDiffOn_const))
      exact hU.contDiffAt (isOpen_Ioo.mem_nhds htU)
    · let V := (Metric.closedBall (L / 2) (L / 2 + 2 * r / 3))ᶜ
      have htV : t ∈ V := by
        intro hmem
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
        exact htU ⟨by linarith [hr.1, hmem.1], by linarith [hr.1, hmem.2]⟩
      have hV_eq : EqOn z (fun _ ↦ z₀) V := fun s hs ↦ by
        have hnsupp : s ∉ Function.support χ := by
          rw [χ.support_eq]
          exact fun hb ↦ hs (Metric.ball_subset_closedBall hb)
        simp [z, Function.notMem_support.mp hnsupp]
      exact (contDiffOn_const.congr hV_eq).contDiffAt
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds htV)
  have hy0 : y 0 = y₀ := by rw [(hyz_eq_Icc 0 ⟨le_rfl, hL.le⟩).1, hα0]
  have hz0 : z 0 = z₀ := by rw [(hyz_eq_Icc 0 ⟨le_rfl, hL.le⟩).2, hα0]
  have hyz_inv : ∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain g Q₀ c_y C_z ε := fun x hx ↦ by
    rw [(hyz_eq_Icc x hx).1, (hyz_eq_Icc x hx).2]; exact hα_inv x hx
  have hyz_ode : ∀ x ∈ Icc (0 : ℝ) L, deriv y x = z x ∧
      μ * deriv z x = z x * (y x - g * Q₀ / y x ^ 2) / 4 +
        3 * μ * reducedFriction κ μ Q₀ (y x) * y x / (4 * Q₀) + μ * z x ^ 2 / y x := by
    intro x hx
    have hxU : x ∈ Ioo (-r) (L + r) := ⟨by linarith [hr.1, hx.1], by linarith [hr.1, hx.2]⟩
    have hxB : x ∈ Metric.ball (L / 2) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [χ]; constructor <;> linarith [hr.1, hx.1, hx.2]
    have hev_y : y =ᶠ[𝓝 x] fun t ↦ (α t).1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxB] with t ht using (hyz_eq_ball t ht).1
    have hev_z : z =ᶠ[𝓝 x] fun t ↦ (α t).2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxB] with t ht using (hyz_eq_ball t ht).2
    have hd_α := hα_U_deriv x hxU
    have hf1 : HasDerivAt (fun t ↦ (α t).1) (smoothSteadyField g κ Q₀ μ (α x)).1 x := hd_α.fst
    have hf2 : HasDerivAt (fun t ↦ (α t).2) (smoothSteadyField g κ Q₀ μ (α x)).2 x := hd_α.snd
    rw [hev_y.deriv_eq, hf1.deriv, hev_z.deriv_eq, hf2.deriv,
      (hyz_eq_Icc x hx).1, (hyz_eq_Icc x hx).2]
    refine ⟨rfl, ?_⟩; dsimp [smoothSteadyField]
    field_simp [(hyz_inv x hx).1.ne', hQ₀.ne', hμ_pos.ne']
  have hyz_uniq : ∀ y' z' : ℝ → ℝ, ContDiff ℝ 2 y' → ContDiff ℝ 1 z' →
      y' 0 = y₀ → z' 0 = z₀ →
      (∀ x ∈ Icc (0 : ℝ) L, (y' x, z' x) ∈ invariantDomain g Q₀ c_y C_z ε) →
      (∀ x ∈ Icc (0 : ℝ) L,
        deriv y' x = z' x ∧
        μ * deriv z' x =
          z' x * (y' x - g * Q₀ / y' x ^ 2) / 4 +
          3 * μ * reducedFriction κ μ Q₀ (y' x) * y' x / (4 * Q₀) +
          μ * z' x ^ 2 / y' x) →
      EqOn y' y (Icc (0 : ℝ) L) ∧ EqOn z' z (Icc (0 : ℝ) L) := by
    intro y' z' hy' hz' hy'0 hz'0 hinv' hode'
    obtain ⟨K, _, hlip, _⟩ :=
      exists_lipschitz_bound_clampedSteadyField hg hκ hQ₀ hc_y hC_z hμ_pos
    let w : ℝ → ℝ × ℝ := fun t ↦ (y' t, z' t)
    have hw_deriv : ∀ t ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt w (clampedSteadyField g κ Q₀ c_y C_z μ (w t)) (Icc (0 : ℝ) L) t := by
      intro t ht
      rw [clampedSteadyField_eq_of_mem hg hQ₀ hc_y hC_z hε.le (hinv' t ht)]
      have h1 : HasDerivWithinAt y' (z' t) (Icc (0 : ℝ) L) t := by
        rw [← (hode' t ht).1]
        exact (hy'.differentiable two_ne_zero t).hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt z'
          (z' t * (y' t - g * Q₀ / y' t ^ 2) / (4 * μ) +
            3 * reducedFriction κ μ Q₀ (y' t) * y' t / (4 * Q₀) +
            z' t ^ 2 / y' t) (Icc (0 : ℝ) L) t := by
        have hdz : deriv z' t =
            z' t * (y' t - g * Q₀ / y' t ^ 2) / (4 * μ) +
            3 * reducedFriction κ μ Q₀ (y' t) * y' t / (4 * Q₀) +
            z' t ^ 2 / y' t := by
          have := (hode' t ht).2
          have hmul : μ * deriv z' t =
              μ * (z' t * (y' t - g * Q₀ / y' t ^ 2) / (4 * μ) +
                3 * reducedFriction κ μ Q₀ (y' t) * y' t / (4 * Q₀) +
                z' t ^ 2 / y' t) := by
            rw [this]; field_simp [(hinv' t ht).1.ne', hQ₀.ne', hμ_pos.ne']
          exact mul_left_cancel₀ hμ_pos.ne' hmul
        rw [← hdz]
        exact (hz'.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
      exact h1.prodMk h2
    have hα_deriv' : ∀ t ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt α (clampedSteadyField g κ Q₀ c_y C_z μ (α t)) (Icc (0 : ℝ) L) t :=
      fun t ht ↦ (hα_deriv t (hsub_big ht)).mono hsub_big
    have hw_sub_eq : ∀ x ∈ Icc (0 : ℝ) L, w x - α x = 0 :=
      eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (fun t ht ↦ ((hw_deriv t ht).continuousWithinAt).sub ((hα_deriv' t ht).continuousWithinAt))
        (fun t ht ↦ by
          have hd_sub :=
            (hw_deriv t (Ico_subset_Icc_self ht)).sub (hα_deriv' t (Ico_subset_Icc_self ht))
          have hmem_nhds : Icc 0 L ∈ 𝓝[≥] t :=
            Filter.mem_of_superset
              (Filter.inter_mem
                (nhdsWithin_le_nhds
                  (Filter.mem_of_superset (Iio_mem_nhds ht.2) (Iio_subset_Iic le_rfl)))
                self_mem_nhdsWithin)
              fun s hs ↦ ⟨le_trans ht.1 hs.2, hs.1⟩
          exact hd_sub.mono_of_mem_nhdsWithin hmem_nhds)
        (by simp [w, hy'0, hz'0, hα0])
        (fun t _ ↦ hlip.norm_sub_le (w t) (α t))
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [(hyz_eq_Icc x hx).1]
      exact sub_eq_zero.mp (congr_arg Prod.fst (hw_sub_eq x hx))
    · rw [(hyz_eq_Icc x hx).2]
      exact sub_eq_zero.mp (congr_arg Prod.snd (hw_sub_eq x hx))
  have hyz_duh := duhamel_bounds_of_invariant hg hκ hQ₀ hε hc_y hμ_pos hL.le
    hy_cd2.continuous.continuousOn hz_cd1.continuous.continuousOn hy0 hz0 hyz_inv
    (fun s hs ↦ ⟨(hyz_ode s hs).1 ▸
      (hy_cd2.differentiable two_ne_zero s).hasDerivAt.hasDerivWithinAt,
      by
        have hdz : deriv z s =
            z s * (y s - g * Q₀ / y s ^ 2) / (4 * μ) + steadySourceTerm κ Q₀ μ (y s) (z s) := by
          have := (hyz_ode s hs).2
          have hmul : μ * deriv z s =
              μ * (z s * (y s - g * Q₀ / y s ^ 2) / (4 * μ) +
                steadySourceTerm κ Q₀ μ (y s) (z s)) := by
            rw [this]; dsimp [steadySourceTerm]
            field_simp [(hyz_inv s hs).1.ne', hQ₀.ne', hμ_pos.ne']; ring
          exact mul_left_cancel₀ hμ_pos.ne' hmul
        rw [← hdz]
        exact (hz_cd1.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt⟩)
  refine ⟨y, z, hy_cd2, hz_cd1, hy0, hz0, hyz_inv, hyz_ode, hyz_uniq, hyz_duh.2, hyz_duh.1, ?_⟩
  intro x₀ hx₀ hz_zero
  have hode0 := (hyz_ode x₀ hx₀).2
  rw [hz_zero] at hode0
  have hy_pos : 0 < y x₀ := (hyz_inv x₀ hx₀).1
  have hrf_pos : 0 < reducedFriction κ μ Q₀ (y x₀) := by
    rw [reducedFriction_def]; positivity
  have hmul_pos : 0 < μ * deriv z x₀ := by
    rw [hode0]
    simp only [zero_mul, zero_div, zero_add, sq, mul_zero, add_zero]
    positivity
  exact pos_of_mul_pos_right hmul_pos hμ_pos.le

/-- Concrete non-vacuity witness for `steadyStateODE_existence_and_bounds` at the Lemma C.1
parameters `g = 1`, `Q₀ = 1`, `c_y = 1 / 2`, `C_z = 2`, `ε = 1` with interior margin `η = 1 / 10`
and initial data `(y₀, z₀) = (3 / 5, -1) ∈ Ω(2ε)`. -/
theorem steadyStateODE_lemmaC1_repaired_witness {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    ((3 / 5 : ℝ), (-1 : ℝ)) ∈ invariantDomain 1 1 (1 / 2) 2 (2 * 1) ∧
      (1 / 2 : ℝ) + 1 / 10 ≤ 3 / 5 ∧
      ∃ μ_star > 0, ∀ μ ∈ Ioo (0 : ℝ) μ_star, ∃ y z : ℝ → ℝ,
        ContDiff ℝ 2 y ∧ ContDiff ℝ 1 z ∧ y 0 = 3 / 5 ∧ z 0 = -1 ∧
        (∀ x ∈ Icc (0 : ℝ) L, (y x, z x) ∈ invariantDomain 1 1 (1 / 2) 2 1) ∧
        (∀ x ∈ Icc (0 : ℝ) L, deriv y x = z x ∧
          μ * deriv z x = z x * (y x - 1 * 1 / y x ^ 2) / 4 +
            3 * μ * reducedFriction κ μ 1 (y x) * y x / (4 * 1) + μ * z x ^ 2 / y x) := by
  have hinit : ((3 / 5 : ℝ), (-1 : ℝ)) ∈ invariantDomain 1 1 (1 / 2) 2 (2 * 1) := by
    rw [mem_invariantDomain_iff]; norm_num
  have hmargin : (1 / 2 : ℝ) + 1 / 10 ≤ 3 / 5 := by norm_num
  obtain ⟨μ_star, hμ_star, _, _, hsol⟩ := steadyStateODE_existence_and_bounds (L := L) (g := 1)
    (κ := κ) (Q₀ := 1) (ε := 1) (c_y := 1 / 2) (C_z := 2) (η := 1 / 10)
    hL zero_lt_one hκ zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hinit, hmargin, μ_star, hμ_star, fun μ hμ ↦ ?_⟩
  obtain ⟨y, z, h1, h2, h3, h4, h5, h6, _⟩ := hsol μ hμ (3 / 5) (-1) hinit hmargin
  exact ⟨y, z, h1, h2, h3, h4, h5, h6⟩

end Papers.arxiv_2603_06411

end
