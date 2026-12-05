/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02198.Defs
public import Papers.arxiv_2608_02198.RadialTopExistence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Top-Eigenvalue Radial Blow-Up and Boundary Collar Barriers (`arXiv:2608.02198`)

Formalization of Section 5.1 (Proposition 5.1) and the $C^2$ boundary collar barrier
construction of Section 5.3 (Proposition 5.13 / `Nbarriers`) of Isabeau Birindelli, Giulio
Galise, and Hitoshi Ishii, *Balance between degenerate elliptic operators and coercive
Hamiltonians* (`arXiv:2608.02198`), under standard Lean axioms.

## Main declarations

* `topBallErgodicConst`, `invOneAddPowInt`, `invOneAddPowIntInv`,
  `exists_radial_blowUp_lambdaN_ball`, `exists_radial_blowUp_lambdaN_ball_center`:
  explicit radial $C^2$ boundary blow-up solution on $B_R(x_0)$ for $p \in (1, 2]$.
* `exists_lambdaN_boundary_barriers`: $C^2$ boundary collar sub- and supersolution barriers on
  bounded $C^2$ domains for $p \in (1, 2]$.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`):
* Section 5.1: `topBallErgodicConst`,
  `exists_radial_blowUp_lambdaN_ball`, `exists_radial_blowUp_lambdaN_ball_center`.
* Section 5.3: `exists_lambdaN_boundary_barriers`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient InnerProductSpace NNReal

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Proposition 5.1 — Explicit Radial Blow-Up Solution on Balls -/

section RadialBlowUp

/-- The exact ergodic constant $C = (I_p / R)^{p / (p - 1)}$ for the radial blow-up problem on
$B_R$. -/
def topBallErgodicConst (p R : ℝ) : ℝ :=
  (integralConst p / R) ^ (p / (p - 1))

/-- Unfolding equality for `topBallErgodicConst`. -/
theorem topBallErgodicConst_def (p R : ℝ) :
    topBallErgodicConst p R = (integralConst p / R) ^ (p / (p - 1)) := by
  rw [topBallErgodicConst]

/-- Positivity of `topBallErgodicConst p R` for $p > 1$ and $R > 0$. -/
theorem topBallErgodicConst_pos {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    0 < topBallErgodicConst p R := by
  rw [topBallErgodicConst_def]
  exact Real.rpow_pos_of_pos (div_pos (integralConst_pos hp) hR) _

/-- The antiderivative $F(s) = \int_0^s (1 + |t|^p)^{-1}\,dt$ for $p > 1$. -/
def invOneAddPowInt (p s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, (1 + |t| ^ p)⁻¹

/-- Unfolding equality for `invOneAddPowInt`. -/
theorem invOneAddPowInt_def (p s : ℝ) :
    invOneAddPowInt p s = ∫ t in (0 : ℝ)..s, (1 + |t| ^ p)⁻¹ := by
  rw [invOneAddPowInt]

/-- `invOneAddPowInt p 0 = 0`. -/
@[simp]
theorem invOneAddPowInt_zero (p : ℝ) : invOneAddPowInt p 0 = 0 := by
  simp [invOneAddPowInt_def]

/-- Derivative of `invOneAddPowInt p`. -/
theorem hasDerivAt_invOneAddPowInt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (invOneAddPowInt p) ((1 + |s| ^ p)⁻¹) s := by
  have hc : Continuous (fun t : ℝ ↦ (1 + |t| ^ p)⁻¹) :=
    (continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).inv₀
      fun t ↦ by simp only [Pi.add_apply]; linarith [Real.rpow_nonneg (abs_nonneg t) p]
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (invOneAddPowInt_def p t).symm)

/-- Strict monotonicity of `invOneAddPowInt p` for $p > 1$. -/
theorem strictMono_invOneAddPowInt {p : ℝ} (hp : 1 < p) : StrictMono (invOneAddPowInt p) :=
  strictMono_of_deriv_pos fun s ↦ by rw [(hasDerivAt_invOneAddPowInt hp s).deriv]; positivity

/-- Limit $\lim_{s \to +\infty} F(s) = I_p$. -/
theorem tendsto_invOneAddPowInt_atTop {p : ℝ} (hp : 1 < p) :
    Tendsto (invOneAddPowInt p) atTop (𝓝 (integralConst p)) := by
  rw [integralConst_def]
  refine (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    (integrableOn_inv_one_add_rpow hp) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [invOneAddPowInt_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  dsimp only [id] at ht; rw [uIcc_of_le hs] at ht; simp [abs_of_nonneg ht.1]

private lemma existsUnique_invOneAddPowInt_eq {p y : ℝ} (hp : 1 < p) (hy0 : 0 ≤ y)
    (hy : y < integralConst p) : ∃! s : ℝ, 0 ≤ s ∧ invOneAddPowInt p s = y := by
  obtain ⟨B, hB⟩ := ((tendsto_invOneAddPowInt_atTop hp).eventually
    (Ioi_mem_nhds hy)).exists_forall_of_atTop
  obtain ⟨s, hs, hEq⟩ := intermediate_value_Icc (le_max_right B 0)
    (fun t _ ↦ (hasDerivAt_invOneAddPowInt hp t).continuousAt.continuousWithinAt)
    ⟨by simpa [invOneAddPowInt_zero] using hy0, (hB (max B 0) (le_max_left _ _)).le⟩
  exact ⟨s, ⟨hs.1, hEq⟩, fun _ ⟨_, hEq'⟩ ↦
    (strictMono_invOneAddPowInt hp).injective (hEq'.trans hEq.symm)⟩

/-- The inverse $F^{-1} : [0, I_p) \to [0, +\infty)$ of `invOneAddPowInt p`. -/
def invOneAddPowIntInv (p y : ℝ) : ℝ :=
  if h : 1 < p ∧ 0 ≤ y ∧ y < integralConst p then
    Classical.choose (existsUnique_invOneAddPowInt_eq h.1 h.2.1 h.2.2)
  else 0

/-- Specification of `invOneAddPowIntInv p y` on $[0, I_p)$. -/
theorem invOneAddPowIntInv_spec {p y : ℝ} (hp : 1 < p) (hy0 : 0 ≤ y) (hy : y < integralConst p) :
    0 ≤ invOneAddPowIntInv p y ∧ invOneAddPowInt p (invOneAddPowIntInv p y) = y := by
  have h : 1 < p ∧ 0 ≤ y ∧ y < integralConst p := ⟨hp, hy0, hy⟩
  simpa [invOneAddPowIntInv, h] using
    (Classical.choose_spec (existsUnique_invOneAddPowInt_eq hp hy0 hy)).1

/-- `invOneAddPowIntInv p 0 = 0` for $p > 1$. -/
@[simp]
theorem invOneAddPowIntInv_zero {p : ℝ} (hp : 1 < p) : invOneAddPowIntInv p 0 = 0 :=
  (strictMono_invOneAddPowInt hp).injective
    ((invOneAddPowIntInv_spec hp le_rfl (integralConst_pos hp)).2.trans
      (invOneAddPowInt_zero p).symm)

/-- Continuity of `invOneAddPowIntInv p` on $[0, I_p)$. -/
theorem continuousOn_invOneAddPowIntInv {p : ℝ} (hp : 1 < p) :
    ContinuousOn (invOneAddPowIntInv p) (Ico 0 (integralConst p)) := fun y₀ hy₀ ↦ by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  set s₀ := invOneAddPowIntInv p y₀
  have ⟨hs₀_nn, hs₀_eq⟩ := invOneAddPowIntInv_spec hp hy₀.1 hy₀.2
  have hδ₁ : 0 < invOneAddPowInt p (s₀ + ε) - y₀ :=
    sub_pos.mpr (hs₀_eq ▸ strictMono_invOneAddPowInt hp (by linarith))
  rcases eq_or_lt_of_le hy₀.1 with rfl | hy₀_pos
  · have hs₀0 : s₀ = 0 := invOneAddPowIntInv_zero hp
    refine ⟨invOneAddPowInt p ε, by simpa [hs₀0] using hδ₁, fun y hy hyd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1] at hyd
    have hlt := (strictMono_invOneAddPowInt hp).lt_iff_lt.mp
      (show invOneAddPowInt p (invOneAddPowIntInv p y) < invOneAddPowInt p ε by
        rwa [(invOneAddPowIntInv_spec hp hy.1 hy.2).2])
    rwa [Real.dist_eq, hs₀0, sub_zero, abs_of_nonneg (invOneAddPowIntInv_spec hp hy.1 hy.2).1]
  · have hs₀_pos : 0 < s₀ := (strictMono_invOneAddPowInt hp).lt_iff_lt.mp (by
      rw [invOneAddPowInt_zero, hs₀_eq]; exact hy₀_pos)
    set ε' := min ε s₀
    set u₁ := invOneAddPowInt p (s₀ + ε) - y₀
    set u₂ := y₀ - invOneAddPowInt p (s₀ - ε')
    have hδ₂ : 0 < u₂ := sub_pos.mpr
      (hs₀_eq ▸ strictMono_invOneAddPowInt hp (by linarith [lt_min hε hs₀_pos]))
    refine ⟨min u₁ u₂, lt_min hδ₁ hδ₂, fun y hy hyd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hyd
    have h1 := (strictMono_invOneAddPowInt hp).lt_iff_lt.mp
      (show invOneAddPowInt p (invOneAddPowIntInv p y) < invOneAddPowInt p (s₀ + ε) by
        rw [(invOneAddPowIntInv_spec hp hy.1 hy.2).2]; linarith [min_le_left u₁ u₂])
    have h2 := (strictMono_invOneAddPowInt hp).lt_iff_lt.mp
      (show invOneAddPowInt p (s₀ - ε') < invOneAddPowInt p (invOneAddPowIntInv p y) by
        rw [(invOneAddPowIntInv_spec hp hy.1 hy.2).2]; linarith [min_le_right u₁ u₂])
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_left ε s₀], by linarith⟩

/-- Derivative of `invOneAddPowIntInv p` on $[0, I_p)$. -/
theorem hasDerivWithinAt_invOneAddPowIntInv {p y : ℝ} (hp : 1 < p)
    (hy : y ∈ Ico 0 (integralConst p)) :
    HasDerivWithinAt (invOneAddPowIntInv p) (1 + (invOneAddPowIntInv p y) ^ p)
      (Ico 0 (integralConst p)) y := by
  have ⟨hs_nn, hs_eq⟩ := invOneAddPowIntInv_spec hp hy.1 hy.2
  set s := invOneAddPowIntInv p y
  have hdF : HasDerivAt (invOneAddPowInt p) ((1 + s ^ p)⁻¹) s := by
    simpa [abs_of_nonneg hs_nn] using hasDerivAt_invOneAddPowInt hp s
  have hpos : 0 < 1 + s ^ p := by linarith [Real.rpow_nonneg hs_nn p]
  have hcont_g : Tendsto (invOneAddPowIntInv p)
      (𝓝[Ico 0 (integralConst p) \ {y}] y) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousOn_invOneAddPowIntInv hp y hy).tendsto.mono_left (nhdsWithin_mono y sdiff_subset))
      ?_
    filter_upwards [self_mem_nhdsWithin] with z ⟨hzI, hzne⟩ hEq
    exact hzne (mem_singleton_iff.mpr (by
      rw [← (invOneAddPowIntInv_spec hp hzI.1 hzI.2).2, mem_singleton_iff.mp hEq, hs_eq]))
  have hcomp := (hasDerivAt_iff_tendsto_slope.mp hdF).comp hcont_g
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (by simpa [inv_inv] using hcomp.inv₀ (inv_ne_zero hpos.ne') :
      Tendsto (fun z ↦ (slope (invOneAddPowInt p) s (invOneAddPowIntInv p z))⁻¹)
        (𝓝[Ico 0 (integralConst p) \ {y}] y) (𝓝 (1 + s ^ p))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z ⟨hzI, _⟩
  rw [slope_def_field, slope_def_field, inv_div, (invOneAddPowIntInv_spec hp hzI.1 hzI.2).2, hs_eq]

/-- Divergence $\lim_{y \to I_p^-} F^{-1}(y) = +\infty$. -/
theorem tendsto_invOneAddPowIntInv_atTop {p : ℝ} (hp : 1 < p) :
    Tendsto (invOneAddPowIntInv p) (𝓝[<] (integralConst p)) atTop := by
  rw [Filter.tendsto_atTop]
  intro A
  set B := max A 0
  have hFB_lt : invOneAddPowInt p B < integralConst p := by
    have hlt := strictMono_invOneAddPowInt hp (lt_add_one B)
    have hle : invOneAddPowInt p (B + 1) ≤ integralConst p :=
      ge_of_tendsto (tendsto_invOneAddPowInt_atTop hp)
        (eventually_atTop.mpr ⟨B + 1, fun s hs ↦ (strictMono_invOneAddPowInt hp).monotone hs⟩)
    exact lt_of_lt_of_le hlt hle
  have hFB_nn : 0 ≤ invOneAddPowInt p B := by
    rw [← invOneAddPowInt_zero p]
    exact (strictMono_invOneAddPowInt hp).monotone (le_max_right A 0)
  filter_upwards [Ioo_mem_nhdsLT hFB_lt] with y hy
  have hy0 : 0 ≤ y := hFB_nn.trans hy.1.le
  have hlt : B < invOneAddPowIntInv p y :=
    (strictMono_invOneAddPowInt hp).lt_iff_lt.mp
      (by rw [(invOneAddPowIntInv_spec hp hy0 hy.2).2]; exact hy.1)
  exact (le_max_left A 0).trans hlt.le

private lemma hasDerivWithinAt_integral_Ico {s : ℝ → ℝ} {R : ℝ}
    (hs : ContinuousOn s (Ico 0 R)) :
    ∀ r ∈ Ico 0 R, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (s r) (Ico 0 R) r := by
  intro r hr
  set ρ := (r + R) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith [hr.2]
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hr.1, hr.2]
  have hsρ : ContinuousOn s (Icc 0 ρ) :=
    hs.mono (Icc_subset_Ico_right (by dsimp [ρ]; linarith [hr.2]))
  let sE : ℝ → ℝ := fun t ↦ s (max 0 (min ρ t))
  have hsE : Continuous sE := hsρ.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le hρ_pos.le (min_le_left _ _)⟩
  have heq : EqOn sE s (Icc 0 ρ) := fun _ ht ↦ by
    simp [sE, min_eq_right ht.2, max_eq_right ht.1]
  have hU : EqOn (fun x ↦ ∫ t in (0 : ℝ)..x, sE t) (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (Icc 0 ρ) :=
    fun _ hx ↦ intervalIntegral.integral_congr fun _ ht ↦
      heq (uIcc_subset_Icc (left_mem_Icc.mpr hρ_pos.le) hx ht)
  have hd := intervalIntegral.integral_hasDerivAt_right (hsE.intervalIntegrable 0 r)
    (hsE.stronglyMeasurableAtFilter _ _) hsE.continuousAt
  rw [heq ⟨hr.1, hrρ.le⟩] at hd
  exact ((hd.hasDerivWithinAt.congr hU.symm (hU ⟨hr.1, hrρ.le⟩).symm).mono
    Ico_subset_Icc_self).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hrρ, fun _ h ↦ ⟨h.2.1, h.1⟩⟩)

private lemma infDist_frontier_ball_le {N : ℕ} (hN : 0 < N) {x₀ x : Euc N} {R : ℝ}
    (hx : x ∈ ball x₀ R) :
    Metric.infDist x (frontier (ball x₀ R)) ≤ R - ‖x - x₀‖ := by
  have hR : 0 < R := (norm_nonneg (x - x₀)).trans_lt (by simpa [mem_ball, dist_eq_norm] using hx)
  have hfr : sphere x₀ R ⊆ frontier (ball x₀ R) := by
    rw [frontier, closure_ball x₀ hR.ne', isOpen_ball.interior_eq, closedBall_sdiff_ball]
  by_cases hx0 : x = x₀
  · subst hx0
    set y : Euc N := x + EuclideanSpace.single ⟨0, hN⟩ R
    have hy : y ∈ sphere x R := by simp [y, abs_of_pos hR]
    calc Metric.infDist x (frontier (ball x R)) ≤ dist x y :=
          Metric.infDist_le_dist_of_mem (hfr hy)
      _ = R - ‖x - x‖ := by
          rw [dist_eq_norm, show x - y = -(EuclideanSpace.single ⟨0, hN⟩ R) by dsimp [y]; abel,
            norm_neg, sub_self, norm_zero, sub_zero]
          simp [abs_of_pos hR]
  · set r : ℝ := ‖x - x₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx0)
    have hr_lt : r < R := by simpa [mem_ball, dist_eq_norm, r] using hx
    set y : Euc N := x₀ + (R / r) • (x - x₀)
    have hy : y ∈ sphere x₀ R := by
      rw [mem_sphere, dist_eq_norm, show y - x₀ = (R / r) • (x - x₀) by dsimp [y]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hr_pos)]
      change R / r * r = R
      exact div_mul_cancel₀ R hr_pos.ne'
    calc Metric.infDist x (frontier (ball x₀ R)) ≤ dist x y :=
          Metric.infDist_le_dist_of_mem (hfr hy)
      _ = R - r := by
          rw [dist_eq_norm, show x - y = (1 - R / r) • (x - x₀) by
              dsimp [y]; rw [sub_smul, one_smul]; abel,
            norm_smul, Real.norm_eq_abs]
          have hneg : 1 - R / r < 0 := by rw [sub_lt_zero, one_lt_div hr_pos]; exact hr_lt
          rw [abs_of_neg hneg]
          change -(1 - R / r) * r = R - r
          field_simp [hr_pos.ne']; ring

/-- **Proposition 5.1** (`proErgRad`): for $N \ge 1$, $p \in (1, 2]$, and $R > 0$, setting
$C = \mathrm{topBallErgodicConst}\ p\ R = (I_p / R)^{p/(p-1)}$, there exists a radial $C^2$
classical and viscosity boundary blow-up solution $u$ of $-\lambda_N(D^2 u) + |Du|^p = -C$ in
$B_R(0)$. -/
theorem exists_radial_blowUp_lambdaN_ball {N : ℕ} (hN : 0 < N)
    {p R : ℝ} (hp : p ∈ Set.Ioc 1 2) (hR : 0 < R) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsRadialOn 0 (ball 0 R) u ∧
      ContDiffOn ℝ 2 u (ball 0 R) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
        eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -topBallErgodicConst p R)
          x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
      IsBlowUpSolution (ball 0 R) ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0
        (fun _ ↦ -topBallErgodicConst p R) u := by
  have hp1 : 1 < p := hp.1
  have hp2 : p ≤ 2 := hp.2
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1' : 0 < p - 1 := sub_pos.mpr hp1
  set C : ℝ := topBallErgodicConst p R
  have hC : 0 < C := topBallErgodicConst_pos hp1 hR
  have hCR : C ^ ((p - 1) / p) * R = integralConst p := by
    have hIR : 0 < integralConst p / R := div_pos (integralConst_pos hp1) hR
    rw [show C = (integralConst p / R) ^ (p / (p - 1)) from topBallErgodicConst_def p R,
      ← Real.rpow_mul hIR.le,
      show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1'.ne'],
      Real.rpow_one, div_mul_cancel₀ _ hR.ne']
  have hC1 : C ^ (1 / p) * C ^ ((p - 1) / p) = C := by
    rw [← Real.rpow_add hC, show 1 / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring,
      Real.rpow_one]
  have hCp : (C ^ (1 / p)) ^ p = C := by
    rw [← Real.rpow_mul hC.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hmaps : MapsTo (fun r : ℝ ↦ C ^ ((p - 1) / p) * r) (Ico 0 R) (Ico 0 (integralConst p)) :=
    fun r hr ↦ ⟨mul_nonneg (Real.rpow_nonneg hC.le _) hr.1,
      (mul_lt_mul_of_pos_left hr.2 (Real.rpow_pos_of_pos hC _)).trans_eq hCR⟩
  let s : ℝ → ℝ := fun r ↦ C ^ (1 / p) * invOneAddPowIntInv p (C ^ ((p - 1) / p) * r)
  let U : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, s t
  let u : Euc N → ℝ := fun x ↦ U ‖x‖
  have hs0 : s 0 = 0 := by simp [s, invOneAddPowIntInv_zero hp1]
  have hs_nn : ∀ r ∈ Ico 0 R, 0 ≤ s r := fun r hr ↦
    mul_nonneg (Real.rpow_nonneg hC.le _) (invOneAddPowIntInv_spec hp1 (hmaps hr).1 (hmaps hr).2).1
  have hs_d : ∀ r ∈ Ico 0 R, HasDerivWithinAt s (s r ^ p + C) (Ico 0 R) r := fun r hr ↦ by
    have hd := ((hasDerivWithinAt_invOneAddPowIntInv hp1 (hmaps hr)).comp r
      (((hasDerivAt_id r).const_mul (C ^ ((p - 1) / p))).hasDerivWithinAt) hmaps).const_mul
      (C ^ (1 / p))
    refine hd.congr_deriv ?_
    have hτ := (invOneAddPowIntInv_spec hp1 (hmaps hr).1 (hmaps hr).2).1
    have hsp : s r ^ p = C * invOneAddPowIntInv p (C ^ ((p - 1) / p) * r) ^ p := by
      simp only [s, Real.mul_rpow (Real.rpow_nonneg hC.le _) hτ, hCp]
    calc C ^ (1 / p) * ((1 + invOneAddPowIntInv p (C ^ ((p - 1) / p) * r) ^ p) *
          (C ^ ((p - 1) / p) * 1))
        = (C ^ (1 / p) * C ^ ((p - 1) / p)) *
            (1 + invOneAddPowIntInv p (C ^ ((p - 1) / p) * r) ^ p) := by ring
      _ = s r ^ p + C := by rw [hC1, hsp]; ring
  have hs_cont : ContinuousOn s (Ico 0 R) := fun r hr ↦ (hs_d r hr).continuousWithinAt
  have hs_cd1 : ContDiffOn ℝ 1 s (Ico 0 R) :=
    (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 R)).mpr
      ⟨fun r hr ↦ (hs_d r hr).differentiableWithinAt, by simp,
        contDiffOn_zero.mpr (((hs_cont.rpow_const fun _ _ ↦ Or.inr hp0.le).add
          continuousOn_const).congr fun r hr ↦ (hs_d r hr).derivWithin (uniqueDiffOn_Ico 0 R r hr))⟩
  have hU_d : ∀ r ∈ Ico 0 R, HasDerivWithinAt U (s r) (Ico 0 R) r :=
    hasDerivWithinAt_integral_Ico hs_cont
  have hU_dIoo : ∀ r ∈ Ioo 0 R, HasDerivAt U (s r) r := fun r hr ↦
    (hU_d r ⟨hr.1.le, hr.2⟩).hasDerivAt (Ico_mem_nhds hr.1 hr.2)
  have hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 R) :=
    (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 R)).mpr
      ⟨fun r hr ↦ (hU_d r hr).differentiableWithinAt, by simp,
        hs_cd1.congr fun r hr ↦ (hU_d r hr).derivWithin (uniqueDiffOn_Ico 0 R r hr)⟩
  have hmem0 : Ico (0 : ℝ) R ∈ 𝓝[Ici 0] 0 :=
    mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR, fun _ ht ↦ ⟨ht.2, ht.1⟩⟩
  have hU0_Ici : derivWithin U (Ici 0) 0 = 0 := by
    have h1 := (hU_d 0 ⟨le_rfl, hR⟩).mono_of_mem_nhdsWithin hmem0
    rw [hs0] at h1; exact h1.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hU20 : derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = C := by
    have hev : derivWithin U (Ici 0) =ᶠ[𝓝[Ici 0] 0] s := by
      filter_upwards [hmem0] with t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · exact hU0_Ici.trans hs0.symm
      · exact (hU_dIoo t ⟨hpos, ht.2⟩).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    rw [hev.derivWithin_eq (hU0_Ici.trans hs0.symm)]
    have hs_d0 : HasDerivWithinAt s C (Ici 0) 0 := by
      simpa [hs0, Real.zero_rpow hp0.ne'] using (hs_d 0 ⟨le_rfl, hR⟩).mono_of_mem_nhdsWithin hmem0
    exact hs_d0.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hu_cd2 : ContDiffOn ℝ 2 u (ball 0 R) := by
    simpa [u] using Viscosity.contDiffOn_radial_ball (y₀ := (0 : Euc N)) hR hU_cd2 hU0_Ici
  -- Check $U''(r) \ge U'(r)/r$ via $h(r) = r((s(r))^p + C) - s(r)$.
  have hord : ∀ r ∈ Ioo 0 R, s r / r ≤ s r ^ p + C := fun r hr ↦ by
    let h : ℝ → ℝ := fun t ↦ t * (s t ^ p + C) - s t
    have hh_d : ∀ t ∈ Ico 0 R, HasDerivWithinAt h (p * t * s t ^ (p - 1) * (s t ^ p + C))
        (Ico 0 R) t := fun t ht ↦ by
      have hsp : HasDerivWithinAt (fun τ ↦ s τ ^ p) (p * s t ^ (p - 1) * (s t ^ p + C))
          (Ico 0 R) t := ((Real.hasDerivAt_rpow_const (p := p) (x := s t)
        (Or.inr hp1.le)).comp_hasDerivWithinAt t (hs_d t ht)).congr_deriv (by ring)
      exact (((hasDerivWithinAt_id t (Ico 0 R)).mul (hsp.add_const C)).sub (hs_d t ht)).congr_deriv
        (by dsimp [id]; ring)
    have hh_mono : MonotoneOn h (Ico 0 R) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 R)
        (fun t ht ↦ (hh_d t ht).continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ico] at ht
          exact ((hh_d t ⟨ht.1.le, ht.2⟩).hasDerivAt
            (Ico_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Ico] at ht
          rw [((hh_d t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ico_mem_nhds ht.1 ht.2)).deriv]
          have hnn := hs_nn t ⟨ht.1.le, ht.2⟩
          exact mul_nonneg (mul_nonneg (mul_nonneg hp0.le ht.1.le)
            (Real.rpow_nonneg hnn (p - 1))) (by linarith [Real.rpow_nonneg hnn p])
    have hge : 0 ≤ h r := by simpa [h, hs0] using hh_mono ⟨le_rfl, hR⟩ ⟨hr.1.le, hr.2⟩ hr.1.le
    rw [div_le_iff₀ hr.1]; dsimp [h] at hge; linarith
  -- Classical PDE verification on $B_R(0)$.
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hcl : ∀ x ∈ ball (0 : Euc N) R,
      eigOp iN p 0 (fun _ ↦ -C) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0 := by
    intro x hx
    have hnx : ‖x‖ < R := mem_ball_zero_iff.mp hx
    rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨hV_cd, hV0, hV20⟩ := Viscosity.contDiffOn_comp_abs_of_contDiffOn_Ico hR hU_cd2 hU0_Ici
      have hV_at := hV_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hR⟩)
      rw [eigOp_apply, show u = fun z : Euc N ↦ U |‖z - 0‖| from
          funext fun z ↦ by simp [u, abs_norm], Viscosity.gradient_even_radial_zero hV_at hV0,
        Viscosity.hessianOperator_even_radial_zero hV_at hV0, hV20, hU20, eigVal_def,
        Viscosity.orderedEig_smul_id, norm_zero, Real.zero_rpow hp0.ne']; simp
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hr_mem : ‖x‖ ∈ Ioo 0 R := ⟨hr_pos, hnx⟩
      have hEq0 : u = fun z : Euc N ↦ U ‖z - 0‖ := funext fun z ↦ by simp [u]
      have hdU : deriv U ‖x‖ = s ‖x‖ := (hU_dIoo ‖x‖ hr_mem).deriv
      have hd2U : deriv (deriv U) ‖x‖ = s ‖x‖ ^ p + C := by
        rw [EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hr_mem) fun t ht ↦
          (hU_dIoo t ht).deriv)]
        exact ((hs_d ‖x‖ ⟨hr_pos.le, hnx⟩).hasDerivAt (Ico_mem_nhds hr_pos hnx)).deriv
      have hgrad : ‖∇ u x‖ = s ‖x‖ := by
        rw [hEq0, Viscosity.norm_gradient_radial (y₀ := (0 : Euc N)) hx0
          (by simpa using (hU_dIoo ‖x‖ hr_mem).differentiableAt), sub_zero, hdU,
          abs_of_nonneg (hs_nn ‖x‖ ⟨hr_pos.le, hnx⟩)]
      have heig : eigVal iN (TauCeti.hessianOperator u x) = s ‖x‖ ^ p + C := by
        have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
        rw [hEq0, eigVal_def, Viscosity.hessianOperator_radial (y₀ := (0 : Euc N)) hx0
          (by simpa using hU_cd2.contDiffAt (Ico_mem_nhds hr_pos hnx)), sub_zero, hdU, hd2U]
        rw [Viscosity.orderedEig_rankOne _ hunit (s ‖x‖ / ‖x‖) (s ‖x‖ ^ p + C) iN]
        by_cases hba : s ‖x‖ ^ p + C ≤ s ‖x‖ / ‖x‖
        · simp only [hba, ↓reduceIte]
          split_ifs <;> [rfl; exact (le_antisymm hba (hord ‖x‖ hr_mem)).symm]
        · simp only [hba, ↓reduceIte, show iN.1 + 1 = N by dsimp [iN]; omega]
      rw [eigOp_apply, heig, hgrad]; ring
  -- Blow-up as $r \to R^-$ via $U(r) = C^{(2-p)/p} G(F^{-1}(C^{(p-1)/p} r))$.
  have hU_tendsto : Tendsto U (𝓝[<] R) atTop := by
    let G : ℝ → ℝ := fun τ ↦ ∫ t in (0 : ℝ)..τ, t / (1 + |t| ^ p)
    have hG_cont : Continuous (fun t : ℝ ↦ t / (1 + |t| ^ p)) :=
      continuous_id.div
        (continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le))
        fun t ↦ by linarith [Real.rpow_nonneg (abs_nonneg t) p]
    have hG_d : ∀ τ : ℝ, HasDerivAt G (τ / (1 + |τ| ^ p)) τ := fun τ ↦
      intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 τ)
        (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
    let H : ℝ → ℝ := fun r ↦ C ^ ((2 - p) / p) * G (invOneAddPowIntInv p (C ^ ((p - 1) / p) * r))
    have hH_d : ∀ r ∈ Ico 0 R, HasDerivWithinAt H (s r) (Ico 0 R) r := fun r hr ↦ by
      set τ := invOneAddPowIntInv p (C ^ ((p - 1) / p) * r)
      have hτ_nn : 0 ≤ τ := (invOneAddPowIntInv_spec hp1 (hmaps hr).1 (hmaps hr).2).1
      have hpos : 0 < 1 + τ ^ p := by linarith [Real.rpow_nonneg hτ_nn p]
      have hd_lin : HasDerivWithinAt (fun t : ℝ ↦ C ^ ((p - 1) / p) * t)
          (C ^ ((p - 1) / p)) (Ico 0 R) r := by
        simpa only [mul_one] using
          ((hasDerivAt_id' r).const_mul (C ^ ((p - 1) / p))).hasDerivWithinAt
      have hd_inv : HasDerivWithinAt (fun t : ℝ ↦ invOneAddPowIntInv p (C ^ ((p - 1) / p) * t))
          ((1 + τ ^ p) * C ^ ((p - 1) / p)) (Ico 0 R) r :=
        (hasDerivWithinAt_invOneAddPowIntInv hp1 (hmaps hr)).comp r hd_lin hmaps
      have hd_G := ((hG_d τ).comp_hasDerivWithinAt r hd_inv).const_mul (C ^ ((2 - p) / p))
      refine hd_G.congr_deriv ?_
      have hCexp : C ^ ((2 - p) / p) * C ^ ((p - 1) / p) = C ^ (1 / p) := by
        rw [← Real.rpow_add hC]; congr 1; field_simp [hp0.ne']; ring
      rw [abs_of_nonneg hτ_nn]
      calc C ^ ((2 - p) / p) * (τ / (1 + τ ^ p) * ((1 + τ ^ p) * C ^ ((p - 1) / p)))
          = (C ^ ((2 - p) / p) * C ^ ((p - 1) / p)) * (τ / (1 + τ ^ p) * (1 + τ ^ p)) := by ring
        _ = C ^ (1 / p) * τ := by rw [hCexp, div_mul_cancel₀ _ hpos.ne']
    have hUH : ∀ r ∈ Ico 0 R, U r = H r := fun r hr ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
        (fun t ht ↦ (hH_d t ⟨ht.1, ht.2.trans_lt hr.2⟩).continuousWithinAt.mono
          (Icc_subset_Ico_right hr.2))
        (fun t ht ↦ (hH_d t ⟨ht.1.le, ht.2.trans hr.2⟩).hasDerivAt
          (Ico_mem_nhds ht.1 (ht.2.trans hr.2)))
        ((hs_cont.mono (Icc_subset_Ico_right hr.2)).intervalIntegrable_of_Icc hr.1)
      have hH0 : H 0 = 0 := by simp [H, G, invOneAddPowIntInv_zero hp1]
      dsimp only [U]; linarith
    have hG_atTop : Tendsto G atTop atTop := by
      refine tendsto_atTop_mono' atTop (f₁ := fun τ ↦ (1 / 2 : ℝ) * Real.log τ) ?_
        (Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
      have hpart1 : 0 ≤ ∫ t in (0 : ℝ)..1, t / (1 + |t| ^ p) :=
        intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
          div_nonneg ht.1 (by linarith [Real.rpow_nonneg (abs_nonneg t) p])
      have hpart2 : (1 / 2 : ℝ) * Real.log τ ≤ ∫ t in (1 : ℝ)..τ, t / (1 + |t| ^ p) := by
        have hlog : (1 / 2 : ℝ) * Real.log τ = ∫ t in (1 : ℝ)..τ, (1 / 2 : ℝ) * t⁻¹ := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one
            (zero_lt_one.trans_le hτ), div_one]
        rw [hlog]
        refine intervalIntegral.integral_mono_on hτ
          ((continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦ by
            simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1]))
            |>.intervalIntegrable_of_Icc
            hτ)
          (hG_cont.intervalIntegrable 1 τ) fun t ht ↦ ?_
        have ht1 : 1 ≤ t := ht.1
        have ht0 : 0 < t := zero_lt_one.trans_le ht1
        have htp : t ^ p ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hp2
        rw [Real.rpow_two] at htp
        have hden : 1 + |t| ^ p ≤ 2 * t ^ 2 := by rw [abs_of_pos ht0]; nlinarith
        have hpos_d : 0 < 1 + |t| ^ p := by linarith [Real.rpow_nonneg (abs_nonneg t) p]
        rw [one_div, ← mul_inv, le_div_iff₀ hpos_d, inv_mul_le_iff₀ (by positivity)]
        nlinarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) 0 1)
        (hG_cont.intervalIntegrable (μ := volume) 1 τ)
      dsimp only [G]; rw [← hsplit]; linarith
    have harg : Tendsto (fun r : ℝ ↦ C ^ ((p - 1) / p) * r) (𝓝[<] R) (𝓝[<] (integralConst p)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun r : ℝ ↦ C ^ ((p - 1) / p) * r) R :=
          continuousAt_const.mul continuousAt_id
        rw [← hCR]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (mul_lt_mul_of_pos_left hr (Real.rpow_pos_of_pos hC _)).trans_eq hCR
    have hH_atTop : Tendsto H (𝓝[<] R) atTop :=
      Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hC _)
        (hG_atTop.comp ((tendsto_invOneAddPowIntInv_atTop hp1).comp harg))
    refine hH_atTop.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    exact (hUH r ⟨hr.1.le, hr.2⟩).symm
  have hblow : TendsToInfinityOnBoundary (ball (0 : Euc N) R) u := by
    rw [tendsToInfinityOnBoundary_iff]
    intro M
    obtain ⟨δ', hδ', hM⟩ := Metric.mem_nhdsWithin_iff.mp ((Filter.tendsto_atTop.mp hU_tendsto) M)
    refine ⟨min δ' R, lt_min hδ' hR, fun x hx hdist ↦ ?_⟩
    have hnx : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hge : R - ‖x‖ ≤ Metric.infDist x (frontier (ball (0 : Euc N) R)) := by
      have hne : (frontier (ball (0 : Euc N) R)).Nonempty := by
        have : Nontrivial (Euc N) :=
          ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, by
            intro h; have := congrArg (fun v : Euc N ↦ v ⟨0, hN⟩) h; simp at this⟩⟩
        rw [frontier_ball (0 : Euc N) hR.ne']
        exact NormedSpace.sphere_nonempty.mpr hR.le
      refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
      have hy_eq : ‖y‖ = R := by
        have : Nontrivial (Euc N) :=
          ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, by
            intro h; have := congrArg (fun v : Euc N ↦ v ⟨0, hN⟩) h; simp at this⟩⟩
        rw [frontier_ball (0 : Euc N) hR.ne', mem_sphere_zero_iff_norm] at hy
        exact hy
      have htri := norm_sub_norm_le y x
      rw [hy_eq, norm_sub_rev, ← dist_eq_norm] at htri
      linarith
    have hclose : ‖x‖ ∈ ball R δ' ∩ Iio R := by
      refine ⟨?_, hnx⟩
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hnx)]
      linarith [hdist.trans_le (min_le_left δ' R)]
    exact hM hclose
  exact ⟨u, isRadialOn_iff.mpr ⟨U, fun _ _ ↦ by simp [u]⟩, hu_cd2, hcl,
    isBlowUpSolution_iff.mpr ⟨hu_cd2.continuousOn,
      (Viscosity.isSolutionOn_iff_classical isOpen_ball hu_cd2
        (isDegenerateElliptic_eigOp iN p 0 _)).mpr hcl, hblow⟩⟩

/-- Translated version of Proposition 5.1 on an arbitrary ball $B_R(x_0)$. -/
theorem exists_radial_blowUp_lambdaN_ball_center {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {p R : ℝ} (hp : p ∈ Set.Ioc 1 2) (hR : 0 < R) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsRadialOn x₀ (ball x₀ R) u ∧
      ContDiffOn ℝ 2 u (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R,
        eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -topBallErgodicConst p R)
          x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
      IsBlowUpSolution (ball x₀ R) ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0
        (fun _ ↦ -topBallErgodicConst p R) u := by
  obtain ⟨u₀, hrad₀, hcd₀, hcl₀, hblow₀⟩ := exists_radial_blowUp_lambdaN_ball hN hp hR
  let u : Euc N → ℝ := fun x ↦ u₀ (x - x₀)
  have hmaps : MapsTo (fun x : Euc N ↦ x - x₀) (ball x₀ R) (ball 0 R) := fun x hx ↦ by
    simpa [mem_ball, dist_eq_norm] using hx
  have hu_cd2 : ContDiffOn ℝ 2 u (ball x₀ R) :=
    hcd₀.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps
  have hgrad : ∀ x : Euc N, ∇ u x = ∇ u₀ (x - x₀) := fun x ↦ by
    have hshift : (fun z ↦ u₀ (z + (-x₀))) = u := funext fun z ↦ by simp [u, sub_eq_add_neg]
    rw [← hshift, gradient, fderiv_comp_add_right]; rfl
  have hhess : ∀ x : Euc N, TauCeti.hessianOperator u x = TauCeti.hessianOperator u₀ (x - x₀) :=
    fun x ↦ by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
      have hge : ∇ u = fun z ↦ ∇ u₀ (z + (-x₀)) := funext fun z ↦ by
        rw [hgrad z, sub_eq_add_neg]
      rw [hge, fderiv_comp_add_right, sub_eq_add_neg]
  have hcl : ∀ x ∈ ball x₀ R,
      eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -topBallErgodicConst p R)
        x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0 := fun x hx ↦ by
    have h := hcl₀ (x - x₀) (hmaps hx)
    simp only [eigOp_apply, zero_mul, add_zero] at h ⊢
    rwa [hgrad x, hhess x]
  have hrad : IsRadialOn x₀ (ball x₀ R) u := by
    obtain ⟨U, hU⟩ := isRadialOn_iff.mp hrad₀
    exact isRadialOn_iff.mpr ⟨U, fun x hx ↦ by simpa [u] using hU (x - x₀) (hmaps hx)⟩
  have hinf : TendsToInfinityOnBoundary (ball x₀ R) u := by
    rw [isBlowUpSolution_iff, tendsToInfinityOnBoundary_iff] at hblow₀
    rw [tendsToInfinityOnBoundary_iff]
    intro M
    obtain ⟨δ, hδ, hM⟩ := hblow₀.2.2 M
    refine ⟨δ, hδ, fun x hx hdist ↦ hM (x - x₀) (hmaps hx) ?_⟩
    have hfr0 : frontier (ball (0 : Euc N) R) = sphere 0 R := by
      rw [frontier, closure_ball (0 : Euc N) hR.ne', isOpen_ball.interior_eq, closedBall_sdiff_ball]
    have hfrx : frontier (ball x₀ R) = sphere x₀ R := by
      rw [frontier, closure_ball x₀ hR.ne', isOpen_ball.interior_eq, closedBall_sdiff_ball]
    have hne : (sphere x₀ R).Nonempty :=
      ⟨x₀ + EuclideanSpace.single ⟨0, hN⟩ R, by simp [abs_of_pos hR]⟩
    have hne0 : (sphere (0 : Euc N) R).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hN⟩ R, by simp [abs_of_pos hR]⟩
    have heq : Metric.infDist (x - x₀) (frontier (ball (0 : Euc N) R)) =
        Metric.infDist x (frontier (ball x₀ R)) := by
      rw [hfr0, hfrx]
      refine le_antisymm ?_ ?_
      · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
        have hy0 : y - x₀ ∈ sphere (0 : Euc N) R := by simpa [mem_sphere, dist_eq_norm] using hy
        calc Metric.infDist (x - x₀) (sphere 0 R) ≤ dist (x - x₀) (y - x₀) :=
              Metric.infDist_le_dist_of_mem hy0
          _ = dist x y := by simp [dist_eq_norm]
      · refine (Metric.le_infDist hne0).mpr fun z hz ↦ ?_
        have hzx : z + x₀ ∈ sphere x₀ R := by simpa [mem_sphere, dist_eq_norm] using hz
        calc Metric.infDist x (sphere x₀ R) ≤ dist x (z + x₀) :=
              Metric.infDist_le_dist_of_mem hzx
          _ = dist (x - x₀) z := by
              rw [dist_eq_norm, dist_eq_norm, show x - (z + x₀) = x - x₀ - z by abel]
    rwa [heq]
  exact ⟨u, hrad, hu_cd2, hcl,
    isBlowUpSolution_iff.mpr ⟨hu_cd2.continuousOn,
      (Viscosity.isSolutionOn_iff_classical isOpen_ball hu_cd2
        (isDegenerateElliptic_eigOp _ p 0 _)).mpr hcl, hinf⟩⟩

end RadialBlowUp

/-! ### Section 2: Proposition 5.13 — $C^2$ Boundary Collar Barriers -/

section BoundaryBarriers

private lemma infDist_eq_of_mem_frontier_boundaryCollar_inter {N : ℕ}
    {Ω : Set (Euc N)} (hΩ : IsOpen Ω) {ε₀ : ℝ} {x : Euc N}
    (hx : x ∈ frontier (EllipticPDE.boundaryCollar Ω ε₀) ∩ Ω) :
    Metric.infDist x (frontier Ω) = ε₀ := by
  have hle : Metric.infDist x (frontier Ω) ≤ ε₀ := by
    have hcl : closure (EllipticPDE.boundaryCollar Ω ε₀) ⊆
        {y : Euc N | Metric.infDist y (frontier Ω) ≤ ε₀} :=
      closure_minimal (fun y hy ↦ (EllipticPDE.mem_boundaryCollar_iff.mp hy).2.le)
        (isClosed_le (EllipticPDE.continuous_infDist_frontier Ω) continuous_const)
    exact hcl hx.1.1
  have hge : ε₀ ≤ Metric.infDist x (frontier Ω) := by
    by_contra! hlt
    have hmem : x ∈ EllipticPDE.boundaryCollar Ω ε₀ :=
      EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hx.2, hlt⟩
    exact hx.1.2 (by rwa [(EllipticPDE.isOpen_boundaryCollar hΩ ε₀).interior_eq])
  exact le_antisymm hle hge

/-- **Proposition 5.13** (`Nbarriers`): on a bounded $C^2$ domain $\Omega \subseteq \mathbb{R}^N$
($N \ge 1$), for $p \in (1, 2]$ and $M > 0$, there exist a collar width $\varepsilon_0 > 0$ and
$C^2(\Omega_{\varepsilon_0}) \cap C(\overline{\Omega}_{\varepsilon_0})$ sub- and supersolution
barriers $\underline u < 0 < \overline u$ vanishing on $\partial\Omega$ and attaining
$\underline u \le -M$ and $\overline u \ge M$ on $\partial\Omega_{\varepsilon_0} \cap \Omega$. -/
theorem exists_lambdaN_boundary_barriers {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p M : ℝ} (hp : p ∈ Set.Ioc 1 2) (hM : 0 < M) :
    ∃ ε₀ > 0, ∃ u_lo u_hi : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 u_lo (EllipticPDE.boundaryCollar Ω ε₀) ∧
      ContinuousOn u_lo (closure (EllipticPDE.boundaryCollar Ω ε₀)) ∧
      (∀ x ∈ EllipticPDE.boundaryCollar Ω ε₀,
        eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -M) x (u_lo x) (∇ u_lo x)
          (TauCeti.hessianOperator u_lo x) ≤ 0) ∧
      Viscosity.IsSubsolutionOn (EllipticPDE.boundaryCollar Ω ε₀)
        (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -M)) u_lo ∧
      (∀ x ∈ EllipticPDE.boundaryCollar Ω ε₀, u_lo x < 0) ∧
      (∀ x ∈ frontier (EllipticPDE.boundaryCollar Ω ε₀) ∩ Ω, u_lo x ≤ -M) ∧
      (∀ x ∈ frontier Ω, u_lo x = 0) ∧
      ContDiffOn ℝ 2 u_hi (EllipticPDE.boundaryCollar Ω ε₀) ∧
      ContinuousOn u_hi (closure (EllipticPDE.boundaryCollar Ω ε₀)) ∧
      (∀ x ∈ EllipticPDE.boundaryCollar Ω ε₀,
        0 ≤ eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ M) x (u_hi x) (∇ u_hi x)
          (TauCeti.hessianOperator u_hi x)) ∧
      Viscosity.IsSupersolutionOn (EllipticPDE.boundaryCollar Ω ε₀)
        (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ M)) u_hi ∧
      (∀ x ∈ EllipticPDE.boundaryCollar Ω ε₀, 0 < u_hi x) ∧
      (∀ x ∈ frontier (EllipticPDE.boundaryCollar Ω ε₀) ∩ Ω, M ≤ u_hi x) ∧
      (∀ x ∈ frontier Ω, u_hi x = 0) := by
  have : Nontrivial (Euc N) :=
    ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, by
      intro h; have := congrArg (fun v : Euc N ↦ v ⟨0, hN⟩) h; simp at this⟩⟩
  have hp1 : 1 < p := hp.1
  have hp2 : p ≤ 2 := hp.2
  have hp1' : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨δ, hδ_pos, K, hK_pos, hd_cd2, hd_grad, hd_null, hd_hess⟩ :=
    EllipticPDE.exists_collar_contDiffOn_two_infDist_frontier_of_isC2Domain hΩ
  let d : Euc N → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  set ε₁ : ℝ := min (min δ (1 / 2)) (min ((16 * M)⁻¹ ^ (1 / (2 : ℝ))) (Real.exp (2 * M))⁻¹)
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min hδ_pos (by norm_num))
    (lt_min (by positivity) (inv_pos.mpr (Real.exp_pos _)))
  set ε₀ : ℝ := if p < 2 then min ε₁ ((1 / 2) * (1 / 2 : ℝ) ^ (1 / (2 - p))) else ε₁
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]; split_ifs
    · exact lt_min hε₁_pos (by positivity)
    · exact hε₁_pos
  have hε₀_le1 : ε₀ ≤ ε₁ := by
    dsimp [ε₀]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hε₀_δ : ε₀ ≤ δ := hε₀_le1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₀_half : ε₀ ≤ 1 / 2 := hε₀_le1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₀_M : 16 * M * ε₀ ^ 2 ≤ 1 := by
    have hle := hε₀_le1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsq := Real.rpow_le_rpow hε₀_pos.le hle (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (16 * M)⁻¹),
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 16 * M)
    rwa [mul_inv_cancel₀ (by positivity)] at hmul
  have hε₀_exp : Real.exp (2 * M) ≤ ε₀⁻¹ := by
    have hle := hε₀_le1.trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [inv_inv] using inv_anti₀ hε₀_pos hle
  have hε₀_pow : (2 : ℝ) ^ (1 - p) * (ε₀ ^ 2 + ε₀) ^ (2 - p) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hp2 with rfl | hp_lt2
    · norm_num
    · have h2p : 0 < 2 - p := sub_pos.mpr hp_lt2
      have hε_sub : ε₀ ≤ (1 / 2) * (1 / 2 : ℝ) ^ (1 / (2 - p)) := by
        dsimp [ε₀]; rw [ite_eq_left_iff.mpr fun h ↦ (h hp_lt2).elim]; exact min_le_right _ _
      have hsum_le : ε₀ ^ 2 + ε₀ ≤ (1 / 2 : ℝ) ^ (1 / (2 - p)) := by nlinarith
      have hpow_le : (ε₀ ^ 2 + ε₀) ^ (2 - p) ≤ 1 / 2 := by
        have hr := Real.rpow_le_rpow (by positivity) hsum_le h2p.le
        rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_cancel h2p.ne',
          Real.rpow_one] at hr
      have h2le1 : (2 : ℝ) ^ (1 - p) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - p ≤ 0)).trans_eq
          (Real.rpow_zero 2)
      nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ ε₀ ^ 2 + ε₀) (2 - p)]
  let ψ_lo : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.log (1 + ε₀⁻¹ ^ 2 * t)
  let u_lo : Euc N → ℝ := ψ_lo ∘ d
  set C : ℝ := max (M / ε₀) (max 1 ((K + M) ^ (1 / (p - 1)) + 1))
  have hC_pos : 0 < C := (one_pos.trans_le (le_max_left _ _)).trans_le (le_max_right _ _)
  have hC_ge1 : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_bdry : M ≤ C * ε₀ := (div_le_iff₀ hε₀_pos).mp (le_max_left _ _)
  have hC_pde : M ≤ -K * C + C ^ p := by
    have hKM_pos : 0 < K + M := add_pos hK_pos hM
    have hC_gt : (K + M) ^ (1 / (p - 1)) < C :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
    have hpow : K + M < C ^ (p - 1) := by
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hKM_pos.le _) hC_gt hp1'
      rwa [← Real.rpow_mul hKM_pos.le, one_div_mul_cancel hp1'.ne', Real.rpow_one] at hr
    have hCp : C ^ p = C * C ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hC_pos, Real.rpow_one]
    rw [hCp]; nlinarith
  let ψ_hi : ℝ → ℝ := fun t ↦ C * t
  let u_hi : Euc N → ℝ := ψ_hi ∘ d
  have hcol_open : IsOpen (EllipticPDE.boundaryCollar Ω ε₀) :=
    EllipticPDE.isOpen_boundaryCollar hΩ.isOpen ε₀
  have hcol_sub : EllipticPDE.boundaryCollar Ω ε₀ ⊆ EllipticPDE.boundaryCollar Ω δ :=
    EllipticPDE.boundaryCollar_mono hε₀_δ
  have hψlo_calc : ∀ t : ℝ, 0 < t →
      ContDiffAt ℝ 2 ψ_lo t ∧
      deriv ψ_lo t = -(2 * (ε₀ ^ 2 + t))⁻¹ ∧
      deriv (deriv ψ_lo) t = (2 * (ε₀ ^ 2 + t) ^ 2)⁻¹ := fun t ht ↦ by
    have hd1 : ∀ s : ℝ, 0 < s → HasDerivAt ψ_lo (-(2 * (ε₀ ^ 2 + s))⁻¹) s := fun s hs ↦ by
      have hs1 : 0 < 1 + ε₀⁻¹ ^ 2 * s := by positivity
      have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + ε₀⁻¹ ^ 2 * τ) (ε₀⁻¹ ^ 2) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (ε₀⁻¹ ^ 2)).const_add 1
      exact (((Real.hasDerivAt_log hs1.ne').comp s hlin).const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by field_simp [hε₀_pos.ne', hs1.ne', (show (0 : ℝ) < ε₀ ^ 2 + s by positivity).ne'])
    refine ⟨contDiffAt_const.mul ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
        |>.log (by positivity : (0 : ℝ) < 1 + ε₀⁻¹ ^ 2 * t).ne'), (hd1 t ht).deriv, ?_⟩
    rw [EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hd1 s hs).deriv)]
    exact (((by simpa only [mul_one] using
      ((hasDerivAt_id' t).const_add (ε₀ ^ 2)).const_mul (2 : ℝ) :
      HasDerivAt (fun s : ℝ ↦ 2 * (ε₀ ^ 2 + s)) 2 t).inv (by positivity)).neg.congr_deriv
      (by field_simp [(show (0 : ℝ) < ε₀ ^ 2 + t by positivity).ne'])).deriv
  have hu_lo_cd2 : ContDiffOn ℝ 2 u_lo (EllipticPDE.boundaryCollar Ω ε₀) := fun x hx ↦ by
    have hdx_pos : 0 < d x := EllipticPDE.infDist_frontier_pos_of_mem_isOpen_isBounded
      hΩ.isOpen hΩ.isBounded (EllipticPDE.mem_boundaryCollar_iff.mp hx).1
    exact (EllipticPDE.contDiffAt_comp_infDist
      ((hd_cd2.mono hcol_sub).contDiffAt (hcol_open.mem_nhds hx))
      (hψlo_calc (d x) hdx_pos).1).contDiffWithinAt
  have hu_lo_cont : ContinuousOn u_lo (closure (EllipticPDE.boundaryCollar Ω ε₀)) :=
    (continuous_const.mul ((continuous_const.add (continuous_const.mul
      (EllipticPDE.continuous_infDist_frontier Ω))).log fun x ↦
      (by linarith [mul_nonneg (sq_nonneg ε₀⁻¹) (Metric.infDist_nonneg (x := x)
        (s := frontier Ω))] : (0 : ℝ) < 1 + ε₀⁻¹ ^ 2 * d x).ne')).continuousOn
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hu_lo_cl : ∀ x ∈ EllipticPDE.boundaryCollar Ω ε₀,
      eigOp iN p 0 (fun _ ↦ -M) x (u_lo x) (∇ u_lo x) (TauCeti.hessianOperator u_lo x) ≤ 0 := by
    intro x hx
    have hxδ := hcol_sub hx
    have hdx_pos : 0 < d x := EllipticPDE.infDist_frontier_pos_of_mem_isOpen_isBounded
      hΩ.isOpen hΩ.isBounded (EllipticPDE.mem_boundaryCollar_iff.mp hx).1
    have hdx_lt : d x < ε₀ := (EllipticPDE.mem_boundaryCollar_iff.mp hx).2
    have hd_at : ContDiffAt ℝ 2 d x := (hd_cd2.mono hcol_sub).contDiffAt (hcol_open.mem_nhds hx)
    obtain ⟨hψ_cd, hψ1, hψ2⟩ := hψlo_calc (d x) hdx_pos
    have hgrad : ‖∇ u_lo x‖ = (2 * (ε₀ ^ 2 + d x))⁻¹ := by
      rw [EllipticPDE.gradient_comp_infDist (hd_at.differentiableAt two_ne_zero)
        (hψ_cd.differentiableAt two_ne_zero), norm_smul, Real.norm_eq_abs, hd_grad x hxδ, mul_one,
        hψ1, abs_neg, abs_of_pos (by positivity)]
    have heig : (2 * (ε₀ ^ 2 + d x) ^ 2)⁻¹ ≤ eigVal iN (TauCeti.hessianOperator u_lo x) := by
      rw [← hψ2, ← EllipticPDE.inner_hessianOperator_comp_infDist_grad hd_at hψ_cd
        (hd_grad x hxδ) (hd_null x hxδ), eigVal_def]
      exact Viscosity.orderedEig_last_ge_rayleigh _ hN _ (hd_grad x hxδ)
    simp only [eigOp_apply, zero_mul, add_zero, sub_neg_eq_add, hgrad]
    set s : ℝ := ε₀ ^ 2 + d x
    have hs_pos : 0 < s := by positivity
    have hs_le : s ≤ ε₀ ^ 2 + ε₀ := by dsimp [s]; linarith
    have hfact : ((2 * s)⁻¹) ^ p = (2 * s ^ 2)⁻¹ * ((2 : ℝ) ^ (1 - p) * s ^ (2 - p)) := by
      rw [Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hs_pos.le,
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 p, Real.rpow_one,
        Real.rpow_sub hs_pos 2 p, Real.rpow_two]
      field_simp [hs_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p).ne',
        (Real.rpow_pos_of_pos hs_pos p).ne']
    have hbr : (2 : ℝ) ^ (1 - p) * s ^ (2 - p) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs_pos.le hs_le (by linarith))
        (Real.rpow_nonneg (by norm_num) _)).trans hε₀_pow
    have hden_le : 4 * s ^ 2 ≤ 16 * ε₀ ^ 2 := by
      have : s ≤ 2 * ε₀ := by nlinarith
      nlinarith
    have hM_le : M ≤ (4 * s ^ 2)⁻¹ := by
      have h2 : M ≤ (16 * ε₀ ^ 2)⁻¹ := by
        calc M = (16 * M * ε₀ ^ 2) * (16 * ε₀ ^ 2)⁻¹ := by field_simp [hε₀_pos.ne']
          _ ≤ 1 * (16 * ε₀ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hε₀_M (by positivity)
          _ = (16 * ε₀ ^ 2)⁻¹ := one_mul _
      exact h2.trans (inv_anti₀ (by positivity) hden_le)
    rw [hfact]
    have h1 : (4 * s ^ 2)⁻¹ = (1 / 2) * (2 * s ^ 2)⁻¹ := by
      rw [show 4 * s ^ 2 = 2 * (2 * s ^ 2) by ring, mul_inv, one_div]
    nlinarith [show 0 < (2 * s ^ 2)⁻¹ by positivity]
  have hψhi_cd : ∀ t : ℝ, ContDiffAt ℝ 2 ψ_hi t := fun _ ↦
    (contDiff_const.mul contDiff_id).contDiffAt
  have hψhi_d1 : ∀ t : ℝ, deriv ψ_hi t = C := fun t ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul C).deriv
  have hψhi_d2 : ∀ t : ℝ, deriv (deriv ψ_hi) t = 0 := fun t ↦ by
    rw [show deriv ψ_hi = fun _ ↦ C from funext hψhi_d1, deriv_const]
  have hu_hi_cd2 : ContDiffOn ℝ 2 u_hi (EllipticPDE.boundaryCollar Ω ε₀) := fun x hx ↦
    (EllipticPDE.contDiffAt_comp_infDist
      ((hd_cd2.mono hcol_sub).contDiffAt (hcol_open.mem_nhds hx))
      (hψhi_cd (d x))).contDiffWithinAt
  have hu_hi_cont : ContinuousOn u_hi (closure (EllipticPDE.boundaryCollar Ω ε₀)) :=
    (continuous_const.mul (EllipticPDE.continuous_infDist_frontier Ω)).continuousOn
  have hu_hi_cl : ∀ x ∈ EllipticPDE.boundaryCollar Ω ε₀,
      0 ≤ eigOp iN p 0 (fun _ ↦ M) x (u_hi x) (∇ u_hi x) (TauCeti.hessianOperator u_hi x) := by
    intro x hx
    have hxδ := hcol_sub hx
    have hd_at : ContDiffAt ℝ 2 d x := (hd_cd2.mono hcol_sub).contDiffAt (hcol_open.mem_nhds hx)
    have hgrad : ‖∇ u_hi x‖ = C := by
      rw [EllipticPDE.gradient_comp_infDist (hd_at.differentiableAt two_ne_zero)
        ((hψhi_cd (d x)).differentiableAt two_ne_zero), norm_smul, Real.norm_eq_abs,
        hd_grad x hxδ, mul_one, hψhi_d1, abs_of_pos hC_pos]
    have heig : eigVal iN (TauCeti.hessianOperator u_hi x) ≤ C * K := by
      rw [eigVal_def]
      refine Viscosity.orderedEig_last_le_of_rayleigh _ hN _ fun v hv ↦ ?_
      have hle := EllipticPDE.inner_hessianOperator_comp_infDist_le hd_at (hψhi_cd (d x))
        (hd_grad x hxδ) (hd_null x hxδ) (hd_hess x hxδ) hv
      rw [hψhi_d1, hψhi_d2, abs_of_pos hC_pos, max_eq_right (mul_nonneg hC_pos.le hK_pos.le)] at hle
      exact hle
    simp only [eigOp_apply, zero_mul, add_zero, hgrad]
    linarith
  refine ⟨ε₀, hε₀_pos, u_lo, u_hi, hu_lo_cd2, hu_lo_cont, hu_lo_cl,
    (Viscosity.isSubsolutionOn_iff_classical hcol_open hu_lo_cd2
      (isDegenerateElliptic_eigOp iN p 0 _)).mpr hu_lo_cl,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    hu_hi_cd2, hu_hi_cont, hu_hi_cl,
    (Viscosity.isSupersolutionOn_iff_classical hcol_open hu_hi_cd2
      (isDegenerateElliptic_eigOp iN p 0 _)).mpr hu_hi_cl,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hdx : 0 < d x := EllipticPDE.infDist_frontier_pos_of_mem_isOpen_isBounded
      hΩ.isOpen hΩ.isBounded (EllipticPDE.mem_boundaryCollar_iff.mp hx).1
    have hlog : 0 < Real.log (1 + ε₀⁻¹ ^ 2 * d x) :=
      Real.log_pos (by linarith [mul_pos (sq_pos_of_pos (inv_pos.mpr hε₀_pos)) hdx])
    simp only [u_lo, Function.comp_apply, ψ_lo]; linarith
  · have hdx : d x = ε₀ := infDist_eq_of_mem_frontier_boundaryCollar_inter hΩ.isOpen hx
    simp only [u_lo, Function.comp_apply, ψ_lo, hdx,
      show ε₀⁻¹ ^ 2 * ε₀ = ε₀⁻¹ by field_simp [hε₀_pos.ne']]
    have hlog : 2 * M ≤ Real.log (1 + ε₀⁻¹) := by
      rw [← Real.log_exp (2 * M)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    linarith
  · simp [u_lo, ψ_lo, d, EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier hx]
  · have hdx : 0 < d x := EllipticPDE.infDist_frontier_pos_of_mem_isOpen_isBounded
      hΩ.isOpen hΩ.isBounded (EllipticPDE.mem_boundaryCollar_iff.mp hx).1
    exact mul_pos hC_pos hdx
  · have hdx : d x = ε₀ := infDist_eq_of_mem_frontier_boundaryCollar_inter hΩ.isOpen hx
    simpa only [u_hi, Function.comp_apply, ψ_hi, hdx] using hC_bdry
  · simp [u_hi, ψ_hi, d, EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier hx]

end BoundaryBarriers

end Papers.arxiv_2608_02198
