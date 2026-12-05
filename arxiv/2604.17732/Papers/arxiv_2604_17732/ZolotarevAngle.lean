module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael Grabchak, "Exact Simulation from Tempered Stable Distributions with Infinite
Variation ($\alpha\ge1$)", arXiv:2604.17732 (v1), https://arxiv.org/abs/2604.17732v1.
Original paper copyright (c) 2026 Michael Grabchak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2604_17732/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Zolotarev Angle and Auxiliary Functions for Infinite-Variation Stable Densities

This module formalizes the Zolotarev angle $\theta_0$ and the auxiliary functions $V(\theta)$
(both for $\alpha \in (1, 2)$ and for $\alpha = 1$) appearing in Zolotarev's integral
representation of fully left-skewed $\alpha$-stable densities in the infinite-variation regime
$\alpha \in [1, 2)$.

## Main declarations

- `zolotarevTheta0`, `zolotarevTheta0_def`, `zolotarevTheta0_apply`, `zolotarevTheta0_pos`,
  `zolotarevTheta0_lt_pi_div_two`, `zolotarevTheta0_one`: Zolotarev angle $\theta_0$.
- `zolotarevV`, `zolotarevV_def`, `zolotarevV_pi_div_two`, `zolotarevV_of_ne_pi_div_two`,
  `zolotarevV_pi_div_two_eq`, `zolotarevV_neg_pi_div_two`, `zolotarevV_nonneg`,
  `zolotarevV_pos_of_mem_Ioo_left`, `zolotarevV_pos_of_mem_Ioc_right`: Zolotarev function
  $V(\theta)$ for $\alpha \in (1, 2)$ on $[-\pi / 2, \pi / 2]$.
- `hasDerivAt_zolotarevV_of_mem_Ioo_left`, `hasDerivAt_zolotarevV_of_mem_Ioo_right`,
  `continuousOn_zolotarevV_left`, `tendsto_zolotarevV_nhdsLT_pi_div_two`,
  `continuousOn_zolotarevV_right`, `strictMonoOn_zolotarevV_left`,
  `strictAntiOn_zolotarevV_right`, `zolotarevV_pi_div_two_le`,
  `tendsto_zolotarevV_atTop_nhdsWithin_ne`, `tendsto_zolotarevV_atTop_nhdsLT`,
  `tendsto_zolotarevV_atTop_nhdsGT`: derivative, continuity, monotonicity, minimum at $\pi / 2$,
  and pole divergence at $-\theta_0$.
- `zolotarevV1`, `zolotarevV1_def`, `zolotarevV1_pi_div_two`, `zolotarevV1_of_ne_pi_div_two`,
  `zolotarevV1_neg_pi_div_two`, `zolotarevV1_nonneg`, `zolotarevV1_pos`,
  `hasDerivAt_zolotarevV1`, `tendsto_zolotarevV1_nhdsLT_pi_div_two`,
  `continuousOn_zolotarevV1`, `strictAntiOn_zolotarevV1`, `zolotarevV1_pi_div_two_le`,
  `tendsto_zolotarevV1_atTop_nhdsGT`: the $\alpha = 1$ auxiliary function $V_1(\theta)$ and its
  monotonicity, continuity, minimum at $\pi / 2$, and divergence as $\theta \to (-\pi / 2)^+$.

## Source correspondence

- `SimInfVar.tex`:
  - Section 2.1 (lines 124--131): `zolotarevTheta0`, `zolotarevTheta0_pos`,
    `zolotarevTheta0_lt_pi_div_two`, `zolotarevV`.
  - Lemma 1 (`\label{lemma: V prop}`, lines 177--187; Nolan Lemma 3.8): `zolotarevV_nonneg`,
    `strictMonoOn_zolotarevV_left`, `strictAntiOn_zolotarevV_right`, `zolotarevV_neg_pi_div_two`,
    `tendsto_zolotarevV_atTop_nhdsWithin_ne`, `zolotarevV_pi_div_two`,
    `zolotarevV_pi_div_two_le`.
  - Section 2.2 (lines 263--269; Nolan Lemma 3.8; Remark `\label{remark: alpha1 notation}`):
    `zolotarevTheta0_one`, `zolotarevV1`, `zolotarevV1_nonneg`, `strictAntiOn_zolotarevV1`,
    `tendsto_zolotarevV1_atTop_nhdsGT`, `zolotarevV1_pi_div_two`, `zolotarevV1_pi_div_two_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_17732

open Filter Set
open scoped Topology

/-! ### Zolotarev Angle `θ₀` -/

/-- The Zolotarev angle $\theta_0 = \pi / \alpha - \pi / 2$ for a stability index $\alpha$. -/
def zolotarevTheta0 (α : ℝ) : ℝ :=
  Real.pi / α - Real.pi / 2

/-- Definitional unfolding of `zolotarevTheta0`. -/
lemma zolotarevTheta0_def (α : ℝ) : zolotarevTheta0 α = Real.pi / α - Real.pi / 2 :=
  rfl

/-- Evaluation of `zolotarevTheta0`. -/
@[simp, grind =]
lemma zolotarevTheta0_apply (α : ℝ) : zolotarevTheta0 α = Real.pi / α - Real.pi / 2 :=
  rfl

/-- For $\alpha \in (1, 2)$, the Zolotarev angle $\theta_0$ is strictly positive. -/
theorem zolotarevTheta0_pos {α : ℝ} (hα : α ∈ Ioo 1 2) : 0 < zolotarevTheta0 α := by
  have hlt := div_lt_div_of_pos_left Real.pi_pos (zero_lt_one.trans hα.1) hα.2
  rw [zolotarevTheta0_def]
  linarith

/-- For $\alpha \in (1, 2)$, the Zolotarev angle $\theta_0$ is strictly less than $\pi / 2$. -/
theorem zolotarevTheta0_lt_pi_div_two {α : ℝ} (hα : α ∈ Ioo 1 2) :
    zolotarevTheta0 α < Real.pi / 2 := by
  have hlt := div_lt_self Real.pi_pos hα.1
  rw [zolotarevTheta0_def]
  linarith

/-- At $\alpha = 1$, the Zolotarev angle satisfies $\theta_0 = \pi / 2$. -/
theorem zolotarevTheta0_one : zolotarevTheta0 1 = Real.pi / 2 := by
  rw [zolotarevTheta0_def, div_one]
  ring

private lemma mul_zolotarevTheta0_eq {α : ℝ} (hα : α ≠ 0) :
    α * zolotarevTheta0 α = Real.pi - Real.pi * α / 2 := by
  rw [zolotarevTheta0_def]
  field_simp [hα]

private lemma cos_mul_zolotarevTheta0_pos {α : ℝ} (hα : α ∈ Ioo 1 2) :
    0 < Real.cos (α * zolotarevTheta0 α) := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα.1).ne'
  have h1 : 0 < α * zolotarevTheta0 α :=
    mul_pos (zero_lt_one.trans hα.1) (zolotarevTheta0_pos hα)
  have h2 : α * zolotarevTheta0 α < Real.pi / 2 := by
    rw [mul_zolotarevTheta0_eq hα0]
    have : Real.pi < Real.pi * α := lt_mul_of_one_lt_right Real.pi_pos hα.1
    linarith
  exact Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans h1, h2⟩

private lemma abs_cos_pi_mul_div_two_eq {α : ℝ} (hα : α ∈ Ioo 1 2) :
    |Real.cos (Real.pi * α / 2)| = Real.cos (α * zolotarevTheta0 α) := by
  have hpi : Real.pi * α / 2 = Real.pi - α * zolotarevTheta0 α := by
    rw [mul_zolotarevTheta0_eq (zero_lt_one.trans hα.1).ne']
    ring
  rw [hpi, Real.cos_pi_sub, abs_neg, abs_of_pos (cos_mul_zolotarevTheta0_pos hα)]

/-! ### Zolotarev Auxiliary Function `V` for `α ∈ (1, 2)` -/

/-- The Zolotarev auxiliary function $V(\theta)$ for $\alpha \in (1, 2)$ on
$[-\pi / 2, \pi / 2]$, defined at $\theta = \pi / 2$ by its continuous right-endpoint limit. -/
def zolotarevV (α θ : ℝ) : ℝ :=
  let θ₀ := zolotarevTheta0 α
  if θ = Real.pi / 2 then
    (α - 1) * (α ^ (-α) * |Real.cos (Real.pi * α / 2)|) ^ (1 / (α - 1))
  else
    (Real.cos (α * θ₀)) ^ (1 / (α - 1)) * (Real.cos θ) ^ (1 / (α - 1)) *
      Real.cos ((α - 1) * θ + α * θ₀) *
      |Real.sin (α * (θ + θ₀))| ^ (-α / (α - 1))

/-- Definitional unfolding of `zolotarevV`. -/
lemma zolotarevV_def (α θ : ℝ) :
    zolotarevV α θ =
      if θ = Real.pi / 2 then
        (α - 1) * (α ^ (-α) * |Real.cos (Real.pi * α / 2)|) ^ (1 / (α - 1))
      else
        (Real.cos (α * zolotarevTheta0 α)) ^ (1 / (α - 1)) *
          (Real.cos θ) ^ (1 / (α - 1)) *
          Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) *
          |Real.sin (α * (θ + zolotarevTheta0 α))| ^ (-α / (α - 1)) :=
  rfl

/-- Endpoint evaluation of `zolotarevV` at $\theta = \pi / 2$. -/
@[simp, grind =]
lemma zolotarevV_pi_div_two (α : ℝ) :
    zolotarevV α (Real.pi / 2) =
      (α - 1) * (α ^ (-α) * |Real.cos (Real.pi * α / 2)|) ^ (1 / (α - 1)) := by
  rw [zolotarevV_def, ite_eq_left rfl]

/-- Formula for `zolotarevV` away from the right endpoint $\theta = \pi / 2$. -/
lemma zolotarevV_of_ne_pi_div_two {α θ : ℝ} (hθ : θ ≠ Real.pi / 2) :
    zolotarevV α θ =
      (Real.cos (α * zolotarevTheta0 α)) ^ (1 / (α - 1)) *
        (Real.cos θ) ^ (1 / (α - 1)) *
        Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) *
        |Real.sin (α * (θ + zolotarevTheta0 α))| ^ (-α / (α - 1)) := by
  rw [zolotarevV_def, ite_eq_right hθ]

/-- Right-endpoint formula for `zolotarevV α (π / 2)` in terms of `cos (α * θ₀)` when
`α ∈ Ioo 1 2`. -/
theorem zolotarevV_pi_div_two_eq {α : ℝ} (hα : α ∈ Ioo 1 2) :
    zolotarevV α (Real.pi / 2) =
      (α - 1) * (α ^ (-α) * Real.cos (α * zolotarevTheta0 α)) ^ (1 / (α - 1)) := by
  rw [zolotarevV_pi_div_two, abs_cos_pi_mul_div_two_eq hα]

/-- Left-endpoint evaluation `zolotarevV α (-π / 2) = 0` for `α ∈ Ioo 1 2`. -/
theorem zolotarevV_neg_pi_div_two {α : ℝ} (hα : α ∈ Ioo 1 2) :
    zolotarevV α (-Real.pi / 2) = 0 := by
  have hcos : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  rw [zolotarevV_of_ne_pi_div_two (by linarith [Real.pi_pos]), hcos,
    Real.zero_rpow (one_div_ne_zero (sub_ne_zero.mpr hα.1.ne')), mul_zero, zero_mul, zero_mul]

private lemma zolotarevA_eq {α θ : ℝ} (hα : α ≠ 0) :
    (α - 1) * θ + α * zolotarevTheta0 α = Real.pi / 2 - (α - 1) * (Real.pi / 2 - θ) := by
  rw [mul_zolotarevTheta0_eq hα]
  ring

private lemma cos_zolotarevA_pos {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ico (-Real.pi / 2) (Real.pi / 2)) :
    0 < Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) := by
  rw [zolotarevA_eq (zero_lt_one.trans hα.1).ne']
  have h1 : 0 < α - 1 := sub_pos.mpr hα.1
  have h2 : 0 < Real.pi / 2 - θ := sub_pos.mpr hθ.2
  have h3 : α - 1 < 1 := by linarith [hα.2]
  have h4 : Real.pi / 2 - θ ≤ Real.pi := by linarith [hθ.1]
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

private lemma zolotarevC_eq_pi_sub {α θ : ℝ} (hα : α ≠ 0) :
    α * (θ + zolotarevTheta0 α) = Real.pi - α * (Real.pi / 2 - θ) := by
  rw [mul_add, mul_zolotarevTheta0_eq hα]
  ring

private lemma sin_zolotarevC_neg_left {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ico (-Real.pi / 2) (-zolotarevTheta0 α)) :
    Real.sin (α * (θ + zolotarevTheta0 α)) < 0 := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hlo : -Real.pi < α * (θ + zolotarevTheta0 α) := by
    have : -Real.pi < α * (-Real.pi / 2 + zolotarevTheta0 α) := by
      rw [mul_add, mul_zolotarevTheta0_eq hα0.ne']
      nlinarith [Real.pi_pos, hα.2]
    exact this.trans_le (mul_le_mul_of_nonneg_left (by linarith [hθ.1]) hα0.le)
  have hhi : α * (θ + zolotarevTheta0 α) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith [hθ.2])
  have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hhi) (neg_lt.mpr hlo)
  rwa [Real.sin_neg, neg_pos] at hpos

private lemma sin_zolotarevC_pos_right {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2)) :
    0 < Real.sin (α * (θ + zolotarevTheta0 α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 (by linarith [hθ.1])) ?_
  rw [zolotarevC_eq_pi_sub hα0.ne']
  linarith [mul_pos hα0 (sub_pos.mpr hθ.2)]

private lemma cos_nonneg_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    0 ≤ Real.cos θ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hlo
  · simp [neg_div]
  · rcases eq_or_lt_of_le hθ.2 with rfl | hhi
    · simp
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩).le

/-- Nonnegativity of `zolotarevV α` on $[-\pi / 2, \pi / 2]$ for $\alpha \in (1, 2)$. -/
theorem zolotarevV_nonneg {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2)) : 0 ≤ zolotarevV α θ := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · rw [zolotarevV_pi_div_two_eq hα]
    exact mul_nonneg (sub_nonneg.mpr hα.1.le) (Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hα.1).le _)
        (cos_mul_zolotarevTheta0_pos hα).le) _)
  · rw [zolotarevV_of_ne_pi_div_two hlt.ne]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (cos_mul_zolotarevTheta0_pos hα).le _)
      (Real.rpow_nonneg (cos_nonneg_of_mem_Icc hθ) _))
      (cos_zolotarevA_pos hα ⟨hθ.1, hlt⟩).le) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Strict positivity of `zolotarevV α` on $(-\pi / 2, -\theta_0)$ for $\alpha \in (1, 2)$. -/
theorem zolotarevV_pos_of_mem_Ioo_left {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α)) : 0 < zolotarevV α θ := by
  have hlt : θ < Real.pi / 2 := by linarith [hθ.2, zolotarevTheta0_pos hα, Real.pi_pos]
  rw [zolotarevV_of_ne_pi_div_two hlt.ne]
  exact mul_pos (mul_pos (mul_pos
    (Real.rpow_pos_of_pos (cos_mul_zolotarevTheta0_pos hα) _)
    (Real.rpow_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩) _))
    (cos_zolotarevA_pos hα ⟨hθ.1.le, hlt⟩))
    (Real.rpow_pos_of_pos (abs_pos.mpr (sin_zolotarevC_neg_left hα ⟨hθ.1.le, hθ.2⟩).ne) _)

/-- Strict positivity of `zolotarevV α` on $(-\theta_0, \pi / 2]$ for $\alpha \in (1, 2)$. -/
theorem zolotarevV_pos_of_mem_Ioc_right {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2)) : 0 < zolotarevV α θ := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · rw [zolotarevV_pi_div_two_eq hα]
    exact mul_pos (sub_pos.mpr hα.1) (Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hα.1) _)
        (cos_mul_zolotarevTheta0_pos hα)) _)
  · have hlo : -Real.pi / 2 < θ := by linarith [zolotarevTheta0_lt_pi_div_two hα, hθ.1]
    rw [zolotarevV_of_ne_pi_div_two hlt.ne]
    exact mul_pos (mul_pos (mul_pos
      (Real.rpow_pos_of_pos (cos_mul_zolotarevTheta0_pos hα) _)
      (Real.rpow_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩) _))
      (cos_zolotarevA_pos hα ⟨hlo.le, hlt⟩))
      (Real.rpow_pos_of_pos (abs_pos.mpr (sin_zolotarevC_pos_right hα ⟨hθ.1, hlt⟩).ne') _)

/-! ### Derivative, Monotonicity, Continuity, and Pole Behavior of `zolotarevV` -/

private lemma zolotarevV_deriv_trig_alg {α θ : ℝ} (hα : α ≠ 1)
    (hcosA : Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) ≠ 0) (hcosθ : Real.cos θ ≠ 0)
    (hsinC : Real.sin (α * (θ + zolotarevTheta0 α)) ≠ 0) :
    -Real.sin θ / ((α - 1) * Real.cos θ) -
        (α - 1) * Real.sin ((α - 1) * θ + α * zolotarevTheta0 α) /
          Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) -
        α ^ 2 * Real.cos (α * (θ + zolotarevTheta0 α)) /
          ((α - 1) * Real.sin (α * (θ + zolotarevTheta0 α))) =
      -((Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) +
            (α - 1) * Real.cos θ * Real.cos (α * (θ + zolotarevTheta0 α))) ^ 2 +
          (α - 1) ^ 2 * Real.cos θ ^ 2 * Real.sin (α * (θ + zolotarevTheta0 α)) ^ 2) /
        ((α - 1) * Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) * Real.cos θ *
          Real.sin (α * (θ + zolotarevTheta0 α))) := by
  set A := (α - 1) * θ + α * zolotarevTheta0 α
  set C := α * (θ + zolotarevTheta0 α)
  have hC1 : Real.cos A = Real.cos C * Real.cos θ + Real.sin C * Real.sin θ := by
    rw [show A = C - θ by dsimp [A, C]; ring, Real.cos_sub]
  have hC2 : Real.cos θ = Real.cos C * Real.cos A + Real.sin C * Real.sin A := by
    rw [show θ = C - A by dsimp [A, C]; ring, Real.cos_sub]
  have hsinθ : Real.sin θ * Real.sin C = Real.cos A - Real.cos C * Real.cos θ := by linarith
  have hsinA : Real.sin A * Real.sin C = Real.cos θ - Real.cos C * Real.cos A := by linarith
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  field_simp
  linear_combination -Real.cos A * hsinθ - (α - 1) ^ 2 * Real.cos θ * hsinA +
    (α - 1) ^ 2 * Real.cos θ ^ 2 * Real.sin_sq C

private lemma zolotarevV_signed_deriv_alg {α K cθ cθp sinθ cA sinA s sC cosC sCq : ℝ}
    (hα : α - 1 ≠ 0) (hcθ : cθ ≠ 0) (hcA : cA ≠ 0) (hs : s ≠ 0) (hsC : sC ≠ 0) :
    (K * (-sinθ * (1 / (α - 1)) * (cθp * cθ⁻¹)) * cA + K * cθp * (-sinA * (α - 1))) * sCq +
        K * cθp * cA * (s * (cosC * α) * (-α / (α - 1)) * (sCq * (s * sC)⁻¹)) =
      K * cθp * cA * sCq *
        (-sinθ / ((α - 1) * cθ) - (α - 1) * sinA / cA - α ^ 2 * cosC / ((α - 1) * sC)) := by
  field_simp
  ring

private lemma hasDerivAt_zolotarevV_signed {α θ s : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hs : s = 1 ∨ s = -1)
    (hsin_pos : 0 < s * Real.sin (α * (θ + zolotarevTheta0 α))) :
    HasDerivAt (fun t ↦
      (Real.cos (α * zolotarevTheta0 α)) ^ (1 / (α - 1)) * (Real.cos t) ^ (1 / (α - 1)) *
        Real.cos ((α - 1) * t + α * zolotarevTheta0 α) *
        (s * Real.sin (α * (t + zolotarevTheta0 α))) ^ (-α / (α - 1)))
      (zolotarevV α θ *
        (-((Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) +
              (α - 1) * Real.cos θ * Real.cos (α * (θ + zolotarevTheta0 α))) ^ 2 +
            (α - 1) ^ 2 * Real.cos θ ^ 2 * Real.sin (α * (θ + zolotarevTheta0 α)) ^ 2) /
          ((α - 1) * Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) * Real.cos θ *
            Real.sin (α * (θ + zolotarevTheta0 α))))) θ := by
  set θ₀ := zolotarevTheta0 α
  set A := (α - 1) * θ + α * θ₀
  set C := α * (θ + θ₀)
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.1.ne'
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hcosA : 0 < Real.cos A := cos_zolotarevA_pos hα ⟨hθ.1.le, hθ.2⟩
  have hsinC : Real.sin C ≠ 0 := fun h ↦ by simp [C, h] at hsin_pos
  have h1 := (Real.hasDerivAt_cos θ).rpow_const (p := 1 / (α - 1)) (Or.inl hcosθ.ne')
  have h2 := (by simpa using ((hasDerivAt_id' θ).const_mul (α - 1)).add_const (α * θ₀) :
    HasDerivAt (fun t ↦ (α - 1) * t + α * θ₀) (α - 1) θ).cos
  have h3 := ((by simpa using ((hasDerivAt_id' θ).add_const θ₀).const_mul α :
    HasDerivAt (fun t ↦ α * (t + θ₀)) α θ).sin.const_mul s).rpow_const
    (p := -α / (α - 1)) (Or.inl hsin_pos.ne')
  refine (((h1.const_mul ((Real.cos (α * θ₀)) ^ (1 / (α - 1)))).mul h2).mul h3).congr_deriv ?_
  have habs_sin : |Real.sin C| = s * Real.sin C := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hsin_pos ⊢; exact abs_of_pos hsin_pos
    · rw [neg_one_mul] at hsin_pos ⊢; exact abs_of_neg (neg_pos.mp hsin_pos)
  rw [zolotarevV_of_ne_pi_div_two hθ.2.ne, habs_sin,
    ← zolotarevV_deriv_trig_alg hα.1.ne' hcosA.ne' hcosθ.ne' hsinC]
  change (Real.cos (α * θ₀) ^ (1 / (α - 1)) * (-Real.sin θ * (1 / (α - 1)) *
      Real.cos θ ^ (1 / (α - 1) - 1)) * Real.cos A +
      Real.cos (α * θ₀) ^ (1 / (α - 1)) * Real.cos θ ^ (1 / (α - 1)) * (-Real.sin A * (α - 1))) *
      (s * Real.sin C) ^ (-α / (α - 1)) +
      Real.cos (α * θ₀) ^ (1 / (α - 1)) * Real.cos θ ^ (1 / (α - 1)) * Real.cos A *
      (s * (Real.cos C * α) * (-α / (α - 1)) * (s * Real.sin C) ^ (-α / (α - 1) - 1)) = _
  rw [Real.rpow_sub_one hcosθ.ne', Real.rpow_sub_one hsin_pos.ne']
  exact zolotarevV_signed_deriv_alg hα1 hcosθ.ne' hcosA.ne' hs0 hsinC

/-- Analytic derivative of `zolotarevV α` on $(-\pi / 2, -\theta_0)$ for $\alpha \in (1, 2)$. -/
theorem hasDerivAt_zolotarevV_of_mem_Ioo_left {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α)) :
    HasDerivAt (zolotarevV α)
      (zolotarevV α θ *
        (-((Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) +
              (α - 1) * Real.cos θ * Real.cos (α * (θ + zolotarevTheta0 α))) ^ 2 +
            (α - 1) ^ 2 * Real.cos θ ^ 2 * Real.sin (α * (θ + zolotarevTheta0 α)) ^ 2) /
          ((α - 1) * Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) * Real.cos θ *
            Real.sin (α * (θ + zolotarevTheta0 α))))) θ := by
  have hlt : θ < Real.pi / 2 := by linarith [hθ.2, zolotarevTheta0_pos hα, Real.pi_pos]
  have hd := hasDerivAt_zolotarevV_signed hα ⟨hθ.1, hlt⟩ (Or.inr rfl)
    (by rw [neg_one_mul, neg_pos]; exact sin_zolotarevC_neg_left hα ⟨hθ.1.le, hθ.2⟩)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  have ht_lt : t < Real.pi / 2 := by linarith [ht.2, zolotarevTheta0_pos hα, Real.pi_pos]
  rw [zolotarevV_of_ne_pi_div_two ht_lt.ne,
    abs_of_neg (sin_zolotarevC_neg_left hα ⟨ht.1.le, ht.2⟩), neg_one_mul]

/-- Analytic derivative of `zolotarevV α` on $(-\theta_0, \pi / 2)$ for $\alpha \in (1, 2)$. -/
theorem hasDerivAt_zolotarevV_of_mem_Ioo_right {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2)) :
    HasDerivAt (zolotarevV α)
      (zolotarevV α θ *
        (-((Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) +
              (α - 1) * Real.cos θ * Real.cos (α * (θ + zolotarevTheta0 α))) ^ 2 +
            (α - 1) ^ 2 * Real.cos θ ^ 2 * Real.sin (α * (θ + zolotarevTheta0 α)) ^ 2) /
          ((α - 1) * Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) * Real.cos θ *
            Real.sin (α * (θ + zolotarevTheta0 α))))) θ := by
  have hlo : -Real.pi / 2 < θ := by linarith [zolotarevTheta0_lt_pi_div_two hα, hθ.1]
  have hd := hasDerivAt_zolotarevV_signed hα ⟨hlo, hθ.2⟩ (Or.inl rfl)
    (by rw [one_mul]; exact sin_zolotarevC_pos_right hα hθ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
  rw [zolotarevV_of_ne_pi_div_two ht.2.ne,
    abs_of_pos (sin_zolotarevC_pos_right hα ht), one_mul]

/-- Continuity of `zolotarevV α` on $(-\pi / 2, -\theta_0)$ for $\alpha \in (1, 2)$. -/
theorem continuousOn_zolotarevV_left {α : ℝ} (hα : α ∈ Ioo 1 2) :
    ContinuousOn (zolotarevV α) (Ioo (-Real.pi / 2) (-zolotarevTheta0 α)) :=
  fun _ hθ ↦ (hasDerivAt_zolotarevV_of_mem_Ioo_left hα hθ).continuousAt.continuousWithinAt

private lemma tendsto_sin_mul_sub_div_nhdsLT {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun θ : ℝ ↦ Real.sin (c * (Real.pi / 2 - θ)) / (c * (Real.pi / 2 - θ)))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  refine Real.tendsto_sin_div_nhdsNE_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun θ hθ ↦ mul_ne_zero hc (sub_ne_zero.mpr hθ.ne')))
  have hcont : Continuous fun θ : ℝ ↦ c * (Real.pi / 2 - θ) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  simpa only [sub_self, mul_zero] using (hcont.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds

private lemma sin_rpow_eq_mul_div {x p : ℝ} (hx : 0 < x) (hsin : 0 ≤ Real.sin x) :
    Real.sin x ^ p = x ^ p * (Real.sin x / x) ^ p := by
  rw [← Real.mul_rpow hx.le (div_nonneg hsin hx.le), mul_div_cancel₀ _ hx.ne']

/-- Left-hand limit of `zolotarevV α` at $\pi / 2$ equals `zolotarevV α (π / 2)` for
$\alpha \in (1, 2)$. -/
theorem tendsto_zolotarevV_nhdsLT_pi_div_two {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Tendsto (zolotarevV α) (𝓝[<] (Real.pi / 2)) (𝓝 (zolotarevV α (Real.pi / 2))) := by
  set p := 1 / (α - 1)
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have h_sin1 : Tendsto (fun θ : ℝ ↦ Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa only [one_mul] using tendsto_sin_mul_sub_div_nhdsLT one_ne_zero
  have h_sinA := tendsto_sin_mul_sub_div_nhdsLT hα1.ne'
  have h_sinC := tendsto_sin_mul_sub_div_nhdsLT hα0.ne'
  have h_lim : Tendsto (fun θ : ℝ ↦
      (α - 1) * (α ^ (-α) * Real.cos (α * zolotarevTheta0 α)) ^ p *
        (Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ)) ^ p *
        (Real.sin ((α - 1) * (Real.pi / 2 - θ)) / ((α - 1) * (Real.pi / 2 - θ))) *
        (Real.sin (α * (Real.pi / 2 - θ)) / (α * (Real.pi / 2 - θ))) ^ (-α / (α - 1)))
      (𝓝[<] (Real.pi / 2)) (𝓝 (zolotarevV α (Real.pi / 2))) := by
    have hprod := (((tendsto_const_nhds
      (x := (α - 1) * (α ^ (-α) * Real.cos (α * zolotarevTheta0 α)) ^ p)).mul
      (h_sin1.rpow_const (p := p) (Or.inl one_ne_zero))).mul h_sinA).mul
      (h_sinC.rpow_const (p := -α / (α - 1)) (Or.inl one_ne_zero))
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, mul_one] at hprod
    rwa [zolotarevV_pi_div_two_eq hα]
  refine h_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT
    (by linarith [zolotarevTheta0_pos hα, Real.pi_pos] : -zolotarevTheta0 α < Real.pi / 2)]
    with θ hθ
  have hu_pos : 0 < Real.pi / 2 - θ := sub_pos.mpr hθ.2
  have hcosθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [zolotarevTheta0_lt_pi_div_two hα, hθ.1], hθ.2⟩
  have hsinC : 0 < Real.sin (α * (θ + zolotarevTheta0 α)) := sin_zolotarevC_pos_right hα hθ
  have hcos_eq : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
  have hA_eq : Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) =
      ((α - 1) * (Real.pi / 2 - θ)) *
        (Real.sin ((α - 1) * (Real.pi / 2 - θ)) / ((α - 1) * (Real.pi / 2 - θ))) := by
    rw [zolotarevA_eq hα0.ne', Real.cos_pi_div_two_sub,
      mul_div_cancel₀ _ (mul_ne_zero hα1.ne' hu_pos.ne')]
  have hC_eq : Real.sin (α * (θ + zolotarevTheta0 α)) =
      Real.sin (α * (Real.pi / 2 - θ)) := by
    rw [zolotarevC_eq_pi_sub hα0.ne', Real.sin_pi_sub]
  have h_u_comb : (Real.pi / 2 - θ) ^ p * ((α - 1) * (Real.pi / 2 - θ)) *
      (α * (Real.pi / 2 - θ)) ^ (-α / (α - 1)) = (α - 1) * (α ^ (-α)) ^ p := by
    have h_u_pow : (Real.pi / 2 - θ) ^ p * (Real.pi / 2 - θ) *
        (Real.pi / 2 - θ) ^ (-α / (α - 1)) = 1 := by
      nth_rw 2 [← Real.rpow_one (Real.pi / 2 - θ)]
      rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos,
        show p + 1 + -α / (α - 1) = 0 by dsimp [p]; field_simp [hα1.ne']; ring,
        Real.rpow_zero]
    have h_α_pow : (α ^ (-α)) ^ p = α ^ (-α / (α - 1)) := by
      rw [← Real.rpow_mul hα0.le]; congr 1; dsimp [p]; ring
    rw [Real.mul_rpow hα0.le hu_pos.le, h_α_pow]
    linear_combination (α - 1) * α ^ (-α / (α - 1)) * h_u_pow
  have h_K_comb : (Real.cos (α * zolotarevTheta0 α)) ^ p * (α ^ (-α)) ^ p =
      (α ^ (-α) * Real.cos (α * zolotarevTheta0 α)) ^ p := by
    rw [← Real.mul_rpow (cos_mul_zolotarevTheta0_pos hα).le (Real.rpow_nonneg hα0.le _), mul_comm]
  have h_const : (α - 1) * (α ^ (-α) * Real.cos (α * zolotarevTheta0 α)) ^ p =
      Real.cos (α * zolotarevTheta0 α) ^ p * ((Real.pi / 2 - θ) ^ p *
        ((α - 1) * (Real.pi / 2 - θ)) * (α * (Real.pi / 2 - θ)) ^ (-α / (α - 1))) := by
    rw [h_u_comb, ← h_K_comb]; ring
  rw [zolotarevV_of_ne_pi_div_two hθ.2.ne, hcos_eq,
    sin_rpow_eq_mul_div hu_pos (by rw [← hcos_eq]; exact hcosθ.le), hA_eq,
    abs_of_pos hsinC, hC_eq,
    sin_rpow_eq_mul_div (mul_pos hα0 hu_pos) (by rw [← hC_eq]; exact hsinC.le),
    show (1 : ℝ) / (α - 1) = p from rfl, h_const]
  ring

/-- Continuity of `zolotarevV α` on $(-\theta_0, \pi / 2]$ for $\alpha \in (1, 2)$. -/
theorem continuousOn_zolotarevV_right {α : ℝ} (hα : α ∈ Ioo 1 2) :
    ContinuousOn (zolotarevV α) (Ioc (-zolotarevTheta0 α) (Real.pi / 2)) := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · have hlt_range : -zolotarevTheta0 α < Real.pi / 2 := by
      linarith [zolotarevTheta0_pos hα, Real.pi_div_two_pos]
    rw [continuousWithinAt_Ioc_iff_Iic hlt_range, ← continuousWithinAt_Iio_iff_Iic]
    exact tendsto_zolotarevV_nhdsLT_pi_div_two hα
  · exact (hasDerivAt_zolotarevV_of_mem_Ioo_right hα ⟨hθ.1, hlt⟩).continuousAt.continuousWithinAt

private lemma zolotarevV_deriv_num_neg {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hcosθ : 0 < Real.cos θ) (hsinC : Real.sin (α * (θ + zolotarevTheta0 α)) ≠ 0) :
    -((Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) +
          (α - 1) * Real.cos θ * Real.cos (α * (θ + zolotarevTheta0 α))) ^ 2 +
        (α - 1) ^ 2 * Real.cos θ ^ 2 * Real.sin (α * (θ + zolotarevTheta0 α)) ^ 2) < 0 := by
  have hsq : 0 < (α - 1) ^ 2 * Real.cos θ ^ 2 *
      Real.sin (α * (θ + zolotarevTheta0 α)) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hα.1)) (sq_pos_of_pos hcosθ))
      (sq_pos_of_ne_zero hsinC)
  linarith [sq_nonneg (Real.cos ((α - 1) * θ + α * zolotarevTheta0 α) +
    (α - 1) * Real.cos θ * Real.cos (α * (θ + zolotarevTheta0 α)))]

/-- Strict monotonicity of `zolotarevV α` on $(-\pi / 2, -\theta_0)$ for $\alpha \in (1, 2)$. -/
theorem strictMonoOn_zolotarevV_left {α : ℝ} (hα : α ∈ Ioo 1 2) :
    StrictMonoOn (zolotarevV α) (Ioo (-Real.pi / 2) (-zolotarevTheta0 α)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_zolotarevV_left hα) ?_
  intro θ hθ
  rw [interior_Ioo] at hθ
  rw [(hasDerivAt_zolotarevV_of_mem_Ioo_left hα hθ).deriv]
  have hlt : θ < Real.pi / 2 := by linarith [hθ.2, zolotarevTheta0_pos hα, Real.pi_pos]
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩
  have hcosA := cos_zolotarevA_pos hα ⟨hθ.1.le, hlt⟩
  have hsinC := sin_zolotarevC_neg_left hα ⟨hθ.1.le, hθ.2⟩
  exact mul_pos (zolotarevV_pos_of_mem_Ioo_left hα hθ)
    (div_pos_of_neg_of_neg (zolotarevV_deriv_num_neg hα hcosθ hsinC.ne)
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hα.1) hcosA) hcosθ) hsinC))

/-- Strict antitonicity of `zolotarevV α` on $(-\theta_0, \pi / 2]$ for $\alpha \in (1, 2)$. -/
theorem strictAntiOn_zolotarevV_right {α : ℝ} (hα : α ∈ Ioo 1 2) :
    StrictAntiOn (zolotarevV α) (Ioc (-zolotarevTheta0 α) (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (continuousOn_zolotarevV_right hα) ?_
  intro θ hθ
  rw [interior_Ioc] at hθ
  rw [(hasDerivAt_zolotarevV_of_mem_Ioo_right hα hθ).deriv]
  have hlo : -Real.pi / 2 < θ := by linarith [zolotarevTheta0_lt_pi_div_two hα, hθ.1]
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ.2⟩
  have hcosA := cos_zolotarevA_pos hα ⟨hlo.le, hθ.2⟩
  have hsinC := sin_zolotarevC_pos_right hα hθ
  exact mul_neg_of_pos_of_neg (zolotarevV_pos_of_mem_Ioc_right hα ⟨hθ.1, hθ.2.le⟩)
    (div_neg_of_neg_of_pos (zolotarevV_deriv_num_neg hα hcosθ hsinC.ne')
      (mul_pos (mul_pos (mul_pos (sub_pos.mpr hα.1) hcosA) hcosθ) hsinC))

/-- Lower bound `zolotarevV α (π / 2) ≤ zolotarevV α θ` for $\theta \in (-\theta_0, \pi / 2]$
and $\alpha \in (1, 2)$. -/
theorem zolotarevV_pi_div_two_le {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioc (-zolotarevTheta0 α) (Real.pi / 2)) :
    zolotarevV α (Real.pi / 2) ≤ zolotarevV α θ :=
  (strictAntiOn_zolotarevV_right hα).antitoneOn hθ
    ⟨by linarith [zolotarevTheta0_pos hα, Real.pi_div_two_pos], le_rfl⟩ hθ.2

/-- Divergence of `zolotarevV α` to $+\infty$ along the punctured neighborhood of $-\theta_0$
for $\alpha \in (1, 2)$. -/
theorem tendsto_zolotarevV_atTop_nhdsWithin_ne {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Tendsto (zolotarevV α) (𝓝[≠] (-zolotarevTheta0 α)) atTop := by
  set θ₀ := zolotarevTheta0 α
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hθ₀_Ioo : -θ₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [zolotarevTheta0_lt_pi_div_two hα],
      by linarith [zolotarevTheta0_pos hα, Real.pi_div_two_pos]⟩
  have hcos_θ₀ : 0 < Real.cos (-θ₀) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀_Ioo.1], hθ₀_Ioo.2⟩
  let F : ℝ → ℝ := fun θ ↦
    (Real.cos (α * θ₀)) ^ (1 / (α - 1)) * (Real.cos θ) ^ (1 / (α - 1)) *
      Real.cos ((α - 1) * θ + α * θ₀)
  have hF_pos : 0 < F (-θ₀) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (cos_mul_zolotarevTheta0_pos hα) _)
      (Real.rpow_pos_of_pos hcos_θ₀ _)) (cos_zolotarevA_pos hα ⟨hθ₀_Ioo.1.le, hθ₀_Ioo.2⟩)
  have hF_cont : ContinuousAt F (-θ₀) :=
    (ContinuousAt.mul (ContinuousAt.mul continuousAt_const
      (Real.continuous_cos.continuousAt.rpow_const (Or.inl hcos_θ₀.ne')))
      (Real.continuous_cos.continuousAt.comp
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt))
  have hsin_to_zero : Tendsto (fun θ : ℝ ↦ |Real.sin (α * (θ + θ₀))|) (𝓝[≠] (-θ₀)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun θ : ℝ ↦ |Real.sin (α * (θ + θ₀))| :=
        (Real.continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const))).abs
      simpa only [neg_add_cancel, mul_zero, Real.sin_zero, abs_zero] using
        (hcont.tendsto (-θ₀)).mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hθ₀_Ioo), self_mem_nhdsWithin]
        with θ hθ hne
      rw [mem_Ioi, abs_pos]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (sin_zolotarevC_neg_left hα ⟨hθ.1.le, hlt⟩).ne
      · exact (sin_zolotarevC_pos_right hα ⟨hgt, hθ.2⟩).ne'
  have hmul := (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop hF_pos
    ((tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (neg_neg_of_pos hα0) hα1)).comp
      hsin_to_zero)
  refine hmul.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hθ₀_Ioo)] with θ hθ
  exact (zolotarevV_of_ne_pi_div_two hθ.2.ne).symm

/-- Left-hand divergence `zolotarevV α` $\to +\infty$ as $\theta \to (-\theta_0)^-$ for
$\alpha \in (1, 2)$. -/
theorem tendsto_zolotarevV_atTop_nhdsLT {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Tendsto (zolotarevV α) (𝓝[<] (-zolotarevTheta0 α)) atTop :=
  (tendsto_zolotarevV_atTop_nhdsWithin_ne hα).mono_left (nhdsLT_le_nhdsNE _)

/-- Right-hand divergence `zolotarevV α` $\to +\infty$ as $\theta \to (-\theta_0)^+$ for
$\alpha \in (1, 2)$. -/
theorem tendsto_zolotarevV_atTop_nhdsGT {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Tendsto (zolotarevV α) (𝓝[>] (-zolotarevTheta0 α)) atTop :=
  (tendsto_zolotarevV_atTop_nhdsWithin_ne hα).mono_left (nhdsGT_le_nhdsNE _)

/-! ### Zolotarev Auxiliary Function `V₁` for `α = 1` -/

/-- The $\alpha = 1$ Zolotarev auxiliary function $V_1(\theta)$ on $[-\pi / 2, \pi / 2]$,
defined at $\theta = \pi / 2$ by its continuous limit $2 / (\pi e)$. -/
def zolotarevV1 (θ : ℝ) : ℝ :=
  if θ = Real.pi / 2 then
    2 / (Real.pi * Real.exp 1)
  else
    ((1 - (2 / Real.pi) * θ) / Real.cos θ) * Real.exp ((θ - Real.pi / 2) * Real.tan θ)

/-- Definitional unfolding of `zolotarevV1`. -/
lemma zolotarevV1_def (θ : ℝ) :
    zolotarevV1 θ =
      if θ = Real.pi / 2 then
        2 / (Real.pi * Real.exp 1)
      else
        ((1 - (2 / Real.pi) * θ) / Real.cos θ) * Real.exp ((θ - Real.pi / 2) * Real.tan θ) :=
  rfl

/-- Endpoint evaluation of `zolotarevV1` at $\theta = \pi / 2$. -/
@[simp, grind =]
lemma zolotarevV1_pi_div_two : zolotarevV1 (Real.pi / 2) = 2 / (Real.pi * Real.exp 1) := by
  rw [zolotarevV1_def, ite_eq_left rfl]

/-- Formula for `zolotarevV1` away from the right endpoint $\theta = \pi / 2$. -/
lemma zolotarevV1_of_ne_pi_div_two {θ : ℝ} (hθ : θ ≠ Real.pi / 2) :
    zolotarevV1 θ =
      ((1 - (2 / Real.pi) * θ) / Real.cos θ) * Real.exp ((θ - Real.pi / 2) * Real.tan θ) := by
  rw [zolotarevV1_def, ite_eq_right hθ]

/-- Left-endpoint evaluation `zolotarevV1 (-π / 2) = 0`. -/
theorem zolotarevV1_neg_pi_div_two : zolotarevV1 (-Real.pi / 2) = 0 := by
  have hcos : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  rw [zolotarevV1_of_ne_pi_div_two (by linarith [Real.pi_pos]), hcos, div_zero, zero_mul]

private lemma one_sub_two_div_pi_mul_eq (θ : ℝ) :
    1 - (2 / Real.pi) * θ = (2 / Real.pi) * (Real.pi / 2 - θ) := by
  field_simp [Real.pi_ne_zero]

/-- Nonnegativity of `zolotarevV1` on $[-\pi / 2, \pi / 2]$. -/
theorem zolotarevV1_nonneg {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    0 ≤ zolotarevV1 θ := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · rw [zolotarevV1_pi_div_two]; positivity
  · rw [zolotarevV1_of_ne_pi_div_two hlt.ne, one_sub_two_div_pi_mul_eq]
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le))
      (cos_nonneg_of_mem_Icc hθ)) (Real.exp_pos _).le

/-- Strict positivity of `zolotarevV1` on $(-\pi / 2, \pi / 2]$. -/
theorem zolotarevV1_pos {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi / 2) (Real.pi / 2)) :
    0 < zolotarevV1 θ := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · rw [zolotarevV1_pi_div_two]; positivity
  · rw [zolotarevV1_of_ne_pi_div_two hlt.ne, one_sub_two_div_pi_mul_eq]
    exact mul_pos (div_pos (mul_pos (by positivity) (sub_pos.mpr hlt))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩)) (Real.exp_pos _)

private lemma zolotarevV1_deriv_alg {u c s E : ℝ} (hu : u ≠ 0) (hc : c ≠ 0)
    (hcs : s ^ 2 + c ^ 2 = 1) :
    (-(2 / Real.pi) * c - (2 / Real.pi * u) * (-s)) / c ^ 2 * E +
        (2 / Real.pi * u) / c * (E * (s / c + (-u) * (1 / c ^ 2))) =
      ((2 / Real.pi * u) / c * E) * (-((c - u * s) ^ 2 + u ^ 2 * c ^ 2) / (u * c ^ 2)) := by
  field_simp [Real.pi_ne_zero]
  ring_nf
  rw [eq_sub_of_add_eq hcs]
  ring

/-- Analytic derivative of `zolotarevV1` on $(-\pi / 2, \pi / 2)$. -/
theorem hasDerivAt_zolotarevV1 {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt zolotarevV1
      (zolotarevV1 θ *
        (-((Real.cos θ - (Real.pi / 2 - θ) * Real.sin θ) ^ 2 +
            (Real.pi / 2 - θ) ^ 2 * Real.cos θ ^ 2) /
          ((Real.pi / 2 - θ) * Real.cos θ ^ 2))) θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (2 / Real.pi) * t) (-(2 / Real.pi)) θ := by
    simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub ((hasDerivAt_id' θ).const_mul (2 / Real.pi))
  have hq := h1.div (Real.hasDerivAt_cos θ) hcos.ne'
  have hexp := (((hasDerivAt_id' θ).sub_const (Real.pi / 2)).mul
    (Real.hasDerivAt_tan hcos.ne')).exp
  refine ((hq.mul hexp).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact zolotarevV1_of_ne_pi_div_two ht.2.ne
  · change (-(2 / Real.pi) * Real.cos θ - (1 - 2 / Real.pi * θ) * -Real.sin θ) /
        Real.cos θ ^ 2 * Real.exp ((θ - Real.pi / 2) * Real.tan θ) +
        (1 - 2 / Real.pi * θ) / Real.cos θ * (Real.exp ((θ - Real.pi / 2) * Real.tan θ) *
          (1 * Real.tan θ + (θ - Real.pi / 2) * (1 / Real.cos θ ^ 2))) = _
    rw [zolotarevV1_of_ne_pi_div_two hθ.2.ne, one_sub_two_div_pi_mul_eq, one_mul,
      Real.tan_eq_sin_div_cos, show θ - Real.pi / 2 = -(Real.pi / 2 - θ) by ring]
    exact zolotarevV1_deriv_alg (sub_pos.mpr hθ.2).ne' hcos.ne' (Real.sin_sq_add_cos_sq θ)

/-- Left-hand limit of `zolotarevV1` at $\pi / 2$ equals `zolotarevV1 (π / 2)`. -/
theorem tendsto_zolotarevV1_nhdsLT_pi_div_two :
    Tendsto zolotarevV1 (𝓝[<] (Real.pi / 2)) (𝓝 (zolotarevV1 (Real.pi / 2))) := by
  have h_sin : Tendsto (fun θ : ℝ ↦ Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa only [one_mul] using tendsto_sin_mul_sub_div_nhdsLT one_ne_zero
  have h_inv : Tendsto (fun θ : ℝ ↦ (Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))⁻¹)
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by simpa using h_sin.inv₀ one_ne_zero
  have h_cos : Tendsto (fun θ : ℝ ↦ Real.cos (Real.pi / 2 - θ))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    have hcont : Continuous fun θ : ℝ ↦ Real.cos (Real.pi / 2 - θ) :=
      Real.continuous_cos.comp (continuous_const.sub continuous_id)
    simpa only [sub_self, Real.cos_zero] using
      (hcont.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have h_exp : Tendsto (fun θ : ℝ ↦
      Real.exp (-Real.cos (Real.pi / 2 - θ) *
        (Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))⁻¹))
      (𝓝[<] (Real.pi / 2)) (𝓝 (Real.exp (-1))) :=
    (Real.continuous_exp.tendsto (-1)).comp (by simpa using h_cos.neg.mul h_inv)
  have h_lim : Tendsto (fun θ : ℝ ↦
      (2 / Real.pi) * (Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))⁻¹ *
        Real.exp (-Real.cos (Real.pi / 2 - θ) *
          (Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))⁻¹))
      (𝓝[<] (Real.pi / 2)) (𝓝 (zolotarevV1 (Real.pi / 2))) := by
    convert (tendsto_const_nhds (x := 2 / Real.pi).mul h_inv).mul h_exp using 2
    rw [zolotarevV1_pi_div_two, Real.exp_neg]
    ring
  refine h_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_self Real.pi_div_two_pos)] with θ hθ
  have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
  have h1 : (1 - (2 / Real.pi) * θ) / Real.cos θ =
      (2 / Real.pi) * (Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))⁻¹ := by
    rw [Real.sin_pi_div_two_sub, inv_div]
    field_simp [Real.pi_ne_zero, hcos_ne]
  have h2 : (θ - Real.pi / 2) * Real.tan θ =
      -Real.cos (Real.pi / 2 - θ) * (Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, inv_div]
    field_simp [hcos_ne]
    ring
  rw [zolotarevV1_of_ne_pi_div_two hθ.2.ne, h1, h2]

/-- Continuity of `zolotarevV1` on $(-\pi / 2, \pi / 2]$. -/
theorem continuousOn_zolotarevV1 :
    ContinuousOn zolotarevV1 (Ioc (-Real.pi / 2) (Real.pi / 2)) := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · rw [continuousWithinAt_Ioc_iff_Iic (by linarith [Real.pi_pos] : -Real.pi / 2 < Real.pi / 2),
      ← continuousWithinAt_Iio_iff_Iic]
    exact tendsto_zolotarevV1_nhdsLT_pi_div_two
  · exact (hasDerivAt_zolotarevV1 ⟨hθ.1, hlt⟩).continuousAt.continuousWithinAt

/-- Strict antitonicity of `zolotarevV1` on $(-\pi / 2, \pi / 2]$. -/
theorem strictAntiOn_zolotarevV1 :
    StrictAntiOn zolotarevV1 (Ioc (-Real.pi / 2) (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) continuousOn_zolotarevV1 ?_
  intro θ hθ
  rw [interior_Ioc] at hθ
  rw [(hasDerivAt_zolotarevV1 hθ).deriv]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hsub : 0 < Real.pi / 2 - θ := sub_pos.mpr hθ.2
  have hnum : -((Real.cos θ - (Real.pi / 2 - θ) * Real.sin θ) ^ 2 +
      (Real.pi / 2 - θ) ^ 2 * Real.cos θ ^ 2) < 0 := by
    have hsq : 0 < (Real.pi / 2 - θ) ^ 2 * Real.cos θ ^ 2 := by positivity
    linarith [sq_nonneg (Real.cos θ - (Real.pi / 2 - θ) * Real.sin θ)]
  exact mul_neg_of_pos_of_neg (zolotarevV1_pos ⟨hθ.1, hθ.2.le⟩)
    (div_neg_of_neg_of_pos hnum (by positivity))

/-- Minimum bound `zolotarevV1 (π / 2) ≤ zolotarevV1 θ` for $\theta \in (-\pi / 2, \pi / 2]$. -/
theorem zolotarevV1_pi_div_two_le {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi / 2) (Real.pi / 2)) :
    zolotarevV1 (Real.pi / 2) ≤ zolotarevV1 θ :=
  strictAntiOn_zolotarevV1.antitoneOn hθ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2

/-- Divergence of `zolotarevV1` to $+\infty$ as $\theta \to (-\pi / 2)^+$. -/
theorem tendsto_zolotarevV1_atTop_nhdsGT :
    Tendsto zolotarevV1 (𝓝[>] (-Real.pi / 2)) atTop := by
  have hcos_gt : Tendsto Real.cos (𝓝[>] (-Real.pi / 2)) (𝓝[>] 0) := by
    simpa [neg_div] using Real.tendsto_cos_neg_pi_div_two
  have hnum : Tendsto (fun θ : ℝ ↦ 1 - (2 / Real.pi) * θ) (𝓝[>] (-Real.pi / 2)) (𝓝 2) := by
    have hcont : Continuous fun θ : ℝ ↦ 1 - (2 / Real.pi) * θ :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hlim : 1 - (2 / Real.pi) * (-Real.pi / 2) = 2 := by field_simp [Real.pi_ne_zero]; ring
    simpa only [hlim] using (hcont.tendsto (-Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun θ : ℝ ↦ (1 - (2 / Real.pi) * θ) / Real.cos θ)
      (𝓝[>] (-Real.pi / 2)) atTop := by
    simpa [div_eq_inv_mul] using hcos_gt.inv_tendsto_nhdsGT_zero.atTop_mul_pos two_pos hnum
  refine tendsto_atTop_mono' _ ?_ hquot
  filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : -Real.pi / 2 < 0)] with θ hθ
  have hlt_pi : θ < Real.pi / 2 := by linarith [hθ.2, Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt_pi⟩
  have hsin_nonpos : Real.sin θ ≤ 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ.2) (by linarith [hθ.1])
    linarith [Real.sin_neg θ]
  have htan_nonpos : Real.tan θ ≤ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonpos_of_nonpos_of_nonneg hsin_nonpos hcos_pos.le
  rw [zolotarevV1_of_ne_pi_div_two hlt_pi.ne]
  refine le_mul_of_one_le_right (div_nonneg ?_ hcos_pos.le)
    (Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith) htan_nonpos))
  rw [one_sub_two_div_pi_mul_eq]
  exact mul_nonneg (by positivity) (by linarith)

end Papers.arxiv_2604_17732

end
