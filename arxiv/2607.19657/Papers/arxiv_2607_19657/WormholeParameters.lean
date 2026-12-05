module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bosquez, Erick Pastén, Mauricio
   Cataldo, Norman Cruz, "On the geometrical and dynamical distinction between Unimodular and
   General Relativistic wormholes", arXiv:2607.19657 (v2), https://arxiv.org/abs/2607.19657.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Barotropic Wormhole Parameters, Energy Conditions, and Open-Chart Smoothness Helpers

Section 2 of `arXiv:2607.19657v2` introduces the barotropic Morris--Thorne wormhole parameters
`(α, β)` with equation of state `p_r = α ρ`, `p_t = β p_r`, shape exponent
`ξ(α, β) = 2(α + 1) / (1 + α(2β - 1))`, throat constant `C = r₀^{-ξ}`, flaring-out
criterion `ξ < 0`, and its three-region partition in the `(α, β)` plane, proving universal
violation of the null and weak energy conditions.

This module also provides reusable `Opens (EuclideanSpace ℝ (Fin d))` smoothness, differential,
and manifold Lie-bracket helpers used across the 4D spacetime and 2D spatial slice files.
-/

public section

open Bundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2607_19657

/-! ### 1. Barotropic Parameters, Shape Function, and Equation of State -/

/-- Shape-function exponent `ξ(α, β) = 2(α + 1) / (1 + α(2β - 1))` (`main.tex` Eq. `(2)`). -/
def xi (α β : ℝ) : ℝ := 2 * (α + 1) / (1 + α * (2 * β - 1))

theorem xi_def (α β : ℝ) : xi α β = 2 * (α + 1) / (1 + α * (2 * β - 1)) := by rfl

/-- Integration constant `C = r₀^{-2(α + 1) / (1 + α(2β - 1))}` fixing the throat at `r = r₀`
(`main.tex` Eq. `(7)`). -/
def throatConst (r₀ α β : ℝ) : ℝ := r₀ ^ (-2 * (α + 1) / (1 + α * (2 * β - 1)))

theorem throatConst_def (r₀ α β : ℝ) :
    throatConst r₀ α β = r₀ ^ (-2 * (α + 1) / (1 + α * (2 * β - 1))) := by rfl

theorem throatConst_eq_rpow_neg_xi (r₀ α β : ℝ) :
    throatConst r₀ α β = r₀ ^ (-xi α β) := by
  simp only [throatConst_def, xi_def]
  ring_nf

/-- Shape function `b(r) = r * (r / r₀)^ξ` (`main.tex` Eq. `(2)`). -/
def shapeFun (r₀ ξ r : ℝ) : ℝ := r * (r / r₀) ^ ξ

theorem shapeFun_def (r₀ ξ r : ℝ) : shapeFun r₀ ξ r = r * (r / r₀) ^ ξ := by rfl

/-- Radial metric factor `f(r) = 1 - b(r)/r = 1 - (r / r₀)^ξ` (`main.tex` Eq. `(1)`). -/
def radialMetricFactor (r₀ ξ r : ℝ) : ℝ := 1 - (r / r₀) ^ ξ

theorem radialMetricFactor_def (r₀ ξ r : ℝ) :
    radialMetricFactor r₀ ξ r = 1 - (r / r₀) ^ ξ := by rfl

theorem shapeFun_div_self (r₀ ξ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    shapeFun r₀ ξ r / r = (r / r₀) ^ ξ := by
  rw [shapeFun_def, mul_div_cancel_left₀ _ hr]

theorem one_sub_shapeFun_div (r₀ ξ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    1 - shapeFun r₀ ξ r / r = radialMetricFactor r₀ ξ r := by
  rw [shapeFun_div_self r₀ ξ hr, radialMetricFactor_def]

/-- Energy density `ρ(r)` from `κ ρ(r) = 2 C r^{-4α(β - 1)/(1 + (2β - 1)α)} / (1 + α(2β - 1))`
(`main.tex` Eq. `(4)`). -/
def rho (κ r₀ α β r : ℝ) : ℝ :=
  2 * throatConst r₀ α β * r ^ (-4 * α * (β - 1) / (1 + (2 * β - 1) * α)) /
    (κ * (1 + α * (2 * β - 1)))

/-- Radial pressure `p_r(r) = α ρ(r)` (`main.tex` Eqs. `(3), (5)`). -/
def pr (κ r₀ α β r : ℝ) : ℝ := α * rho κ r₀ α β r

/-- Tangential pressure `p_t(r) = β p_r(r) = α β ρ(r)` (`main.tex` Eqs. `(3), (6)`). -/
def pt (κ r₀ α β r : ℝ) : ℝ := α * β * rho κ r₀ α β r

theorem rho_def (κ r₀ α β r : ℝ) :
    rho κ r₀ α β r =
      2 * throatConst r₀ α β * r ^ (-4 * α * (β - 1) / (1 + (2 * β - 1) * α)) /
        (κ * (1 + α * (2 * β - 1))) := by rfl

@[simp] theorem pr_def (κ r₀ α β r : ℝ) : pr κ r₀ α β r = α * rho κ r₀ α β r := by rfl

@[simp] theorem pt_def (κ r₀ α β r : ℝ) : pt κ r₀ α β r = α * β * rho κ r₀ α β r := by rfl

theorem pt_eq_beta_mul_pr (κ r₀ α β r : ℝ) :
    pt κ r₀ α β r = β * pr κ r₀ α β r := by
  simp only [pt_def, pr_def]; ring

/-! ### 2. Flaring-Out Criterion, Three-Region Partition, and Compact EoS Form -/

/-- Flaring-out condition `(α + 1) / (1 + α(2β - 1)) < 0` (`main.tex` Eq. `(8)`). -/
def FlaringOutInequality (α β : ℝ) : Prop :=
  (α + 1) / (1 + α * (2 * β - 1)) < 0

theorem flaringOutInequality_def (α β : ℝ) :
    FlaringOutInequality α β ↔ (α + 1) / (1 + α * (2 * β - 1)) < 0 := Iff.rfl

/-- Explicit three-region partition of `(α, β)` satisfying flaring-out (`main.tex` Eqs. `(9)-(11)`):
1. `α < -1 ∧ β < (α - 1)/(2α)`,
2. `-1 < α < 0 ∧ (α - 1)/(2α) < β`,
3. `0 < α ∧ β < (α - 1)/(2α)`. -/
def FlaringOutRegions (α β : ℝ) : Prop :=
  (α < -1 ∧ β < (α - 1) / (2 * α)) ∨
    (-1 < α ∧ α < 0 ∧ (α - 1) / (2 * α) < β) ∨
    (0 < α ∧ β < (α - 1) / (2 * α))

theorem flaringOutRegions_def (α β : ℝ) :
    FlaringOutRegions α β ↔
      (α < -1 ∧ β < (α - 1) / (2 * α)) ∨
        (-1 < α ∧ α < 0 ∧ (α - 1) / (2 * α) < β) ∨
        (0 < α ∧ β < (α - 1) / (2 * α)) := Iff.rfl

theorem flaringOutInequality_iff_xi_neg (α β : ℝ) :
    FlaringOutInequality α β ↔ xi α β < 0 := by
  rw [flaringOutInequality_def, xi_def]
  have h : 2 * (α + 1) / (1 + α * (2 * β - 1)) = 2 * ((α + 1) / (1 + α * (2 * β - 1))) := by
    ring
  rw [h]
  exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩

theorem FlaringOutInequality.xi_neg {α β : ℝ} (h : FlaringOutInequality α β) : xi α β < 0 :=
  (flaringOutInequality_iff_xi_neg α β).1 h

theorem FlaringOutInequality.alpha_add_one_ne_zero {α β : ℝ} (h : FlaringOutInequality α β) :
    α + 1 ≠ 0 := by
  intro ha
  rw [flaringOutInequality_def, ha, zero_div] at h
  exact lt_irrefl 0 h

theorem FlaringOutInequality.denom_ne_zero {α β : ℝ} (h : FlaringOutInequality α β) :
    1 + α * (2 * β - 1) ≠ 0 := by
  intro hd
  rw [flaringOutInequality_def, hd, div_zero] at h
  exact lt_irrefl 0 h

theorem FlaringOutInequality.alpha_ne_zero {α β : ℝ} (h : FlaringOutInequality α β) :
    α ≠ 0 := by
  intro ha
  rw [flaringOutInequality_def, ha] at h
  norm_num at h

theorem FlaringOutInequality.alpha_ne_neg_one {α β : ℝ} (h : FlaringOutInequality α β) :
    α ≠ -1 := fun ha ↦ h.alpha_add_one_ne_zero (by linarith)

theorem denom_ne_zero_of_xi_ne_zero {α β : ℝ} (h : xi α β ≠ 0) : 1 + α * (2 * β - 1) ≠ 0 := by
  intro hd
  apply h
  rw [xi_def, hd, div_zero]

theorem alpha_add_one_ne_zero_of_xi_ne_zero {α β : ℝ} (h : xi α β ≠ 0) : α + 1 ≠ 0 := by
  intro ha
  apply h
  rw [xi_def, ha, mul_zero, zero_div]

theorem flaringOutInequality_iff_regions (α β : ℝ) :
    FlaringOutInequality α β ↔ FlaringOutRegions α β := by
  rw [flaringOutInequality_def, flaringOutRegions_def]
  constructor
  · intro h
    have ha0 : α ≠ 0 := fun ha ↦ by rw [ha] at h; norm_num at h
    have hmul := div_neg_iff.mp h
    rcases hmul with ⟨ha_pos, hd_neg⟩ | ⟨ha_neg, hd_pos⟩
    · rcases lt_or_gt_of_ne ha0 with hneg | hpos
      · refine Or.inr (Or.inl ⟨by linarith, hneg, ?_⟩)
        exact (div_lt_iff_of_neg (by linarith : 2 * α < 0)).2 (by nlinarith)
      · refine Or.inr (Or.inr ⟨hpos, ?_⟩)
        exact (lt_div_iff₀ (by linarith : 0 < 2 * α)).2 (by nlinarith)
    · refine Or.inl ⟨by linarith, ?_⟩
      exact (lt_div_iff_of_neg (by linarith : 2 * α < 0)).2 (by nlinarith)
  · rintro (⟨h1, hb⟩ | ⟨h1, h2, hb⟩ | ⟨h1, hb⟩)
    · have h2a : 2 * α < 0 := by linarith
      have hd : 1 + α * (2 * β - 1) > 0 := by
        have := (lt_div_iff_of_neg h2a).1 hb
        nlinarith
      exact div_neg_of_neg_of_pos (by linarith) hd
    · have h2a : 2 * α < 0 := by linarith
      have hd : 1 + α * (2 * β - 1) < 0 := by
        have := (div_lt_iff_of_neg h2a).1 hb
        nlinarith
      exact div_neg_of_pos_of_neg (by linarith) hd
    · have h2a : 2 * α > 0 := by linarith
      have hd : 1 + α * (2 * β - 1) < 0 := by
        have := (lt_div_iff₀ h2a).1 hb
        nlinarith
      exact div_neg_of_pos_of_neg (by linarith) hd

theorem xi_sub_two_eq {α β : ℝ} (hd : 1 + α * (2 * β - 1) ≠ 0) :
    xi α β - 2 = -4 * α * (β - 1) / (1 + (2 * β - 1) * α) := by
  have hd' : 1 + (2 * β - 1) * α ≠ 0 := by
    intro h0; exact hd (by linarith)
  rw [xi_def]
  field_simp
  ring

theorem kappa_mul_rho_eq_compact {κ r₀ α β r : ℝ} (hκ : κ ≠ 0) (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    κ * rho κ r₀ α β r = (xi α β / (α + 1)) * r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by
  rw [rho_def, throatConst_eq_rpow_neg_xi, xi_sub_two_eq hd, xi_def]
  field_simp

theorem rho_eq_compact {κ r₀ α β r : ℝ} (hκ : κ ≠ 0) (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    rho κ r₀ α β r = (xi α β / (κ * (α + 1))) * r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by
  have h := congrArg (· / κ)
    (kappa_mul_rho_eq_compact (κ := κ) (r₀ := r₀) (α := α) (β := β) (r := r) hκ ha hd hr₀ hr)
  have h1 : κ * rho κ r₀ α β r / κ = rho κ r₀ α β r := by field_simp
  rw [h1] at h
  rw [h]
  field_simp

theorem pr_eq_compact {κ r₀ α β r : ℝ} (hκ : κ ≠ 0) (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    pr κ r₀ α β r = (α * xi α β / (κ * (α + 1))) * r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by
  rw [pr_def, rho_eq_compact hκ ha hd hr₀ hr]; ring

theorem pt_eq_compact {κ r₀ α β r : ℝ} (hκ : κ ≠ 0) (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    pt κ r₀ α β r = (α * β * xi α β / (κ * (α + 1))) * r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by
  rw [pt_def, rho_eq_compact hκ ha hd hr₀ hr]; ring

theorem rho_add_pr_eq_compact {κ r₀ α β r : ℝ} (hκ : κ ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    rho κ r₀ α β r + pr κ r₀ α β r = (xi α β / κ) * r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by
  by_cases ha : α + 1 = 0
  · have hα : α = -1 := by linarith
    subst hα
    simp only [pr_def, xi_def, neg_add_cancel, mul_zero, zero_div, zero_mul]
    ring
  · rw [pr_def, rho_eq_compact hκ ha hd hr₀ hr]
    field_simp
    ring

theorem rho_add_pt_eq_compact {κ r₀ α β r : ℝ} (hκ : κ ≠ 0) (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    rho κ r₀ α β r + pt κ r₀ α β r =
      ((1 + α * β) * xi α β / (κ * (α + 1))) * r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by
  rw [pt_def, rho_eq_compact hκ ha hd hr₀ hr]
  field_simp

theorem nec_radial_violated {κ r₀ α β r : ℝ} (hfl : FlaringOutInequality α β)
    (hκ : 0 < κ) (hr₀ : 0 < r₀) (hr : 0 < r) :
    rho κ r₀ α β r + pr κ r₀ α β r < 0 := by
  rw [rho_add_pr_eq_compact hκ.ne' hfl.denom_ne_zero hr₀ hr]
  have hxi : xi α β < 0 := hfl.xi_neg
  have hpow1 : 0 < r₀ ^ (-xi α β) := Real.rpow_pos_of_pos hr₀ _
  have hpow2 : 0 < r ^ (xi α β - 2) := Real.rpow_pos_of_pos hr _
  have hcoeff : xi α β / κ < 0 := div_neg_of_neg_of_pos hxi hκ
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoeff hpow1) hpow2

theorem rho_neg_of_gt_neg_one {κ r₀ α β r : ℝ} (hfl : FlaringOutInequality α β)
    (ha : -1 < α) (hκ : 0 < κ) (hr₀ : 0 < r₀) (hr : 0 < r) :
    rho κ r₀ α β r < 0 := by
  rw [rho_eq_compact hκ.ne' hfl.alpha_add_one_ne_zero hfl.denom_ne_zero hr₀ hr]
  have hxi : xi α β < 0 := hfl.xi_neg
  have hpow1 : 0 < r₀ ^ (-xi α β) := Real.rpow_pos_of_pos hr₀ _
  have hpow2 : 0 < r ^ (xi α β - 2) := Real.rpow_pos_of_pos hr _
  have hden : 0 < κ * (α + 1) := mul_pos hκ (by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hxi hden) hpow1) hpow2

theorem rho_pos_of_lt_neg_one {κ r₀ α β r : ℝ} (hfl : FlaringOutInequality α β)
    (ha : α < -1) (hκ : 0 < κ) (hr₀ : 0 < r₀) (hr : 0 < r) :
    0 < rho κ r₀ α β r := by
  rw [rho_eq_compact hκ.ne' hfl.alpha_add_one_ne_zero hfl.denom_ne_zero hr₀ hr]
  have hxi : xi α β < 0 := hfl.xi_neg
  have hpow1 : 0 < r₀ ^ (-xi α β) := Real.rpow_pos_of_pos hr₀ _
  have hpow2 : 0 < r ^ (xi α β - 2) := Real.rpow_pos_of_pos hr _
  have hden : κ * (α + 1) < 0 := mul_neg_of_pos_of_neg hκ (by linarith)
  exact mul_pos (mul_pos (div_pos_of_neg_of_neg hxi hden) hpow1) hpow2

theorem wec_violated {κ r₀ α β r : ℝ} (hfl : FlaringOutInequality α β)
    (hκ : 0 < κ) (hr₀ : 0 < r₀) (hr : 0 < r) :
    ¬ (0 ≤ rho κ r₀ α β r ∧ 0 ≤ rho κ r₀ α β r + pr κ r₀ α β r) := fun h ↦
  not_lt_of_ge h.2 (nec_radial_violated hfl hκ hr₀ hr)

/-! ### 3. Radial Derivatives of Metric and Matter Functions -/

theorem hasDerivAt_radialMetricFactor {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (radialMetricFactor r₀ ξ) (-ξ * (r / r₀) ^ ξ / r) r := by
  have hquot : HasDerivAt (fun s : ℝ ↦ s / r₀) (1 / r₀) r :=
    (hasDerivAt_id r).div_const r₀
  have hrdiv : r / r₀ ≠ 0 := div_ne_zero hr.ne' hr₀.ne'
  have hpow := hquot.rpow_const (p := ξ) (Or.inl hrdiv)
  have hsub := (hasDerivAt_const r (1 : ℝ)).sub hpow
  have hdef : radialMetricFactor r₀ ξ = fun s ↦ 1 - (s / r₀) ^ ξ := by
    funext s; exact radialMetricFactor_def r₀ ξ s
  rw [hdef]
  have hsub' : HasDerivAt (fun s : ℝ ↦ 1 - (s / r₀) ^ ξ)
      (0 - 1 / r₀ * ξ * (r / r₀) ^ (ξ - 1)) r := hsub
  convert hsub' using 1
  rw [Real.rpow_sub_one hrdiv]
  field_simp [hr.ne', hr₀.ne']
  ring

theorem hasDerivAt_shapeFun {r₀ ξ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (shapeFun r₀ ξ) ((ξ + 1) * (r / r₀) ^ ξ) r := by
  have hquot : HasDerivAt (fun s : ℝ ↦ s / r₀) (1 / r₀) r :=
    (hasDerivAt_id r).div_const r₀
  have hrdiv : r / r₀ ≠ 0 := div_ne_zero hr.ne' hr₀.ne'
  have hpow := hquot.rpow_const (p := ξ) (Or.inl hrdiv)
  have hmul := (hasDerivAt_id r).mul hpow
  have hdef : shapeFun r₀ ξ = fun s ↦ s * (s / r₀) ^ ξ := by
    funext s; exact shapeFun_def r₀ ξ s
  rw [hdef]
  have hmul' : HasDerivAt (fun s : ℝ ↦ s * (s / r₀) ^ ξ)
      (1 * (r / r₀) ^ ξ + r * (1 / r₀ * ξ * (r / r₀) ^ (ξ - 1))) r := hmul
  convert hmul' using 1
  rw [Real.rpow_sub_one hrdiv]
  field_simp [hr.ne', hr₀.ne']
  ring

theorem hasDerivAt_rho {κ r₀ α β r : ℝ} (hfl : FlaringOutInequality α β)
    (hκ : κ ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (rho κ r₀ α β) ((xi α β - 2) * rho κ r₀ α β r / r) r := by
  let c : ℝ := xi α β / (κ * (α + 1)) * r₀ ^ (-xi α β)
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (xi α β - 2)) ((xi α β - 2) * r ^ (xi α β - 3)) r := by
    have h1 := Real.hasDerivAt_rpow_const (p := xi α β - 2) (Or.inl hr.ne')
    have h2 : xi α β - 2 - 1 = xi α β - 3 := by ring
    rwa [h2] at h1
  have hc := hpow.const_mul c
  have hr_eq : ∀ s, 0 < s → rho κ r₀ α β s = c * s ^ (xi α β - 2) := fun s hs ↦
    rho_eq_compact hκ hfl.alpha_add_one_ne_zero hfl.denom_ne_zero hr₀ hs
  have hevent : rho κ r₀ α β =ᶠ[𝓝 r] fun s ↦ c * s ^ (xi α β - 2) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact hr_eq s hs
  have hder := hc.congr_of_eventuallyEq hevent
  have heq : c * ((xi α β - 2) * r ^ (xi α β - 3)) = (xi α β - 2) * rho κ r₀ α β r / r := by
    rw [rho_eq_compact hκ hfl.alpha_add_one_ne_zero hfl.denom_ne_zero hr₀ hr]
    have hp : r ^ (xi α β - 3) = r ^ (xi α β - 2) / r := by
      have : xi α β - 3 = (xi α β - 2) - 1 := by ring
      rw [this, Real.rpow_sub_one hr.ne', div_eq_mul_inv]
    rw [hp]
    simp only [c]
    ring
  rwa [heq] at hder

/-! ### 4. Open-Chart Helpers on `Opens (EuclideanSpace ℝ (Fin d))` -/

section OpenEuclidean

variable {d : ℕ}

/-- Restrict an ambient vector field `V` to an open subset `U` of `EuclideanSpace ℝ (Fin d)`. -/
def openChartVecField (U : Opens (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
  fun x ↦ V x.1

@[simp] theorem openChartVecField_apply (U : Opens (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : U) :
    openChartVecField U V x = V x.1 := by rfl

theorem contMDiffAt_openChartScalar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} {n : ℕ∞ω} {x : U}
    (hf : ContDiffAt ℝ n f x.1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) n (fun y : U ↦ f y.1) x :=
  (contMDiffAt_iff_contDiffAt.mpr hf).comp x
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (U := U)).contMDiffAt

theorem contMDiff_openChartScalar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} {n : ℕ∞ω}
    (hf : ∀ x ∈ U, ContDiffAt ℝ n f x) :
    CMDiff n (fun y : U ↦ f y.1) := fun x ↦
  contMDiffAt_openChartScalar (hf x.1 x.2)

theorem contMDiffAt_openChartVecField {U : Opens (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {n : ℕ∞ω} {x : U}
    (hV : ContDiffAt ℝ n V x.1) :
    CMDiffAt n (T% (openChartVecField U V)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [contMDiffAt_section_iff]
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (fun y : U ↦ V y.1) x :=
    contMDiffAt_openChartScalar hV
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E _ x),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ, E)) x]
    with y hyU hsymm
  let eU := trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x
  have hU1 : (eU ⟨y, openChartVecField U V y⟩).2 =
      eU.continuousLinearMapAt ℝ y (openChartVecField U V y) :=
    (eU.continuousLinearMapAt_apply_of_mem (R := ℝ) hyU _).symm
  have hMeq : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x.1).symmL ℝ y.1 (V y.1) =
      V y.1 := by
    simp [trivializationAt]
    rfl
  have hstep : eU.symmL ℝ y (V y.1) = openChartVecField U V y := by
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y).injective
    rw [hsymm, hMeq, tangentSpaceOpenEquiv_apply, openChartVecField_apply]
  rw [hU1, ← hstep, eU.continuousLinearMapAt_symmL hyU]

theorem contMDiff_openChartVecField {U : Opens (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {n : ℕ∞ω}
    (hV : ∀ x ∈ U, ContDiffAt ℝ n V x) :
    CMDiff n (T% (openChartVecField U V)) := fun x ↦
  contMDiffAt_openChartVecField (hV x.1 x.2)

theorem mvfderiv_openChartScalar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} {x : U}
    (hf : DifferentiableAt ℝ f x.1) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y : U ↦ f y.1) x v = fderiv ℝ f x.1 v := by
  have hfM : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) f x.1 :=
    mdifferentiableAt_iff_differentiableAt.mpr hf
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) (f ∘ Subtype.val) x v = _
  rw [mfderiv_comp_apply x hfM (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) v,
    mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply,
    mfderiv_eq_fderiv]
  rfl

theorem mlieBracket_openChart_eq {U : Opens (EuclideanSpace ℝ (Fin d))}
    {V W : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y} {x : U}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) V W x : EuclideanSpace ℝ (Fin d)) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y : U ↦ (W y : EuclideanSpace ℝ (Fin d))) x
          (V x) -
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y : U ↦ (V y : EuclideanSpace ℝ (Fin d))) x
          (W x) := by
  have hsub : CMDiffAt (minSmoothness ℝ 2) (Subtype.val : U → EuclideanSpace ℝ (Fin d)) x :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (U := U) (n := ∞)).of_le
      (by simp) |>.contMDiffAt
  have hcomm := mvfderiv_mlieBracket (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (M := U)
    (F := EuclideanSpace ℝ (Fin d)) (f := Subtype.val) (V := V) (W := W) (x := x)
    hsub le_rfl hV hW
  have h1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (Subtype.val : U → EuclideanSpace ℝ (Fin d))
      x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) V W x) =
      (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) V W x : EuclideanSpace ℝ (Fin d)) :=
    mvfderiv_subtype_val_apply x _
  have hWfun : (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (Subtype.val : U → EuclideanSpace ℝ (Fin d)) y (W y)) =
      fun y : U ↦ (W y : EuclideanSpace ℝ (Fin d)) :=
    funext fun y ↦ mvfderiv_subtype_val_apply y (W y)
  have hVfun : (fun y : U ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (Subtype.val : U → EuclideanSpace ℝ (Fin d)) y (V y)) =
      fun y : U ↦ (V y : EuclideanSpace ℝ (Fin d)) :=
    funext fun y ↦ mvfderiv_subtype_val_apply y (V y)
  rw [h1, hWfun, hVfun] at hcomm
  exact hcomm

theorem mlieBracket_openChartVecField {U : Opens (EuclideanSpace ℝ (Fin d))}
    {V W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : U}
    (hV : ContDiffAt ℝ 1 V x.1) (hW : ContDiffAt ℝ 1 W x.1) :
    (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (openChartVecField U V) (openChartVecField U W) x : EuclideanSpace ℝ (Fin d)) =
      fderiv ℝ W x.1 (V x.1) - fderiv ℝ V x.1 (W x.1) := by
  have hV' : MDiffAt (T% (openChartVecField U V)) x :=
    (contMDiffAt_openChartVecField hV).mdifferentiableAt one_ne_zero
  have hW' : MDiffAt (T% (openChartVecField U W)) x :=
    (contMDiffAt_openChartVecField hW).mdifferentiableAt one_ne_zero
  have hWfun : (fun y : U ↦
      ((openChartVecField U W y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) :
        EuclideanSpace ℝ (Fin d))) = fun y : U ↦ W y.1 := rfl
  have hVfun : (fun y : U ↦
      ((openChartVecField U V y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) :
        EuclideanSpace ℝ (Fin d))) = fun y : U ↦ V y.1 := rfl
  rw [mlieBracket_openChart_eq hV' hW', hWfun, hVfun,
    mvfderiv_openChartScalar (hW.differentiableAt one_ne_zero),
    mvfderiv_openChartScalar (hV.differentiableAt one_ne_zero)]
  rfl

end OpenEuclidean

end Papers.arxiv_2607_19657
