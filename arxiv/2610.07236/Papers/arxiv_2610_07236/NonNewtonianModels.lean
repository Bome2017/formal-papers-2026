module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07236.DissipationPotential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Newtonian Fluid Constitutive Potentials: Herschel--Bulkley and Hibler VP

Formalization of Sections 4.2 and 4.3 (`L579-711`) of arXiv:2610.07236v1 under standard Lean
axioms:
1. Regularized Herschel--Bulkley model (`subsec:hb`, `eq:hb_potential`, `eq:hb_effective_visc`):
   continuity at $\beta_0$, $C^1$ regularity with derivative $4\eta(\beta)\beta$, convexity, and
   shear-thinning ($n < 1$) vs. shear-thickening ($n \ge 1$) viscosity monotonicity.
2. Hibler viscous--plastic sea-ice model (`subsec:vp`, `eq:vp_potential`, `eq:pressure_vp`):
   pressure law, $C^\infty$ smoothness, vanishing origin gradient, viscosity identities, joint
   convexity, $\beta$-evenness/monotonicity, linear growth (`L278`), bounded derivatives, and
   non-degenerate instantiation of Theorem 2.2 (`thm:properties_j`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07236

open Elasticity Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### 1. Regularized Herschel--Bulkley Model (`subsec:hb`) -/

/-- Continuity constant matching the quadratic core and power-law tail of the regularized
Herschel--Bulkley potential at $\beta = \beta_0$ (`eq:hb_potential`). -/
def hbContinuityConst (τ₀ k n β₀ η₀ : ℝ) : ℝ :=
  2 * η₀ * β₀ ^ 2 - (4 * τ₀ * β₀ + 4 * k / (n + 1) * β₀ ^ (n + 1))

theorem hbContinuityConst_def (τ₀ k n β₀ η₀ : ℝ) :
    hbContinuityConst τ₀ k n β₀ η₀ =
      2 * η₀ * β₀ ^ 2 - (4 * τ₀ * β₀ + 4 * k / (n + 1) * β₀ ^ (n + 1)) := by rfl

/-- Regularized Herschel--Bulkley local dissipation potential (`eq:hb_potential`). -/
def hbPotential (τ₀ k n β₀ η₀ β : ℝ) : ℝ :=
  if β ≤ β₀ then 2 * η₀ * β ^ 2
  else 4 * τ₀ * β + 4 * k / (n + 1) * β ^ (n + 1) + hbContinuityConst τ₀ k n β₀ η₀

theorem hbPotential_def (τ₀ k n β₀ η₀ β : ℝ) :
    hbPotential τ₀ k n β₀ η₀ β = if β ≤ β₀ then 2 * η₀ * β ^ 2
      else 4 * τ₀ * β + 4 * k / (n + 1) * β ^ (n + 1) + hbContinuityConst τ₀ k n β₀ η₀ := by rfl

/-- Effective shear viscosity of the regularized Herschel--Bulkley model
(`eq:hb_effective_visc`). -/
def hbEffectiveVisc (τ₀ k n β₀ η₀ β : ℝ) : ℝ :=
  if β ≤ β₀ then η₀ else τ₀ / β + k * β ^ (n - 1)

theorem hbEffectiveVisc_def (τ₀ k n β₀ η₀ β : ℝ) :
    hbEffectiveVisc τ₀ k n β₀ η₀ β = if β ≤ β₀ then η₀ else τ₀ / β + k * β ^ (n - 1) := by rfl

theorem hbPotential_zero {τ₀ k n β₀ η₀ : ℝ} (hβ₀ : 0 ≤ β₀) :
    hbPotential τ₀ k n β₀ η₀ 0 = 0 := by
  rw [hbPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ₀ h]; ring

theorem hbPotential_tail_at_reg (τ₀ k n β₀ η₀ : ℝ) :
    4 * τ₀ * β₀ + 4 * k / (n + 1) * β₀ ^ (n + 1) + hbContinuityConst τ₀ k n β₀ η₀ =
      2 * η₀ * β₀ ^ 2 := by
  rw [hbContinuityConst_def]; ring

theorem continuous_hbPotential {τ₀ k n β₀ η₀ : ℝ} (hβ₀ : 0 < β₀) :
    Continuous (hbPotential τ₀ k n β₀ η₀) := by
  rw [show hbPotential τ₀ k n β₀ η₀ = fun β ↦ if β ≤ β₀ then 2 * η₀ * β ^ 2
      else 4 * τ₀ * β + 4 * k / (n + 1) * β ^ (n + 1) + hbContinuityConst τ₀ k n β₀ η₀ from
    funext (hbPotential_def τ₀ k n β₀ η₀)]
  refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_ fun β hβ ↦ ?_
  · refine ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul fun β hβ ↦
      (Real.continuousAt_rpow_const β (n + 1)
        (Or.inl (lt_of_lt_of_le hβ₀ hβ).ne')).continuousWithinAt)).add continuousOn_const
  · rw [hβ, hbPotential_tail_at_reg]

theorem continuous_hbEffectiveVisc {τ₀ k n β₀ η₀ : ℝ} (hβ₀ : 0 < β₀)
    (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) :
    Continuous (hbEffectiveVisc τ₀ k n β₀ η₀) := by
  rw [show hbEffectiveVisc τ₀ k n β₀ η₀ =
      fun β ↦ if β ≤ β₀ then η₀ else τ₀ / β + k * β ^ (n - 1) from
    funext (hbEffectiveVisc_def τ₀ k n β₀ η₀)]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ fun β hβ ↦ ?_
  · refine (continuousOn_const.div continuousOn_id fun β hβ ↦
      (lt_of_lt_of_le hβ₀ hβ).ne').add (continuousOn_const.mul fun β hβ ↦
      (Real.continuousAt_rpow_const β (n - 1)
        (Or.inl (lt_of_lt_of_le hβ₀ hβ).ne')).continuousWithinAt)
  · rw [hβ, hη₀]

private lemma hb_tail_deriv_mul {x : ℝ} (hx : 0 < x) (τ₀ k n : ℝ) :
    4 * (τ₀ / x + k * x ^ (n - 1)) * x = 4 * τ₀ + 4 * k * x ^ n := by
  have hr : x ^ (n - 1) * x = x ^ n := by
    conv_lhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; ring
  calc 4 * (τ₀ / x + k * x ^ (n - 1)) * x
      = 4 * (τ₀ / x * x) + 4 * k * (x ^ (n - 1) * x) := by ring
    _ = 4 * τ₀ + 4 * k * x ^ n := by rw [div_mul_cancel₀ _ hx.ne', hr]

theorem hasDerivAt_hbPotential {τ₀ k n β₀ η₀ : ℝ} (hβ₀ : 0 < β₀) (hn : n + 1 ≠ 0)
    (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) (β : ℝ) :
    HasDerivAt (hbPotential τ₀ k n β₀ η₀) (4 * hbEffectiveVisc τ₀ k n β₀ η₀ β * β) β := by
  have hquad (x : ℝ) : HasDerivAt (fun s : ℝ ↦ 2 * η₀ * s ^ 2) (4 * η₀ * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (2 * η₀)).congr_deriv (by simp; ring)
  have htail {x : ℝ} (hx : 0 < x) : HasDerivAt
      (fun s : ℝ ↦ 4 * τ₀ * s + 4 * k / (n + 1) * s ^ (n + 1) + hbContinuityConst τ₀ k n β₀ η₀)
      (4 * (τ₀ / x + k * x ^ (n - 1)) * x) x := by
    have hrpow := (Real.hasStrictDerivAt_rpow_const_of_ne hx.ne' (n + 1)).hasDerivAt
    refine ((((hasDerivAt_id x).const_mul (4 * τ₀)).add
      (hrpow.const_mul (4 * k / (n + 1)))).add_const _).congr_deriv ?_
    rw [hb_tail_deriv_mul hx τ₀ k n, show (n + 1) - 1 = n by ring, mul_one]; field_simp [hn]
  rcases lt_trichotomy β β₀ with hlt | heq | hgt
  · rw [hbEffectiveVisc_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (hquad β).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        dsimp only
        rw [hbPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hs).le h])
  · rw [heq, hbEffectiveVisc_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hL : HasDerivWithinAt (hbPotential τ₀ k n β₀ η₀) (4 * η₀ * β₀) (Set.Iic β₀) β₀ :=
      (hquad β₀).hasDerivWithinAt.congr
        (fun s hs ↦ by
          rw [hbPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h])
        (by rw [hbPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h])
    have hR : HasDerivWithinAt (hbPotential τ₀ k n β₀ η₀) (4 * η₀ * β₀) (Set.Ici β₀) β₀ := by
      refine ((show 4 * (τ₀ / β₀ + k * β₀ ^ (n - 1)) * β₀ = 4 * η₀ * β₀ by rw [hη₀]) ▸
          (htail hβ₀).hasDerivWithinAt).congr (fun s hs ↦ ?_)
        (by rw [hbPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          hbPotential_tail_at_reg])
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hlt
      · rw [hbPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          hbPotential_tail_at_reg]
      · rw [hbPotential_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU; exact hasDerivWithinAt_univ.mp hU
  · rw [hbEffectiveVisc_def, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
    exact (htail (hβ₀.trans hgt)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        dsimp only
        rw [hbPotential_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Set.mem_Ioi.mp hs).not_ge])

theorem contDiff_hbPotential {τ₀ k n β₀ η₀ : ℝ} (hβ₀ : 0 < β₀) (hn : n + 1 ≠ 0)
    (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) :
    ContDiff ℝ 1 (hbPotential τ₀ k n β₀ η₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun β ↦ (hasDerivAt_hbPotential hβ₀ hn hη₀ β).differentiableAt, ?_⟩
  rw [show deriv (hbPotential τ₀ k n β₀ η₀) = fun β ↦ 4 * hbEffectiveVisc τ₀ k n β₀ η₀ β * β from
    funext fun β ↦ (hasDerivAt_hbPotential hβ₀ hn hη₀ β).deriv]
  exact (continuous_const.mul (continuous_hbEffectiveVisc hβ₀ hη₀)).mul continuous_id

theorem contDiff_hbPotential_abs {τ₀ k n β₀ η₀ : ℝ} (hβ₀ : 0 < β₀) (hn : n + 1 ≠ 0)
    (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ hbPotential τ₀ k n β₀ η₀ |p.2|) := by
  have hd_abs (β : ℝ) : HasDerivAt (fun s : ℝ ↦ hbPotential τ₀ k n β₀ η₀ |s|)
      (4 * hbEffectiveVisc τ₀ k n β₀ η₀ |β| * β) β := by
    rcases lt_trichotomy β 0 with hneg | rfl | hpos
    · have h1 := (hasDerivAt_hbPotential hβ₀ hn hη₀ (-β)).comp β (hasDerivAt_neg β)
      rw [show 4 * hbEffectiveVisc τ₀ k n β₀ η₀ (-β) * -β * -1 =
          4 * hbEffectiveVisc τ₀ k n β₀ η₀ |β| * β by rw [abs_of_neg hneg]; ring] at h1
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun s hs ↦ by
        dsimp only [Function.comp_def]; rw [abs_of_neg (Set.mem_Iio.mp hs)])
    · rw [abs_zero, mul_zero]
      refine (by simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * η₀)) :
          HasDerivAt (fun s : ℝ ↦ 2 * η₀ * s ^ 2) 0 0).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hβ₀] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      rw [hbPotential_def, ite_eq_left_iff.mpr fun h ↦ absurd hs.le h, sq_abs]
    · rw [show |β| = β from abs_of_pos hpos]
      exact (hasDerivAt_hbPotential hβ₀ hn hη₀ β).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ by
          dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hs)])
  have h1d : ContDiff ℝ 1 (fun β : ℝ ↦ hbPotential τ₀ k n β₀ η₀ |β|) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun β ↦ (hd_abs β).differentiableAt, ?_⟩
    rw [show deriv (fun β : ℝ ↦ hbPotential τ₀ k n β₀ η₀ |β|) =
        fun β ↦ 4 * hbEffectiveVisc τ₀ k n β₀ η₀ |β| * β from funext fun β ↦ (hd_abs β).deriv]
    exact (continuous_const.mul ((continuous_hbEffectiveVisc hβ₀ hη₀).comp continuous_abs)).mul
      continuous_id
  exact h1d.comp contDiff_snd

theorem hbEffectiveVisc_nonneg {τ₀ k n β₀ η₀ : ℝ} (hτ : 0 ≤ τ₀) (hk : 0 ≤ k) (hβ₀ : 0 < β₀)
    (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) (β : ℝ) :
    0 ≤ hbEffectiveVisc τ₀ k n β₀ η₀ β := by
  rw [hbEffectiveVisc_def]; split_ifs with h
  · rw [hη₀]; positivity
  · have hpos : 0 < β := hβ₀.trans (not_le.mp h); positivity

theorem deriv_hbPotential_nonneg {τ₀ k n β₀ η₀ : ℝ} (hτ : 0 ≤ τ₀) (hk : 0 ≤ k) (hn : n + 1 ≠ 0)
    (hβ₀ : 0 < β₀) (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ deriv (hbPotential τ₀ k n β₀ η₀) β := by
  rw [(hasDerivAt_hbPotential hβ₀ hn hη₀ β).deriv]
  exact mul_nonneg (mul_nonneg (by positivity) (hbEffectiveVisc_nonneg hτ hk hβ₀ hη₀ β)) hβ

theorem monotoneOn_hbPotential {τ₀ k n β₀ η₀ : ℝ} (hτ : 0 ≤ τ₀) (hk : 0 ≤ k) (hn : n + 1 ≠ 0)
    (hβ₀ : 0 < β₀) (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) :
    MonotoneOn (hbPotential τ₀ k n β₀ η₀) (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_hbPotential hβ₀).continuousOn
    (fun β _ ↦ (hasDerivAt_hbPotential hβ₀ hn hη₀ β).differentiableAt.differentiableWithinAt)
    (fun _ hβ ↦ deriv_hbPotential_nonneg hτ hk hn hβ₀ hη₀ (interior_Ici.subset hβ).le)

theorem convexOn_hbPotential {τ₀ k n β₀ η₀ : ℝ} (hτ : 0 ≤ τ₀) (hk : 0 ≤ k) (hn : 0 < n)
    (hβ₀ : 0 < β₀) (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) :
    ConvexOn ℝ (Set.Ici 0) (hbPotential τ₀ k n β₀ η₀) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  have hη_nn : 0 ≤ η₀ := by rw [hη₀]; positivity
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (continuous_hbPotential hβ₀).continuousOn
    (fun β _ ↦ (hasDerivAt_hbPotential hβ₀ hn1 hη₀ β).differentiableAt.differentiableWithinAt) ?_
  intro β₁ hβ₁ β₂ hβ₂ hle
  rw [(hasDerivAt_hbPotential hβ₀ hn1 hη₀ β₁).deriv,
    (hasDerivAt_hbPotential hβ₀ hn1 hη₀ β₂).deriv]
  have h_eq (x : ℝ) : 4 * hbEffectiveVisc τ₀ k n β₀ η₀ x * x =
      if x ≤ β₀ then 4 * η₀ * x else 4 * τ₀ + 4 * k * x ^ n := by
    rw [hbEffectiveVisc_def]; split_ifs with h
    · ring
    · exact hb_tail_deriv_mul (hβ₀.trans (not_le.mp h)) τ₀ k n
  have h_at : 4 * η₀ * β₀ = 4 * τ₀ + 4 * k * β₀ ^ n := by
    rw [hη₀, hb_tail_deriv_mul hβ₀ τ₀ k n]
  rw [interior_Ici] at hβ₁ hβ₂; rw [h_eq β₁, h_eq β₂]
  split_ifs with h1 h2 h2
  · exact mul_le_mul_of_nonneg_left hle (by positivity)
  · have hrpow : β₀ ^ n ≤ β₂ ^ n := Real.rpow_le_rpow hβ₀.le (not_le.mp h2).le hn.le
    calc 4 * η₀ * β₁ ≤ 4 * η₀ * β₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * τ₀ + 4 * k * β₀ ^ n := h_at
      _ ≤ 4 * τ₀ + 4 * k * β₂ ^ n := by gcongr
  · linarith
  · have hrpow : β₁ ^ n ≤ β₂ ^ n := Real.rpow_le_rpow (Set.mem_Ioi.mp hβ₁).le hle hn.le
    gcongr

theorem convexOn_hbPotential_abs {τ₀ k n β₀ η₀ : ℝ} (hτ : 0 ≤ τ₀) (hk : 0 ≤ k) (hn : 0 < n)
    (hβ₀ : 0 < β₀) (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ hbPotential τ₀ k n β₀ η₀ |p.2|) := by
  have hmono := monotoneOn_hbPotential hτ hk (by linarith) hβ₀ hη₀
  have hconv := convexOn_hbPotential hτ hk hn hβ₀ hη₀
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  have htri : |a * p₁.2 + b * p₂.2| ≤ a * |p₁.2| + b * |p₂.2| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 := hmono (Set.mem_Ici.mpr (abs_nonneg _))
    (Set.mem_Ici.mpr (add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))))
    htri
  have h2 := hconv.2 (Set.mem_Ici.mpr (abs_nonneg p₁.2)) (Set.mem_Ici.mpr (abs_nonneg p₂.2))
    ha hb hab
  simpa only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] using h1.trans h2

/-- Shear-thinning regime (`L599`): for $n < 1$, $k > 0$, $\tau_0 \ge 0$, the regularized
Herschel--Bulkley effective viscosity is strictly decreasing on $[\beta_0, \infty)$. -/
theorem strictAntiOn_hbEffectiveVisc_shearThinning {τ₀ k n β₀ η₀ : ℝ} (hτ : 0 ≤ τ₀) (hk : 0 < k)
    (hn1 : n < 1) (hβ₀ : 0 < β₀) (hη₀ : η₀ = τ₀ / β₀ + k * β₀ ^ (n - 1)) :
    StrictAntiOn (hbEffectiveVisc τ₀ k n β₀ η₀) (Set.Ici β₀) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h_eq (x : ℝ) (hx : β₀ ≤ x) : hbEffectiveVisc τ₀ k n β₀ η₀ x = τ₀ / x + k * x ^ (n - 1) := by
    rw [hbEffectiveVisc_def]; split_ifs with h
    · rw [le_antisymm h hx, hη₀]
    · rfl
  rw [h_eq β₁ (Set.mem_Ici.mp hβ₁), h_eq β₂ (Set.mem_Ici.mp hβ₂)]
  have h1pos : 0 < β₁ := hβ₀.trans_le (Set.mem_Ici.mp hβ₁)
  have hdiv : τ₀ / β₂ ≤ τ₀ / β₁ := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp
    · exact (div_lt_div_of_pos_left hτ_pos h1pos hlt).le
  have hrpow : k * β₂ ^ (n - 1) < k * β₁ ^ (n - 1) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg h1pos hlt (by linarith)) hk
  linarith

/-- Shear-thickening regime (`L599`): for $n \ge 1$, $k \ge 0$, $\tau_0 = 0$, the regularized
Herschel--Bulkley effective viscosity is increasing on $[\beta_0, \infty)$. -/
theorem monotoneOn_hbEffectiveVisc_shearThickening {k n β₀ η₀ : ℝ} (hk : 0 ≤ k) (hn : 1 ≤ n)
    (hβ₀ : 0 < β₀) (hη₀ : η₀ = k * β₀ ^ (n - 1)) :
    MonotoneOn (hbEffectiveVisc 0 k n β₀ η₀) (Set.Ici β₀) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  have h_eq (x : ℝ) (hx : β₀ ≤ x) : hbEffectiveVisc 0 k n β₀ η₀ x = k * x ^ (n - 1) := by
    rw [hbEffectiveVisc_def]; split_ifs with h
    · rw [le_antisymm h hx, hη₀]
    · rw [zero_div, zero_add]
  rw [h_eq β₁ (Set.mem_Ici.mp hβ₁), h_eq β₂ (Set.mem_Ici.mp hβ₂)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hβ₀.trans_le (Set.mem_Ici.mp hβ₁)).le hle (by linarith)) hk

/-! ### 2. Hibler Viscous--Plastic Sea-Ice Model (`subsec:vp`) -/

/-- Sea-ice strength pressure law $p(A) := p^\ast H_0 \exp(-C(1 - A))$ (`eq:pressure_vp`). -/
def vpPressure (pStar H₀ C A : ℝ) : ℝ := pStar * H₀ * Real.exp (-C * (1 - A))

theorem vpPressure_def (pStar H₀ C : ℝ) :
    vpPressure pStar H₀ C = fun A ↦ pStar * H₀ * Real.exp (-C * (1 - A)) := by rfl

@[simp, grind =]
theorem vpPressure_apply (pStar H₀ C A : ℝ) :
    vpPressure pStar H₀ C A = pStar * H₀ * Real.exp (-C * (1 - A)) := by rfl

theorem vpPressure_nonneg {pStar H₀ : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H₀) (C A : ℝ) :
    0 ≤ vpPressure pStar H₀ C A := by rw [vpPressure_apply]; positivity

theorem vpPressure_pos {pStar H₀ : ℝ} (hp : 0 < pStar) (hH : 0 < H₀) (C A : ℝ) :
    0 < vpPressure pStar H₀ C A := by rw [vpPressure_apply]; positivity

theorem monotone_vpPressure {pStar H₀ C : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H₀) (hC : 0 ≤ C) :
    Monotone (vpPressure pStar H₀ C) := fun _ _ _ ↦ by
  rw [vpPressure_apply, vpPressure_apply]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg hp hH)

/-- Hibler regularized viscous--plastic sea-ice local potential (`eq:vp_potential`):
$j(\alpha, \beta, A) := p(A)\sqrt{4 e^{-2} \beta^2 + \alpha^2 + \Delta_{\min}^2}$. -/
def vpPotential (pStar H₀ C e Δmin : ℝ) (α β A : ℝ) : ℝ :=
  vpPressure pStar H₀ C A * Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2)

theorem vpPotential_def (pStar H₀ C e Δmin : ℝ) :
    vpPotential pStar H₀ C e Δmin =
      fun α β A ↦ vpPressure pStar H₀ C A * Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) :=
  by rfl

@[simp, grind =]
theorem vpPotential_apply (pStar H₀ C e Δmin α β A : ℝ) :
    vpPotential pStar H₀ C e Δmin α β A =
      vpPressure pStar H₀ C A * Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) := by rfl

theorem vpPotential_even_beta (pStar H₀ C e Δmin α β A : ℝ) :
    vpPotential pStar H₀ C e Δmin α (-β) A = vpPotential pStar H₀ C e Δmin α β A := by
  simp [vpPotential_apply]

/-- Effective bulk viscosity of Hibler's viscous--plastic sea-ice model (`L664`). -/
def vpBulkVisc (pStar H₀ C e Δmin : ℝ) (α β A : ℝ) : ℝ :=
  vpPressure pStar H₀ C A / Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2)

theorem vpBulkVisc_def (pStar H₀ C e Δmin : ℝ) :
    vpBulkVisc pStar H₀ C e Δmin =
      fun α β A ↦ vpPressure pStar H₀ C A / Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) :=
  by rfl

/-- Effective shear viscosity $\eta = e^{-2}\zeta$ of Hibler's sea-ice model (`L664`). -/
def vpShearVisc (pStar H₀ C e Δmin : ℝ) (α β A : ℝ) : ℝ :=
  e⁻¹ ^ 2 * vpBulkVisc pStar H₀ C e Δmin α β A

theorem vpShearVisc_def (pStar H₀ C e Δmin : ℝ) :
    vpShearVisc pStar H₀ C e Δmin =
      fun α β A ↦ e⁻¹ ^ 2 * vpBulkVisc pStar H₀ C e Δmin α β A := by rfl

private lemma vpRadicand_pos {Δmin : ℝ} (hΔ : Δmin ≠ 0) (e α β : ℝ) :
    0 < 4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2 :=
  add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hΔ)

theorem contDiff_vpPotential {Δmin : ℝ} (hΔ : Δmin ≠ 0) (pStar H₀ C e A : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) := by
  have hr : ContDiff ℝ n (fun p : ℝ × ℝ ↦ 4 * e⁻¹ ^ 2 * p.2 ^ 2 + p.1 ^ 2 + Δmin ^ 2) :=
    ((contDiff_const.mul (contDiff_snd.pow 2)).add (contDiff_fst.pow 2)).add contDiff_const
  exact contDiff_const.mul (hr.sqrt fun p ↦ (vpRadicand_pos hΔ e p.1 p.2).ne')

theorem partialAlpha_vpPotential {Δmin : ℝ} (hΔ : Δmin ≠ 0) (pStar H₀ C e α β A : ℝ) :
    partialAlpha (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) (α, β) =
      vpBulkVisc pStar H₀ C e Δmin α β A * α := by
  rw [partialAlpha_def]
  have hr : HasDerivAt (fun a : ℝ ↦ 4 * e⁻¹ ^ 2 * β ^ 2 + a ^ 2 + Δmin ^ 2) (2 * α) α :=
    (((hasDerivAt_pow 2 α).const_add (4 * e⁻¹ ^ 2 * β ^ 2)).add_const (Δmin ^ 2)).congr_deriv
      (by simp)
  have hs0 : Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (vpRadicand_pos hΔ e α β)).ne'
  refine ((hr.sqrt (vpRadicand_pos hΔ e α β).ne').const_mul
    (vpPressure pStar H₀ C A)).deriv.trans ?_
  rw [vpBulkVisc_def]; field_simp [hs0]

theorem partialBeta_vpPotential {Δmin : ℝ} (hΔ : Δmin ≠ 0) (pStar H₀ C e α β A : ℝ) :
    partialBeta (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) (α, β) =
      4 * vpShearVisc pStar H₀ C e Δmin α β A * β := by
  rw [partialBeta_def]
  have hr : HasDerivAt (fun b : ℝ ↦ 4 * e⁻¹ ^ 2 * b ^ 2 + α ^ 2 + Δmin ^ 2) (8 * e⁻¹ ^ 2 * β) β :=
    ((((hasDerivAt_pow 2 β).const_mul (4 * e⁻¹ ^ 2)).add_const (α ^ 2)).add_const
      (Δmin ^ 2)).congr_deriv (by simp; ring)
  have hs0 : Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (vpRadicand_pos hΔ e α β)).ne'
  refine ((hr.sqrt (vpRadicand_pos hΔ e α β).ne').const_mul
    (vpPressure pStar H₀ C A)).deriv.trans ?_
  rw [vpShearVisc_def, vpBulkVisc_def]; field_simp [hs0]; ring

theorem fderiv_vpPotential_zero {Δmin : ℝ} (hΔ : Δmin ≠ 0) (pStar H₀ C e A : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) (0, 0) = 0 := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) (0, 0) :=
    ((contDiff_vpPotential hΔ pStar H₀ C e A (n := 1)).differentiable one_ne_zero) (0, 0)
  rw [fderiv_eq_zero_iff_partial_eq_zero hd]
  exact ⟨by rw [partialAlpha_vpPotential hΔ, mul_zero],
    by rw [partialBeta_vpPotential hΔ, mul_zero]⟩

theorem potentialStress_vpPotential_eq_viscosityStress {Δmin : ℝ} (hΔ : Δmin ≠ 0)
    (pStar H₀ C e A : ℝ) (M : M2) :
    potentialStress (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) M =
      viscosityStress (fun q ↦ vpBulkVisc pStar H₀ C e Δmin q.1 q.2 A)
        (fun q ↦ vpShearVisc pStar H₀ C e Δmin q.1 q.2 A) M := by
  rw [potentialStress_def, viscosityStress_def, partialAlpha_vpPotential hΔ,
    partialBeta_vpPotential hΔ, add_comm]
  by_cases hβ : betaInv M = 0
  · rw [betaInv_eq_zero_iff.mp hβ, smul_zero, smul_zero]
  · congr 2; field_simp [hβ]; ring

theorem convexOn_vpPotential {pStar H₀ C e Δmin A : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H₀) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  let S : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (4 * e⁻¹ ^ 2 * p.2 ^ 2 + p.1 ^ 2 + Δmin ^ 2)
  have hS_conv : S (a • p₁ + b • p₂) ≤ a * S p₁ + b * S p₂ := by
    have hS1 := Real.sqrt_nonneg (4 * e⁻¹ ^ 2 * p₁.2 ^ 2 + p₁.1 ^ 2 + Δmin ^ 2)
    have hS2 := Real.sqrt_nonneg (4 * e⁻¹ ^ 2 * p₂.2 ^ 2 + p₂.1 ^ 2 + Δmin ^ 2)
    have hS1_sq : S p₁ ^ 2 = 4 * e⁻¹ ^ 2 * p₁.2 ^ 2 + p₁.1 ^ 2 + Δmin ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hS2_sq : S p₂ ^ 2 = 4 * e⁻¹ ^ 2 * p₂.2 ^ 2 + p₂.1 ^ 2 + Δmin ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hcs : p₁.1 * p₂.1 + 4 * e⁻¹ ^ 2 * p₁.2 * p₂.2 + Δmin ^ 2 ≤ S p₁ * S p₂ := by
      have hsq : (p₁.1 * p₂.1 + 4 * e⁻¹ ^ 2 * p₁.2 * p₂.2 + Δmin ^ 2) ^ 2 ≤ (S p₁ * S p₂) ^ 2 := by
        rw [mul_pow, hS1_sq, hS2_sq]
        nlinarith [sq_nonneg (p₁.1 * (2 * e⁻¹ * p₂.2) - p₂.1 * (2 * e⁻¹ * p₁.2)),
          sq_nonneg (Δmin * (p₁.1 - p₂.1)), sq_nonneg (Δmin * (2 * e⁻¹ * (p₁.2 - p₂.2)))]
      nlinarith [mul_nonneg hS1 hS2]
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg ha hS1) (mul_nonneg hb hS2), ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have hrad : 4 * e⁻¹ ^ 2 * (a * p₁.2 + b * p₂.2) ^ 2 + (a * p₁.1 + b * p₂.1) ^ 2 + Δmin ^ 2 =
        a ^ 2 * (4 * e⁻¹ ^ 2 * p₁.2 ^ 2 + p₁.1 ^ 2 + Δmin ^ 2) +
          b ^ 2 * (4 * e⁻¹ ^ 2 * p₂.2 ^ 2 + p₂.1 ^ 2 + Δmin ^ 2) +
          2 * a * b * (p₁.1 * p₂.1 + 4 * e⁻¹ ^ 2 * p₁.2 * p₂.2 + Δmin ^ 2) := by
      calc _ = 4 * e⁻¹ ^ 2 * (a * p₁.2 + b * p₂.2) ^ 2 + (a * p₁.1 + b * p₂.1) ^ 2 +
            (a + b) ^ 2 * Δmin ^ 2 := by rw [hab, one_pow, one_mul]
        _ = _ := by ring
    rw [hrad, ← hS1_sq, ← hS2_sq]; nlinarith [mul_nonneg ha hb]
  simpa only [vpPotential_apply] using
    (mul_le_mul_of_nonneg_left hS_conv (vpPressure_nonneg hp hH C A)).trans_eq (by ring)

theorem monotoneOn_beta_vpPotential {pStar H₀ C e Δmin A : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H₀)
    (α : ℝ) :
    MonotoneOn (fun β ↦ vpPotential pStar H₀ C e Δmin α β A) (Set.Ici 0) :=
  fun β₁ hβ₁ β₂ hβ₂ _ ↦ by
    simp only [vpPotential_apply]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (vpPressure_nonneg hp hH C A)
    have hsq : β₁ ^ 2 ≤ β₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hβ₁, Set.mem_Ici.mp hβ₂]
    gcongr

/-- Linear growth bound on Hibler's viscous--plastic potential (`L278`, Remark 1 motivation). -/
theorem vpPotential_le_linear {pStar H₀ C e Δmin : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H₀)
    (α β A : ℝ) :
    vpPotential pStar H₀ C e Δmin α β A ≤
      vpPressure pStar H₀ C A * (|α| + 2 * |e⁻¹| * |β| + |Δmin|) := by
  rw [vpPotential_apply]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    (vpPressure_nonneg hp hH C A)
  have h1 : 4 * e⁻¹ ^ 2 * β ^ 2 = (2 * |e⁻¹| * |β|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have hna : 0 ≤ 2 * |e⁻¹| * |β| := by positivity
  rw [h1, ← sq_abs α, ← sq_abs Δmin]
  nlinarith [mul_nonneg (abs_nonneg α) hna, mul_nonneg (abs_nonneg α) (abs_nonneg Δmin),
    mul_nonneg hna (abs_nonneg Δmin)]

theorem partialAlpha_vpPotential_abs_le {Δmin : ℝ} (hΔ : Δmin ≠ 0)
    (pStar H₀ C e α β A : ℝ) :
    |partialAlpha (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) (α, β)| ≤
      |vpPressure pStar H₀ C A| := by
  rw [partialAlpha_vpPotential hΔ, vpBulkVisc_def, div_mul_eq_mul_div, abs_div, abs_mul]
  have hs : 0 < Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) :=
    Real.sqrt_pos.mpr (vpRadicand_pos hΔ e α β)
  rw [abs_of_pos hs, div_le_iff₀ hs]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by
    rw [sq_abs]; linarith [sq_nonneg (2 * e⁻¹ * β), sq_nonneg Δmin])) (abs_nonneg _)

theorem partialBeta_vpPotential_abs_le {Δmin : ℝ} (hΔ : Δmin ≠ 0)
    (pStar H₀ C e α β A : ℝ) :
    |partialBeta (fun p : ℝ × ℝ ↦ vpPotential pStar H₀ C e Δmin p.1 p.2 A) (α, β)| ≤
      2 * |e⁻¹| * |vpPressure pStar H₀ C A| := by
  rw [partialBeta_vpPotential hΔ, vpShearVisc_def, vpBulkVisc_def]
  have hs : 0 < Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) :=
    Real.sqrt_pos.mpr (vpRadicand_pos hΔ e α β)
  rw [show 4 * (e⁻¹ ^ 2 * (vpPressure pStar H₀ C A /
      Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2))) * β =
      vpPressure pStar H₀ C A * (2 * (2 * e⁻¹ ^ 2 * β)) /
        Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) by ring]
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul]
  have hsq : |2 * |e⁻¹| * β| ≤ Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) :=
    Real.le_sqrt_of_sq_le (by
      rw [sq_abs, mul_pow, mul_pow, sq_abs]; linarith [sq_nonneg α, sq_nonneg Δmin])
  calc |vpPressure pStar H₀ C A| * |2 * (2 * e⁻¹ ^ 2 * β)|
      = |vpPressure pStar H₀ C A| * (2 * |e⁻¹| * |2 * |e⁻¹| * β|) := by
        simp only [abs_mul, abs_pow, Nat.abs_ofNat, abs_abs]; ring_nf
    _ ≤ |vpPressure pStar H₀ C A| *
          (2 * |e⁻¹| * Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2)) := by gcongr
    _ = 2 * |e⁻¹| * |vpPressure pStar H₀ C A| *
          Real.sqrt (4 * e⁻¹ ^ 2 * β ^ 2 + α ^ 2 + Δmin ^ 2) := by ring

/-- Unconditional non-degenerate instantiation of Theorem 2.2 (`thm:properties_j`) for Hibler's
viscous--plastic sea-ice potential with the paper's benchmark parameters (`L667-668`, `L672`):
$p^\ast = 27500$, $H_0 = 1$, $C = 20$, $e = 2$, $\Delta_{\min} = 10^{-6}$, $A = 0.95$. -/
theorem witness_vp_thm_properties_j :
    let Ω : Opens R2 := ⟨Metric.ball (0 : R2) 1, Metric.isOpen_ball⟩
    let j : ℝ × ℝ → ℝ := fun p ↦ vpPotential 27500 1 20 2 (10⁻¹ ^ 6 : ℝ) p.1 p.2 (95 / 100 : ℝ)
    IsRotationallyInvariant (potentialStress j) ∧
      (∀ M : M2, 0 ≤ ⟪potentialStress j (infinitesimalStrain M), M⟫_ℝ) ∧
      ConvexOn ℝ Set.univ (dissipationPotential Ω j) := by
  intro Ω j
  have hΔ : (10⁻¹ ^ 6 : ℝ) ≠ 0 := by positivity
  have hconv : ConvexOn ℝ invariantHalfPlane j :=
    (convexOn_vpPotential (by norm_num) (by norm_num)).subset (Set.subset_univ _)
      convex_invariantHalfPlane
  have hmono : ∀ α : ℝ, MonotoneOn (fun β ↦ j (α, β)) (Set.Ici 0) :=
    monotoneOn_beta_vpPotential (by norm_num) (by norm_num)
  have hcd : ContDiff ℝ 1 j := contDiff_vpPotential hΔ 27500 1 20 2 (95 / 100 : ℝ)
  have hd : ∀ p ∈ invariantHalfPlane, DifferentiableAt ℝ j p :=
    fun p _ ↦ hcd.differentiable one_ne_zero p
  have h0 : partialAlpha j (0, 0) = 0 ∧ partialBeta j (0, 0) = 0 :=
    ⟨by rw [partialAlpha_vpPotential hΔ]; ring,
     by rw [partialBeta_vpPotential hΔ]; ring⟩
  have hfin : volume (Ω : Set R2) < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hp_nn : 0 ≤ vpPressure 27500 1 20 (95 / 100 : ℝ) :=
    vpPressure_nonneg (by norm_num) (by norm_num) _ _
  have hint : ∀ u ∈ (Set.univ : Set (TauCeti.PDE.SobolevH1Vec Ω)),
      Integrable (fun x ↦ j (alphaField u x, betaField u x)) (volume.restrict (Ω : Set R2)) :=
    fun u _ ↦ integrable_dissipation_of_quadratic_growth hfin hcd.continuous.continuousOn
      (C₀ := vpPressure 27500 1 20 (95 / 100 : ℝ) * (2 + |(10⁻¹ ^ 6 : ℝ)|))
      (C₁ := vpPressure 27500 1 20 (95 / 100 : ℝ)) (fun p _ ↦ by
        have hnn : 0 ≤ j p := mul_nonneg hp_nn (Real.sqrt_nonneg _)
        rw [abs_of_nonneg hnn]
        have hlin := vpPotential_le_linear (pStar := 27500) (H₀ := 1) (C := 20) (e := 2)
          (Δmin := (10⁻¹ ^ 6 : ℝ)) (by norm_num) (by norm_num) p.1 p.2 (95 / 100 : ℝ)
        have h1 : |p.1| ≤ 1 + p.1 ^ 2 := by nlinarith [sq_nonneg (|p.1| - 1), sq_abs p.1]
        have h2 : 2 * |(2 : ℝ)⁻¹| * |p.2| ≤ 1 + p.2 ^ 2 := by
          norm_num; nlinarith [sq_nonneg (|p.2| - 1), sq_abs p.2]
        exact hlin.trans (by nlinarith [hp_nn])) u
  exact thm_properties_j convex_univ hconv hmono hd h0 hint

end Papers.arxiv_2610_07236
