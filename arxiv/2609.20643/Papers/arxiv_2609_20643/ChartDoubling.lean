module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.TerminalScale

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rotated Convex Graph Charts, Local Doubling Comparisons, and Slow Variation

This module formalizes the chart cover and doubling geometry of Section 2.3 of `arXiv:2609.20643`:

- Rotated convex $C^2$ graph charts (`RotatedGraphChart`) and finite chart covers.
- Local doubling comparisons for intrinsic balls and subarcs (`lem:doubling-local-comparison`).
- Slow variation of the global terminal scale $r_R$ and angular cutoff $\rho_R$
  (`lem:slow-variation`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

namespace ConvexPlanarCurve

section

variable (Γ : ConvexPlanarCurve)

/-! ### 3. Rotated Convex Graph Charts and Finite Chart Cover -/

/-- A rotated convex $C^2$ graph chart on a subinterval `[a, b] ⊆ Γ.paramDomain` of angular
range at most `π / 4`, obtained by rotating into the midpoint frame `(unitVec θ₀, normalVec θ₀)`. -/
structure RotatedGraphChart (Γ : ConvexPlanarCurve) where
  /-- Left arc-length endpoint. -/
  a : ℝ
  /-- Right arc-length endpoint. -/
  b : ℝ
  /-- Nontrivial interval `a < b`. -/
  hab : a < b
  /-- The chart interval lies inside `Γ.paramDomain`. -/
  sub_domain : Set.Icc a b ⊆ Γ.paramDomain
  /-- Reference tangent angle `θ₀ = Γ.angle ((a + b) / 2)`. -/
  θ₀ : ℝ
  /-- Total turning across `[a, b]` is at most `π / 4`. -/
  angle_range : Γ.angle b - Γ.angle a ≤ Real.pi / 4
  /-- Rotated horizontal coordinate `x(s) = ⟨γ(s), T(θ₀)⟩`. -/
  xCoord : ℝ → ℝ
  /-- Rotated vertical coordinate `y(s) = ⟨γ(s), N(θ₀)⟩`. -/
  yCoord : ℝ → ℝ
  /-- Inverse arc-length parameter `s(x)` on `[x(a), x(b)]`. -/
  sOfX : ℝ → ℝ
  /-- Graph height function `φ(x) = y(s(x))`. -/
  phi : ℝ → ℝ
  /-- Coordinate formula for `xCoord`. -/
  xCoord_eq : ∀ s, xCoord s = ⟪Γ.pos s, unitVec θ₀⟫_ℝ
  /-- Coordinate formula for `yCoord`. -/
  yCoord_eq : ∀ s, yCoord s = ⟪Γ.pos s, normalVec θ₀⟫_ℝ
  /-- Orthonormal decomposition `γ(s) = x(s) T(θ₀) + y(s) N(θ₀)`. -/
  pos_decomp : ∀ s, Γ.pos s = xCoord s • unitVec θ₀ + yCoord s • normalVec θ₀
  /-- Derivative `x'(s) = cos (θ(s) - θ₀)` on `[a, b]`. -/
  hasDeriv_xCoord : ∀ s ∈ Set.Icc a b,
    HasDerivWithinAt xCoord (Real.cos (Γ.angle s - θ₀)) (Set.Icc a b) s
  /-- Slope cosine bounds `√2 / 2 ≤ cos (θ(s) - θ₀) ≤ 1` on `[a, b]`. -/
  cos_bounds : ∀ s ∈ Set.Icc a b,
    Real.sqrt 2 / 2 ≤ Real.cos (Γ.angle s - θ₀) ∧ Real.cos (Γ.angle s - θ₀) ≤ 1
  /-- Strict monotonicity of `xCoord` on `[a, b]`. -/
  xCoord_strictMono : StrictMonoOn xCoord (Set.Icc a b)
  /-- Image of `[a, b]` under `xCoord` is `[x(a), x(b)]`. -/
  xCoord_image : xCoord '' Set.Icc a b = Set.Icc (xCoord a) (xCoord b)
  /-- `sOfX` maps `[x(a), x(b)]` into `[a, b]`. -/
  sOfX_mapsTo : Set.MapsTo sOfX (Set.Icc (xCoord a) (xCoord b)) (Set.Icc a b)
  /-- Right inverse property `x(s(x)) = x` on `[x(a), x(b)]`. -/
  xCoord_sOfX : ∀ x ∈ Set.Icc (xCoord a) (xCoord b), xCoord (sOfX x) = x
  /-- Left inverse property `s(x(s)) = s` on `[a, b]`. -/
  sOfX_xCoord : ∀ s ∈ Set.Icc a b, sOfX (xCoord s) = s
  /-- Graph formula `φ(x) = y(s(x))`. -/
  phi_eq : ∀ x, phi x = yCoord (sOfX x)
  /-- Graph representation `γ(s) = x(s) T(θ₀) + φ(x(s)) N(θ₀)` on `[a, b]`. -/
  graph_eq : ∀ s ∈ Set.Icc a b,
    Γ.pos s = xCoord s • unitVec θ₀ + phi (xCoord s) • normalVec θ₀
  /-- `C^2` regularity of the graph function `φ` on `[x(a), x(b)]`. -/
  contDiff_phi : ContDiffOn ℝ 2 phi (Set.Icc (xCoord a) (xCoord b))
  /-- First derivative `φ'(x) = tan (θ(s(x)) - θ₀)` on `[x(a), x(b)]`. -/
  hasDeriv_phi : ∀ x ∈ Set.Icc (xCoord a) (xCoord b),
    HasDerivWithinAt phi (Real.tan (Γ.angle (sOfX x) - θ₀))
      (Set.Icc (xCoord a) (xCoord b)) x
  /-- Slope bound `|φ'(x)| ≤ 1` on `[x(a), x(b)]`. -/
  abs_deriv_phi_le : ∀ x ∈ Set.Icc (xCoord a) (xCoord b),
    |derivWithin phi (Set.Icc (xCoord a) (xCoord b)) x| ≤ 1
  /-- Second derivative `φ''(x) = κ(s(x)) / cos(θ(s(x)) - θ₀)^3` on `[x(a), x(b)]`. -/
  hasDeriv2_phi : ∀ x ∈ Set.Icc (xCoord a) (xCoord b),
    HasDerivWithinAt (derivWithin phi (Set.Icc (xCoord a) (xCoord b)))
      (Γ.curvature (sOfX x) / (Real.cos (Γ.angle (sOfX x) - θ₀)) ^ 3)
      (Set.Icc (xCoord a) (xCoord b)) x
  /-- Nonnegativity of `φ''` on `[x(a), x(b)]`. -/
  deriv2_phi_nonneg : ∀ x ∈ Set.Icc (xCoord a) (xCoord b),
    0 ≤ derivWithin (derivWithin phi (Set.Icc (xCoord a) (xCoord b)))
      (Set.Icc (xCoord a) (xCoord b)) x
  /-- Convexity of `φ` on `[x(a), x(b)]`. -/
  convexOn_phi : ConvexOn ℝ (Set.Icc (xCoord a) (xCoord b)) phi
  /-- Uniform chord-arc lower bound `‖γ(s) - γ(t)‖ ≥ (√2 / 2) |s - t|` on `[a, b]`. -/
  chord_lower : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
    (Real.sqrt 2 / 2) * |s - t| ≤ ‖Γ.pos s - Γ.pos t‖

/-- Any interval `[a, b] ⊆ Γ.paramDomain` with `a < b` and `Γ.angle b - Γ.angle a ≤ π / 4`
admits a rotated $C^2$ convex graph chart with slope bound `|φ'| ≤ 1` and `φ'' ≥ 0`. -/
lemma exists_rotatedGraphChart_of_interval {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ Γ.paramDomain) (hang : Γ.angle b - Γ.angle a ≤ Real.pi / 4) :
    ∃ ch : Γ.RotatedGraphChart, ch.a = a ∧ ch.b = b ∧ ch.θ₀ = Γ.angle ((a + b) / 2) := by
  set θ₀ := Γ.angle ((a + b) / 2)
  set xCoord : ℝ → ℝ := fun s ↦ ⟪Γ.pos s, unitVec θ₀⟫_ℝ
  set yCoord : ℝ → ℝ := fun s ↦ ⟪Γ.pos s, normalVec θ₀⟫_ℝ
  set sOfX : ℝ → ℝ := Function.invFunOn xCoord (Set.Icc a b)
  set phi : ℝ → ℝ := fun x ↦ yCoord (sOfX x)
  set J : Set ℝ := Set.Icc (xCoord a) (xCoord b)
  have hmid : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hdiff_ang : ∀ s ∈ Set.Icc a b, |Γ.angle s - θ₀| ≤ Real.pi / 4 := by
    intro s hs
    have hmono := Γ.strictMonoOn_angle.monotoneOn
    have h1 : Γ.angle a ≤ Γ.angle s := hmono (hsub ⟨le_rfl, hab.le⟩) (hsub hs) hs.1
    have h2 : Γ.angle s ≤ Γ.angle b := hmono (hsub hs) (hsub ⟨hab.le, le_rfl⟩) hs.2
    have h3 : Γ.angle a ≤ θ₀ := hmono (hsub ⟨le_rfl, hab.le⟩) (hsub hmid) hmid.1
    have h4 : θ₀ ≤ Γ.angle b := hmono (hsub hmid) (hsub ⟨hab.le, le_rfl⟩) hmid.2
    rw [abs_le]; constructor <;> linarith
  have hcos_bd : ∀ s ∈ Set.Icc a b,
      Real.sqrt 2 / 2 ≤ Real.cos (Γ.angle s - θ₀) ∧ Real.cos (Γ.angle s - θ₀) ≤ 1 := by
    intro s hs
    refine ⟨?_, Real.cos_le_one _⟩
    have ha := hdiff_ang s hs
    have hce : Real.cos (Γ.angle s - θ₀) = Real.cos |Γ.angle s - θ₀| := by
      rcases le_or_gt 0 (Γ.angle s - θ₀) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    rw [hce, ← Real.cos_pi_div_four]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ha
  have hpos_decomp : ∀ s, Γ.pos s = xCoord s • unitVec θ₀ + yCoord s • normalVec θ₀ := by
    intro s; ext i
    fin_cases i
    · simp only [xCoord, yCoord, Fin.isValue, Fin.mk_zero, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, unitVec_def, normalVec_def, inner_fin2, planeVec_zero, planeVec_one]
      linear_combination -(Γ.pos s 0) * Real.sin_sq_add_cos_sq θ₀
    · simp only [xCoord, yCoord, Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, unitVec_def, normalVec_def, inner_fin2, planeVec_zero, planeVec_one]
      linear_combination -(Γ.pos s 1) * Real.sin_sq_add_cos_sq θ₀
  have hpos_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt Γ.pos (unitVec (Γ.angle s)) (Set.Icc a b) s := by
    intro s hs
    have hmem : s ∈ if Γ.isClosed then Set.univ else Set.Icc 0 Γ.length := by
      rw [← paramDomain_def]; exact hsub hs
    exact (Γ.hasDeriv_pos s hmem).mono (by rw [← paramDomain_def]; exact hsub)
  have hderiv_x : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt xCoord (Real.cos (Γ.angle s - θ₀)) (Set.Icc a b) s := by
    intro s hs
    have hclm := (innerSL ℝ (unitVec θ₀)).hasFDerivAt.comp_hasDerivWithinAt s (hpos_deriv s hs)
    simpa [xCoord, Function.comp_def, real_inner_comm, inner_unitVec_unitVec_eq_cos] using hclm
  have hderiv_y : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt yCoord (Real.sin (Γ.angle s - θ₀)) (Set.Icc a b) s := by
    intro s hs
    have hclm := (innerSL ℝ (normalVec θ₀)).hasFDerivAt.comp_hasDerivWithinAt s (hpos_deriv s hs)
    simpa [yCoord, Function.comp_def, real_inner_comm, inner_unitVec_normalVec_eq_sin] using hclm
  have hcont_x : ContinuousOn xCoord (Set.Icc a b) := fun s hs ↦ (hderiv_x s hs).continuousWithinAt
  have hx_lip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      (Real.sqrt 2 / 2) * (t - s) ≤ xCoord t - xCoord s := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope xCoord
        (fun u ↦ Real.cos (Γ.angle u - θ₀)) hlt
        (hcont_x.mono (Set.Icc_subset_Icc hs.1 ht.2))
        (fun u hu ↦
          ((hderiv_x u ⟨hs.1.trans (le_of_lt hu.1), (le_of_lt hu.2).trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hs.1 hu.1) (lt_of_lt_of_le hu.2 ht.2))))
      have hcb := (hcos_bd c ⟨hs.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans ht.2⟩).1
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      nlinarith [sub_pos.mpr hlt]
  have hx_strict : StrictMonoOn xCoord (Set.Icc a b) := by
    intro s hs t ht hlt
    have h1 := hx_lip s hs t ht hlt.le
    have hsq : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith [sub_pos.mpr hlt]
  have hxab : xCoord a < xCoord b := hx_strict ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hx_img : xCoord '' Set.Icc a b = J := by
    apply Set.Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨hx_strict.monotoneOn ⟨le_rfl, hab.le⟩ hs hs.1,
        hx_strict.monotoneOn hs ⟨hab.le, le_rfl⟩ hs.2⟩
    · exact intermediate_value_Icc hab.le hcont_x
  have hs_maps : Set.MapsTo sOfX J (Set.Icc a b) := by
    intro x hx; rw [← hx_img] at hx; exact Function.invFunOn_mem hx
  have hxs : ∀ x ∈ J, xCoord (sOfX x) = x := by
    intro x hx; rw [← hx_img] at hx; exact Function.invFunOn_eq hx
  have hsx : ∀ s ∈ Set.Icc a b, sOfX (xCoord s) = s := fun s hs ↦
    hx_strict.injOn.leftInvOn_invFunOn hs
  have hs_lip : ∀ x ∈ J, ∀ y ∈ J, |sOfX y - sOfX x| ≤ Real.sqrt 2 * |y - x| := by
    intro x hx y hy
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    rcases le_total (sOfX x) (sOfX y) with hle | hle
    · have h1 := hx_lip (sOfX x) (hs_maps hx) (sOfX y) (hs_maps hy) hle
      rw [hxs x hx, hxs y hy] at h1
      have h2 : 0 ≤ y - x := by nlinarith [Real.sqrt_nonneg 2]
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg h2]
      nlinarith [Real.sqrt_nonneg 2]
    · have h1 := hx_lip (sOfX y) (hs_maps hy) (sOfX x) (hs_maps hx) hle
      rw [hxs x hx, hxs y hy] at h1
      have h2 : 0 ≤ x - y := by nlinarith [Real.sqrt_nonneg 2]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm, abs_of_nonneg h2]
      nlinarith [Real.sqrt_nonneg 2]
  have hs_cont : ContinuousOn sOfX J := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (Real.sqrt 2 + 1), div_pos hε (by positivity), ?_⟩
    intro y hy hdist
    rw [Real.dist_eq] at hdist ⊢
    have hlip := hs_lip x hx y hy
    have hpos : 0 < Real.sqrt 2 + 1 := by positivity
    have hlt : Real.sqrt 2 * |y - x| < Real.sqrt 2 * (ε / (Real.sqrt 2 + 1)) :=
      mul_lt_mul_of_pos_left hdist (Real.sqrt_pos.mpr (by norm_num))
    have hle2 : Real.sqrt 2 * (ε / (Real.sqrt 2 + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
    exact (hlip.trans_lt hlt).trans_le hle2
  have hderiv_s : ∀ x ∈ J,
      HasDerivWithinAt sOfX (Real.cos (Γ.angle (sOfX x) - θ₀))⁻¹ J x := by
    intro x hx
    rw [hasDerivWithinAt_iff_tendsto_slope]
    set s := sOfX x
    have hs : s ∈ Set.Icc a b := hs_maps hx
    have hcpos : 0 < Real.cos (Γ.angle s - θ₀) :=
      lt_of_lt_of_le (by positivity) (hcos_bd s hs).1
    have htend_s : Tendsto sOfX (𝓝[J \ {x}] x) (𝓝[Set.Icc a b \ {s}] s) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hs_cont x hx).mono sdiff_subset, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      refine ⟨hs_maps hy.1, ?_⟩
      intro heq
      have : y = x := by rw [← hxs y hy.1, heq, hxs x hx]
      exact hy.2 this
    have htend_x := (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv_x s hs)).comp htend_s
    have htend_inv := htend_x.inv₀ hcpos.ne'
    refine htend_inv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    dsimp only [Function.comp_apply]
    rw [slope_def_field, slope_def_field, hxs y hy.1, hxs x hx, inv_div]
  have hderiv_phi : ∀ x ∈ J,
      HasDerivWithinAt phi (Real.tan (Γ.angle (sOfX x) - θ₀)) J x := by
    intro x hx
    have hcomp := (hderiv_y (sOfX x) (hs_maps hx)).comp x (hderiv_s x hx) hs_maps
    have hmul : Real.sin (Γ.angle (sOfX x) - θ₀) * (Real.cos (Γ.angle (sOfX x) - θ₀))⁻¹ =
        Real.tan (Γ.angle (sOfX x) - θ₀) := by
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    simpa [phi, Function.comp_def, hmul] using hcomp
  have huniqJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hxab
  have hd_phi_eq : Set.EqOn (derivWithin phi J)
      (fun x ↦ Real.tan (Γ.angle (sOfX x) - θ₀)) J := fun x hx ↦
    (hderiv_phi x hx).derivWithin (huniqJ x hx)
  have habs_phi' : ∀ x ∈ J, |derivWithin phi J x| ≤ 1 := by
    intro x hx
    rw [hd_phi_eq hx]
    have ha := hdiff_ang (sOfX x) (hs_maps hx)
    have hte : |Real.tan (Γ.angle (sOfX x) - θ₀)| = Real.tan |Γ.angle (sOfX x) - θ₀| := by
      rcases le_or_gt 0 (Γ.angle (sOfX x) - θ₀) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h
          (by linarith [abs_of_nonneg h, Real.pi_pos]))]
      · rw [abs_of_neg h, ← abs_neg (Real.tan _), ← Real.tan_neg,
          abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith)
            (by linarith [abs_of_neg h, Real.pi_pos]))]
    rw [hte, ← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg (Γ.angle (sOfX x) - θ₀), Real.pi_pos],
        by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ha
  have hderiv_tan_comp : ∀ x ∈ J,
      HasDerivWithinAt (fun y ↦ Real.tan (Γ.angle (sOfX y) - θ₀))
        (Γ.curvature (sOfX x) / (Real.cos (Γ.angle (sOfX x) - θ₀)) ^ 3) J x := by
    intro x hx
    have hs := hs_maps hx
    have hcpos : 0 < Real.cos (Γ.angle (sOfX x) - θ₀) :=
      lt_of_lt_of_le (by positivity) (hcos_bd (sOfX x) hs).1
    have hang_d : HasDerivWithinAt (fun y ↦ Γ.angle (sOfX y) - θ₀)
        (Γ.curvature (sOfX x) * (Real.cos (Γ.angle (sOfX x) - θ₀))⁻¹) J x :=
      (((Γ.hasDerivWithinAt_angle (hsub hs)).mono hsub).comp x (hderiv_s x hx) hs_maps).sub_const θ₀
    have htan := (Real.hasDerivAt_tan hcpos.ne').comp_hasDerivWithinAt x hang_d
    have hsimp : (1 / Real.cos (Γ.angle (sOfX x) - θ₀) ^ 2) *
        (Γ.curvature (sOfX x) * (Real.cos (Γ.angle (sOfX x) - θ₀))⁻¹) =
        Γ.curvature (sOfX x) / Real.cos (Γ.angle (sOfX x) - θ₀) ^ 3 := by
      field_simp [hcpos.ne']
    rw [hsimp] at htan
    exact htan
  have hderiv2_phi : ∀ x ∈ J,
      HasDerivWithinAt (derivWithin phi J)
        (Γ.curvature (sOfX x) / (Real.cos (Γ.angle (sOfX x) - θ₀)) ^ 3) J x := fun x hx ↦
    (hderiv_tan_comp x hx).congr hd_phi_eq (hd_phi_eq hx)
  have hd2_eq : Set.EqOn (derivWithin (derivWithin phi J) J)
      (fun x ↦ Γ.curvature (sOfX x) / (Real.cos (Γ.angle (sOfX x) - θ₀)) ^ 3) J := fun x hx ↦
    (hderiv2_phi x hx).derivWithin (huniqJ x hx)
  have hd2_nn : ∀ x ∈ J, 0 ≤ derivWithin (derivWithin phi J) J x := by
    intro x hx
    rw [hd2_eq hx]
    have hcpos : 0 < Real.cos (Γ.angle (sOfX x) - θ₀) :=
      lt_of_lt_of_le (by positivity) (hcos_bd (sOfX x) (hs_maps hx)).1
    exact div_nonneg (Γ.curvature_nonneg (hsub (hs_maps hx))) (pow_nonneg hcpos.le 3)
  have hcont_d2 : ContinuousOn (derivWithin (derivWithin phi J) J) J := by
    refine ContinuousOn.congr ?_ hd2_eq
    have h1 : ContinuousOn (fun x ↦ Γ.curvature (sOfX x)) J :=
      (Γ.continuousOn_curvature.mono hsub).comp hs_cont hs_maps
    have h2 : ContinuousOn (fun x ↦ Real.cos (Γ.angle (sOfX x) - θ₀) ^ 3) J := by
      have ha : ContinuousOn (fun x ↦ Γ.angle (sOfX x) - θ₀) J :=
        ((Γ.continuousOn_angle.mono hsub).comp hs_cont hs_maps).sub continuousOn_const
      exact (Real.continuous_cos.comp_continuousOn ha).pow 3
    exact h1.div h2 fun x hx ↦ pow_ne_zero 3
      (lt_of_lt_of_le (by positivity) (hcos_bd (sOfX x) (hs_maps hx)).1).ne'
  have hcd2 : ContDiffOn ℝ 2 phi J := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin huniqJ]
    refine ⟨fun x hx ↦ (hderiv_phi x hx).differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin huniqJ]
    refine ⟨fun x hx ↦ (hderiv2_phi x hx).differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hcont_d2⟩
  have hconv : ConvexOn ℝ J phi := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hderiv_phi x hx).continuousWithinAt)
      (fun x hx ↦ (hderiv_phi x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ (hderiv_tan_comp x (interior_subset hx)).mono interior_subset) ?_
    intro x hx
    have hs := hs_maps (interior_subset hx)
    have hcpos : 0 < Real.cos (Γ.angle (sOfX x) - θ₀) :=
      lt_of_lt_of_le (by positivity) (hcos_bd (sOfX x) hs).1
    exact div_nonneg (Γ.curvature_nonneg (hsub hs)) (pow_nonneg hcpos.le 3)
  have hchord : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (Real.sqrt 2 / 2) * |s - t| ≤ ‖Γ.pos s - Γ.pos t‖ := by
    intro s hs t ht
    have hinner : |xCoord s - xCoord t| ≤ ‖Γ.pos s - Γ.pos t‖ := by
      have heq : xCoord s - xCoord t = ⟪Γ.pos s - Γ.pos t, unitVec θ₀⟫_ℝ := by
        simp only [xCoord, inner_sub_left]
      rw [heq]
      calc |⟪Γ.pos s - Γ.pos t, unitVec θ₀⟫_ℝ|
          ≤ ‖Γ.pos s - Γ.pos t‖ * ‖unitVec θ₀‖ := abs_real_inner_le_norm _ _
        _ = ‖Γ.pos s - Γ.pos t‖ := by rw [norm_unitVec, mul_one]
    refine le_trans ?_ hinner
    rcases le_total s t with hle | hle
    · have h1 := hx_lip s hs t ht hle
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm,
        abs_of_nonneg (by nlinarith [Real.sqrt_nonneg 2])]
      exact h1
    · have h1 := hx_lip t ht s hs hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (by nlinarith [Real.sqrt_nonneg 2])]
      exact h1
  refine ⟨⟨a, b, hab, hsub, θ₀, hang, xCoord, yCoord, sOfX, phi,
    fun _ ↦ rfl, fun _ ↦ rfl, hpos_decomp, hderiv_x, hcos_bd, hx_strict, hx_img, hs_maps, hxs,
    hsx, fun _ ↦ rfl, ?_, hcd2, hderiv_phi, habs_phi', hderiv2_phi, hd2_nn, hconv, hchord⟩,
    rfl, rfl, rfl⟩
  intro s hs
  rw [hpos_decomp s, show phi (xCoord s) = yCoord s by simp [phi, hsx s hs]]

/-- Finite disjoint partition of `[0, L]` into subintervals of length at most `r_* / 2`, each
contained in an enlarged rotated convex graph chart of angular range at most `π / 4` (with margin
`3 r_*` in `Γ.paramDomain`). -/
lemma exists_finite_chart_cover :
    ∃ (N : ℕ) (a b : Fin N → ℝ) (ch : Fin N → Γ.RotatedGraphChart),
      0 < N ∧
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ Γ.length) ∧
      (∀ i, b i - a i ≤ Γ.structuralRadius / 2) ∧
      (∀ i j, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) ∧
      (Set.Ico 0 Γ.length = ⋃ i, Set.Ico (a i) (b i)) ∧
      (∀ i, Set.Icc (a i) (b i) ⊆ Set.Icc (ch i).a (ch i).b) ∧
      (∀ i, ∀ s ∈ Γ.paramDomain,
        (∃ t ∈ Set.Icc (a i) (b i), |s - t| ≤ 3 * Γ.structuralRadius) →
          s ∈ Set.Icc (ch i).a (ch i).b) := by
  set N : ℕ := ⌈2 * Γ.length / Γ.structuralRadius⌉₊
  have hNpos : 0 < N :=
    Nat.ceil_pos.mpr (div_pos (by linarith [Γ.length_pos]) Γ.structuralRadius_pos)
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  set step : ℝ := Γ.length / N
  have hstep_pos : 0 < step := div_pos Γ.length_pos hNreal
  have hstep_le : step ≤ Γ.structuralRadius / 2 := by
    have h1 : 2 * Γ.length / Γ.structuralRadius ≤ N := Nat.le_ceil _
    rw [div_le_iff₀ Γ.structuralRadius_pos] at h1
    rw [show step = Γ.length / N from rfl, div_le_iff₀ hNreal]
    linarith
  let a : Fin N → ℝ := fun i ↦ (i : ℝ) * step
  let b : Fin N → ℝ := fun i ↦ ((i : ℝ) + 1) * step
  let a' : Fin N → ℝ := fun i ↦
    if Γ.isClosed then a i - 3 * Γ.structuralRadius else max 0 (a i - 3 * Γ.structuralRadius)
  let b' : Fin N → ℝ := fun i ↦
    if Γ.isClosed then b i + 3 * Γ.structuralRadius
    else min Γ.length (b i + 3 * Γ.structuralRadius)
  have hab_basic : ∀ i : Fin N, 0 ≤ a i ∧ a i < b i ∧ b i ≤ Γ.length := by
    intro i
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hstep_pos.le, by dsimp [a, b]; linarith, ?_⟩
    have hi1 : ((i : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    calc b i = ((i : ℕ) + 1 : ℝ) * (Γ.length / N) := rfl
      _ ≤ (N : ℝ) * (Γ.length / N) := mul_le_mul_of_nonneg_right hi1 hstep_pos.le
      _ = Γ.length := mul_div_cancel₀ _ hNreal.ne'
  have hch_ex : ∀ i : Fin N, ∃ c : Γ.RotatedGraphChart, c.a = a' i ∧ c.b = b' i := by
    intro i
    have hsub : Set.Icc (a' i) (b' i) ⊆ Γ.paramDomain := by
      rw [paramDomain_def]
      dsimp only [a', b']
      split_ifs
      · exact Set.subset_univ _
      · intro s hs
        exact ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
    have hlt : a' i < b' i := by
      dsimp only [a', b']
      split_ifs
      · linarith [(hab_basic i).2.1, Γ.structuralRadius_pos]
      · simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨Γ.length_pos, by linarith [(hab_basic i).2.1, (hab_basic i).2.2,
            Γ.structuralRadius_pos]⟩,
          ⟨by linarith [(hab_basic i).1, (hab_basic i).2.1, Γ.structuralRadius_pos],
            by linarith [(hab_basic i).2.1, Γ.structuralRadius_pos]⟩⟩
    have hlen : b' i - a' i < 8 * Γ.structuralRadius := by
      have hb_le : b' i ≤ b i + 3 * Γ.structuralRadius := by
        dsimp only [b']; split_ifs
        · exact le_rfl
        · exact min_le_right _ _
      have ha_ge : a i - 3 * Γ.structuralRadius ≤ a' i := by
        dsimp only [a']; split_ifs
        · exact le_rfl
        · exact le_max_right _ _
      have hba : b i - a i = step := by dsimp [a, b]; ring
      linarith [Γ.structuralRadius_pos]
    have hang : Γ.angle (b' i) - Γ.angle (a' i) ≤ Real.pi / 4 := by
      have h1 := Γ.abs_angle_sub_le_pi_div_four (hsub ⟨le_rfl, hlt.le⟩) (hsub ⟨hlt.le, le_rfl⟩)
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)]; exact hlen)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Γ.strictMonoOn_angle.monotoneOn (hsub ⟨le_rfl, hlt.le⟩) (hsub ⟨hlt.le, le_rfl⟩) hlt.le))]
        at h1
      exact h1
    obtain ⟨c, hca, hcb, _⟩ := Γ.exists_rotatedGraphChart_of_interval hlt hsub hang
    exact ⟨c, hca, hcb⟩
  choose ch hcha hchb using hch_ex
  refine ⟨N, a, b, ch, hNpos, hab_basic, fun i ↦ by dsimp [a, b]; linarith, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : b i ≤ a j := by
        dsimp [a, b]; exact mul_le_mul_of_nonneg_right hle hstep_pos.le
      linarith [hxi.2, hxj.1]
    · have hle : ((j : ℕ) + 1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : b j ≤ a i := by
        dsimp [a, b]; exact mul_le_mul_of_nonneg_right hle hstep_pos.le
      linarith [hxj.2, hxi.1]
  · ext x
    simp only [Set.mem_Ico, Set.mem_iUnion]
    constructor
    · rintro ⟨hx0, hxL⟩
      set k : ℕ := ⌊x / step⌋₊
      have hk_lt : k < N := by
        have hlt : x / step < N := by
          rw [div_lt_iff₀ hstep_pos]
          have : (N : ℝ) * step = Γ.length := mul_div_cancel₀ _ hNreal.ne'
          linarith
        exact (Nat.floor_lt (div_nonneg hx0 hstep_pos.le)).mpr hlt
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · dsimp [a]; exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hx0 hstep_pos.le))
      · dsimp [b]; exact (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one (x / step))
    · rintro ⟨i, h1, h2⟩
      exact ⟨(hab_basic i).1.trans h1, lt_of_lt_of_le h2 (hab_basic i).2.2⟩
  · intro i s hs
    rw [hcha i, hchb i]
    dsimp only [a', b']
    split_ifs
    · exact ⟨by linarith [hs.1, Γ.structuralRadius_pos], by linarith [hs.2, Γ.structuralRadius_pos]⟩
    · exact ⟨max_le ((hab_basic i).1.trans hs.1) (by linarith [hs.1, Γ.structuralRadius_pos]),
        le_min (hs.2.trans (hab_basic i).2.2) (by linarith [hs.2, Γ.structuralRadius_pos])⟩
  · intro i s hs ⟨t, ht, hst⟩
    rw [hcha i, hchb i]
    rw [abs_le] at hst
    dsimp only [a', b']
    rw [paramDomain_def] at hs
    split_ifs at hs ⊢
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact ⟨max_le hs.1 (by linarith [ht.1]), le_min hs.2 (by linarith [ht.2])⟩

/-! ### 4. Local Comparisons Under Doubling (`lem:doubling-local-comparison`) -/

private lemma angle_shift_int (hc : Γ.isClosed = true) (k : ℤ) (u : ℝ) :
    Γ.angle (u + (k : ℝ) * Γ.length) = Γ.angle u + (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : u + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
        (u + ((n : ℤ) : ℝ) * Γ.length) + Γ.length := by push_cast; ring
    rw [hstep, Γ.periodic_angle hc, ih]; push_cast; ring
  | pred n ih =>
    have h1 := Γ.periodic_angle hc (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
    have h2 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
        u + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length := by push_cast; ring
    rw [h2, ih] at h1; push_cast at h1 ⊢; linarith

private lemma pos_shift_int (hc : Γ.isClosed = true) (k : ℤ) (u : ℝ) :
    Γ.pos (u + (k : ℝ) * Γ.length) = Γ.pos u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : u + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
        (u + ((n : ℤ) : ℝ) * Γ.length) + Γ.length := by push_cast; ring
    rw [hstep, Γ.periodic_pos hc, ih]
  | pred n ih =>
    have h1 := Γ.periodic_pos hc (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
    have h2 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
        u + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length := by push_cast; ring
    rw [h2, ih] at h1; exact h1.symm

lemma intrinsicDist_comm (ξ η : EuclideanSpace ℝ (Fin 2)) :
    Γ.intrinsicDist ξ η = Γ.intrinsicDist η ξ := by
  rw [intrinsicDist_def, intrinsicDist_def, paramDist_comm]

lemma intrinsicDist_triangle (ξ η ζ : EuclideanSpace ℝ (Fin 2)) :
    Γ.intrinsicDist ξ ζ ≤ Γ.intrinsicDist ξ η + Γ.intrinsicDist η ζ := by
  rw [intrinsicDist_def, intrinsicDist_def, intrinsicDist_def]
  exact Γ.paramDist_triangle _ _ _

lemma intrinsicBall_subset_of_dist_le {ξ ξ' : EuclideanSpace ℝ (Fin 2)} {r d : ℝ}
    (hd : Γ.intrinsicDist ξ ξ' ≤ d) :
    Γ.intrinsicBall ξ r ⊆ Γ.intrinsicBall ξ' (r + d) := by
  intro η hη
  rw [intrinsicBall_def, Set.mem_ofPred_eq] at hη ⊢
  refine ⟨hη.1, ?_⟩
  calc Γ.intrinsicDist ξ' η ≤ Γ.intrinsicDist ξ' ξ + Γ.intrinsicDist ξ η :=
        Γ.intrinsicDist_triangle _ _ _
    _ = Γ.intrinsicDist ξ ξ' + Γ.intrinsicDist ξ η := by rw [Γ.intrinsicDist_comm]
    _ < r + d := by linarith [hη.2]

private lemma turningMeasure_ball_le_pow_doubling {D : ℝ} (hD : Γ.IsLocallyDoubling D)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ Γ.carrier) {r : ℝ} (hr0 : 0 < r)
    (k : ℕ) (hk : (2 : ℝ) ^ k * r ≤ 4 * Γ.structuralRadius) :
    Γ.turningMeasure (Γ.intrinsicBall ξ ((2 : ℝ) ^ k * r)) ≤
      ENNReal.ofReal (D ^ k) * Γ.turningMeasure (Γ.intrinsicBall ξ r) := by
  have hD1 : 1 ≤ D := (Γ.isLocallyDoubling_iff D).mp hD |>.1
  have hstep := (Γ.isLocallyDoubling_iff D).mp hD |>.2
  induction k with
  | zero => simp
  | succ n ih =>
    have hpow : (2 : ℝ) ^ (n + 1) * r = 2 * ((2 : ℝ) ^ n * r) := by rw [pow_succ']; ring
    rw [hpow]
    have hle1 : Γ.turningMeasure (Γ.intrinsicBall ξ (2 * ((2 : ℝ) ^ n * r))) ≤
        ENNReal.ofReal D * Γ.turningMeasure (Γ.intrinsicBall ξ ((2 : ℝ) ^ n * r)) :=
      hstep ξ hξ ((2 : ℝ) ^ n * r) (by positivity) (by linarith)
    have hih : Γ.turningMeasure (Γ.intrinsicBall ξ ((2 : ℝ) ^ n * r)) ≤
        ENNReal.ofReal (D ^ n) * Γ.turningMeasure (Γ.intrinsicBall ξ r) :=
      ih (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n])
    calc Γ.turningMeasure (Γ.intrinsicBall ξ (2 * ((2 : ℝ) ^ n * r)))
        ≤ ENNReal.ofReal D * (ENNReal.ofReal (D ^ n) * Γ.turningMeasure (Γ.intrinsicBall ξ r)) :=
          hle1.trans (by gcongr)
      _ = ENNReal.ofReal (D ^ (n + 1)) * Γ.turningMeasure (Γ.intrinsicBall ξ r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), pow_succ']

private lemma le_two_pow_ceil_logb {α : ℝ} (hα : 1 ≤ α) :
    α ≤ (2 : ℝ) ^ ⌈Real.logb 2 α⌉₊ := by
  have h1 : Real.logb 2 α ≤ (⌈Real.logb 2 α⌉₊ : ℝ) := Nat.le_ceil _
  calc α = (2 : ℝ) ^ (Real.logb 2 α) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 α⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = (2 : ℝ) ^ ⌈Real.logb 2 α⌉₊ := Real.rpow_natCast 2 _

private lemma two_pow_ceil_logb_lt {α : ℝ} (hα : 1 ≤ α) :
    (2 : ℝ) ^ ⌈Real.logb 2 α⌉₊ < 2 * α := by
  have hnn : 0 ≤ Real.logb 2 α := Real.logb_nonneg (by norm_num) hα
  have h2 : (⌈Real.logb 2 α⌉₊ : ℝ) < Real.logb 2 α + 1 := Nat.ceil_lt_add_one hnn
  calc (2 : ℝ) ^ ⌈Real.logb 2 α⌉₊
      = (2 : ℝ) ^ ((⌈Real.logb 2 α⌉₊ : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
    _ < (2 : ℝ) ^ (Real.logb 2 α + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
    _ = (2 : ℝ) ^ (Real.logb 2 α) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
    _ = 2 * α := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_one]; ring

/-- Exact turning measure of a centered ball around the midpoint of `[a, b] ⊆ Γ.paramDomain`. -/
private lemma turningMeasure_ball_midpoint {a b : ℝ} (hsub : Set.Icc a b ⊆ Γ.paramDomain)
    (hab : a ≤ b) (hlen : b - a ≤ 8 * Γ.structuralRadius) :
    Γ.pos ((a + b) / 2) ∈ Γ.carrier ∧
      (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos ((a + b) / 2)) ((b - a) / 2))).toReal =
        Γ.angle b - Γ.angle a := by
  set y := (a + b) / 2
  set ρ := (b - a) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ4 : ρ ≤ 4 * Γ.structuralRadius := by dsimp [ρ]; linarith
  by_cases hc : Γ.isClosed = true
  · set q : ℤ := ⌊y / Γ.length⌋
    set t₀ := y - (q : ℝ) * Γ.length
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := by
      have h1 : (q : ℝ) * Γ.length ≤ y := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le _)
      have h2 : y < ((q : ℝ) + 1) * Γ.length :=
        (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith⟩
    have hpos_eq : Γ.pos y = Γ.pos t₀ := by
      have := Γ.pos_shift_int hc q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = y by dsimp [t₀]; ring] at this
    refine ⟨by rw [hpos_eq, carrier_def]; exact ⟨t₀, ht₀, rfl⟩, ?_⟩
    rw [hpos_eq, Γ.turningMeasure_intrinsicBall_toReal_eq ht₀ hρ0 hρ4]
    simp only [hc, ↓reduceIte]
    have hsh : ∀ u, Γ.angle (u - (q : ℝ) * Γ.length) = Γ.angle u - (q : ℝ) * (2 * Real.pi) := by
      intro u
      have := Γ.angle_shift_int hc (-q) u
      push_cast at this
      rw [show u - (q : ℝ) * Γ.length = u + -(q : ℝ) * Γ.length by ring, this]; ring
    have hadd : t₀ + ρ = b - (q : ℝ) * Γ.length := by dsimp [t₀, y, ρ]; ring
    have hsub' : t₀ - ρ = a - (q : ℝ) * Γ.length := by dsimp [t₀, y, ρ]; ring
    rw [hadd, hsub', hsh b, hsh a]; ring
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have habI : Set.Icc a b ⊆ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using hsub
    have hy : y ∈ Set.Icc 0 Γ.length := habI ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have ha0 : 0 ≤ a := (habI ⟨le_rfl, hab⟩).1
    have hbL : b ≤ Γ.length := (habI ⟨hab, le_rfl⟩).2
    refine ⟨by rw [carrier_def]; exact ⟨y, hy, rfl⟩, ?_⟩
    rw [Γ.turningMeasure_intrinsicBall_toReal_eq hy hρ0 hρ4]
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have h1 : y + ρ = b := by dsimp [y, ρ]; ring
    have h2 : y - ρ = a := by dsimp [y, ρ]; ring
    rw [h1, h2, min_eq_right hbL, max_eq_right ha0]

end

/-- Lemma `lem:doubling-local-comparison`, Part 1: comparability of turning measures of nearby
intrinsic balls at comparable radii within the structural range. -/
lemma doubling_local_comparison_balls {D A lam : ℝ} (hD1 : 1 ≤ D) (hlam : 0 < lam) :
    ∃ C > 0, ∀ (Γ : ConvexPlanarCurve), Γ.IsLocallyDoubling D →
      ∀ ξ ∈ Γ.carrier, ∀ ξ' ∈ Γ.carrier, ∀ r : ℝ, 0 < r →
        Γ.intrinsicDist ξ ξ' ≤ A * r →
        2 * max (max (A + 1) (A + lam)) (max lam 1) * r ≤ 4 * Γ.structuralRadius →
        ENNReal.ofReal C⁻¹ * Γ.turningMeasure (Γ.intrinsicBall ξ r) ≤
          Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r)) ∧
        Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r)) ≤
          ENNReal.ofReal C * Γ.turningMeasure (Γ.intrinsicBall ξ r) := by
  set α₁ := max 1 (A + lam)
  set α₂ := max 1 ((A + 1) / lam)
  have hα₁ : 1 ≤ α₁ := le_max_left _ _
  have hα₂ : 1 ≤ α₂ := le_max_left _ _
  set k₁ := ⌈Real.logb 2 α₁⌉₊
  set k₂ := ⌈Real.logb 2 α₂⌉₊
  set C := max (D ^ k₁) (D ^ k₂)
  have hC1 : 1 ≤ C := (one_le_pow₀ hD1).trans (le_max_left _ _)
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, fun Γ hD ξ hξ ξ' hξ' r hr0 hdist hrange ↦ ?_⟩
  have hM1 : α₁ ≤ max (max (A + 1) (A + lam)) (max lam 1) :=
    max_le ((le_max_right lam 1).trans (le_max_right _ _))
      ((le_max_right (A + 1) (A + lam)).trans (le_max_left _ _))
  have hM2 : α₂ * lam ≤ max (max (A + 1) (A + lam)) (max lam 1) := by
    rw [show α₂ * lam = max lam (A + 1) by
      rw [max_mul_of_nonneg _ _ hlam.le, one_mul, div_mul_cancel₀ _ hlam.ne']]
    exact max_le ((le_max_left lam 1).trans (le_max_right _ _))
      ((le_max_left (A + 1) (A + lam)).trans (le_max_left _ _))
  have hupper : Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r)) ≤
      ENNReal.ofReal C * Γ.turningMeasure (Γ.intrinsicBall ξ r) := by
    have hsub : Γ.intrinsicBall ξ' (lam * r) ⊆ Γ.intrinsicBall ξ ((2 : ℝ) ^ k₁ * r) := by
      have h1 : Γ.intrinsicBall ξ' (lam * r) ⊆ Γ.intrinsicBall ξ (lam * r + A * r) :=
        Γ.intrinsicBall_subset_of_dist_le (by rw [Γ.intrinsicDist_comm]; exact hdist)
      have h2 : lam * r + A * r ≤ (2 : ℝ) ^ k₁ * r := by
        have := (le_max_right 1 (A + lam)).trans (le_two_pow_ceil_logb hα₁)
        nlinarith
      exact h1.trans (Γ.intrinsicBall_mono h2)
    have hbd1 : (2 : ℝ) ^ k₁ * r ≤ 4 * Γ.structuralRadius := by
      have hlt := two_pow_ceil_logb_lt hα₁
      nlinarith
    calc Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r))
        ≤ Γ.turningMeasure (Γ.intrinsicBall ξ ((2 : ℝ) ^ k₁ * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (D ^ k₁) * Γ.turningMeasure (Γ.intrinsicBall ξ r) :=
          Γ.turningMeasure_ball_le_pow_doubling hD hξ hr0 k₁ hbd1
      _ ≤ ENNReal.ofReal C * Γ.turningMeasure (Γ.intrinsicBall ξ r) := by
          gcongr; exact le_max_left _ _
  have hlower_aux : Γ.turningMeasure (Γ.intrinsicBall ξ r) ≤
      ENNReal.ofReal C * Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r)) := by
    have hsub : Γ.intrinsicBall ξ r ⊆ Γ.intrinsicBall ξ' ((2 : ℝ) ^ k₂ * (lam * r)) := by
      have h1 : Γ.intrinsicBall ξ r ⊆ Γ.intrinsicBall ξ' (r + A * r) :=
        Γ.intrinsicBall_subset_of_dist_le hdist
      have h2 : r + A * r ≤ (2 : ℝ) ^ k₂ * (lam * r) := by
        have hle := (le_max_right 1 ((A + 1) / lam)).trans (le_two_pow_ceil_logb hα₂)
        have hmul : A + 1 ≤ (2 : ℝ) ^ k₂ * lam := by
          have := mul_le_mul_of_nonneg_right hle hlam.le
          rwa [div_mul_cancel₀ _ hlam.ne'] at this
        nlinarith
      exact h1.trans (Γ.intrinsicBall_mono h2)
    have hbd2 : (2 : ℝ) ^ k₂ * (lam * r) ≤ 4 * Γ.structuralRadius := by
      have hlt := two_pow_ceil_logb_lt hα₂
      have h1 : (2 : ℝ) ^ k₂ * lam ≤ 2 * (α₂ * lam) := by nlinarith
      nlinarith
    calc Γ.turningMeasure (Γ.intrinsicBall ξ r)
        ≤ Γ.turningMeasure (Γ.intrinsicBall ξ' ((2 : ℝ) ^ k₂ * (lam * r))) := measure_mono hsub
      _ ≤ ENNReal.ofReal (D ^ k₂) * Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r)) :=
          Γ.turningMeasure_ball_le_pow_doubling hD hξ' (mul_pos hlam hr0) k₂ hbd2
      _ ≤ ENNReal.ofReal C * Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r)) := by
          gcongr; exact le_max_right _ _
  refine ⟨?_, hupper⟩
  calc ENNReal.ofReal C⁻¹ * Γ.turningMeasure (Γ.intrinsicBall ξ r)
      ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r))) :=
        by gcongr
    _ = Γ.turningMeasure (Γ.intrinsicBall ξ' (lam * r)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le),
          inv_mul_cancel₀ hCpos.ne', ENNReal.ofReal_one, one_mul]

/-- Lemma `lem:doubling-local-comparison`, Part 2: subarc turning comparison under local doubling
for `J' = [a', b'] ⊆ J = [a, b] ⊆ Γ.paramDomain` with `b - a ≤ r_*` and `b' - a' ≥ c (b - a)`. -/
lemma doubling_local_comparison_subarcs {D c : ℝ} (hD1 : 1 ≤ D)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ c_dbl > 0, ∀ (Γ : ConvexPlanarCurve), Γ.IsLocallyDoubling D →
      ∀ {a b a' b' : ℝ},
        Set.Icc a b ⊆ Γ.paramDomain → a ≤ a' → a' ≤ b' → b' ≤ b →
        b - a ≤ Γ.structuralRadius → c * (b - a) ≤ b' - a' →
        c_dbl * (Γ.angle b - Γ.angle a) ≤ Γ.angle b' - Γ.angle a' := by
  have h2c : 1 ≤ 2 / c := by rw [one_le_div hc0]; linarith
  set K := ⌈Real.logb 2 (2 / c)⌉₊
  have hDK_pos : 0 < D ^ K := pow_pos (by linarith) K
  refine ⟨(D ^ K)⁻¹, inv_pos.mpr hDK_pos,
    fun Γ hD {a b a' b'} hsub haa' ha'b' hb'b hlen hfrac ↦ ?_⟩
  have hab : a ≤ b := by linarith
  rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with hzero | hpos
  · have ha_eq : a = b := by linarith
    have ha' : a' = a := by linarith
    have hb' : b' = a := by linarith
    rw [ha_eq, ha', hb']; simp
  · have hpos' : 0 < b' - a' := lt_of_lt_of_le (mul_pos hc0 hpos) hfrac
    set r₁ := (b' - a') / 2
    set r₂ := b - a
    have hr₁ : 0 < r₁ := half_pos hpos'
    have hr₁_le : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith
    have hratio_ge : 1 ≤ r₂ / r₁ := by rw [one_le_div hr₁]; dsimp [r₁, r₂]; linarith
    have hratio_le : r₂ / r₁ ≤ 2 / c := by
      rw [div_le_div_iff₀ hr₁ hc0]; dsimp [r₁, r₂]; linarith
    set m := ⌈Real.logb 2 (r₂ / r₁)⌉₊
    have hm_le : m ≤ K :=
      Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) (by linarith) hratio_le)
    have h2m_ge : r₂ ≤ (2 : ℝ) ^ m * r₁ := by
      have := mul_le_mul_of_nonneg_right (le_two_pow_ceil_logb hratio_ge) hr₁.le
      rwa [div_mul_cancel₀ _ hr₁.ne'] at this
    have h2m_bd : (2 : ℝ) ^ m * r₁ ≤ 4 * Γ.structuralRadius := by
      have hlt := mul_lt_mul_of_pos_right (two_pow_ceil_logb_lt hratio_ge) hr₁
      rw [mul_assoc, div_mul_cancel₀ _ hr₁.ne'] at hlt
      linarith
    set mid := (a' + b') / 2
    have hmid_ball := Γ.turningMeasure_ball_midpoint ((Set.Icc_subset_Icc haa' hb'b).trans hsub)
      ha'b' (by linarith)
    have hball2 : Γ.angle b - Γ.angle a ≤
        (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r₂)).toReal := by
      by_cases hc : Γ.isClosed = true
      · set q : ℤ := ⌊mid / Γ.length⌋
        set t₀ := mid - (q : ℝ) * Γ.length
        have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := by
          have h1 : (q : ℝ) * Γ.length ≤ mid := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le _)
          have h2 : mid < ((q : ℝ) + 1) * Γ.length :=
            (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one _)
          exact ⟨by linarith, by linarith⟩
        have hpos_eq : Γ.pos mid = Γ.pos t₀ := by
          have := Γ.pos_shift_int hc q t₀
          rwa [show t₀ + (q : ℝ) * Γ.length = mid by dsimp [t₀]; ring] at this
        rw [hpos_eq, Γ.turningMeasure_intrinsicBall_toReal_eq ht₀ hpos.le (by linarith)]
        simp only [hc, ↓reduceIte]
        have hsh : ∀ u, Γ.angle (u - (q : ℝ) * Γ.length) = Γ.angle u - (q : ℝ) * (2 * Real.pi) := by
          intro u
          have := Γ.angle_shift_int hc (-q) u
          push_cast at this
          rw [show u - (q : ℝ) * Γ.length = u + -(q : ℝ) * Γ.length by ring, this]; ring
        have hdom : ∀ u, u ∈ Γ.paramDomain := by simp [paramDomain_def, hc]
        have ha1 := Γ.strictMonoOn_angle.monotoneOn (hdom _) (hdom _)
          (show t₀ - r₂ ≤ a - (q : ℝ) * Γ.length by dsimp [t₀, mid, r₂]; linarith)
        have hb1 := Γ.strictMonoOn_angle.monotoneOn (hdom _) (hdom _)
          (show b - (q : ℝ) * Γ.length ≤ t₀ + r₂ by dsimp [t₀, mid, r₂]; linarith)
        rw [hsh a] at ha1; rw [hsh b] at hb1; linarith
      · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
        have habI : Set.Icc a b ⊆ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using hsub
        have hmid_I : mid ∈ Set.Icc 0 Γ.length :=
          habI ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
        have ha0 : 0 ≤ a := (habI ⟨le_rfl, hab⟩).1
        have hbL : b ≤ Γ.length := (habI ⟨hab, le_rfl⟩).2
        rw [Γ.turningMeasure_intrinsicBall_toReal_eq hmid_I hpos.le (by linarith)]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have hle1 : max 0 (mid - r₂) ≤ a := max_le ha0 (by dsimp [mid, r₂]; linarith)
        have hle2 : b ≤ min Γ.length (mid + r₂) := le_min hbL (by dsimp [mid, r₂]; linarith)
        have ha1 := Γ.strictMonoOn_angle.monotoneOn
          (Γ.Icc_subset_paramDomain ⟨le_max_left _ _, hle1.trans (hab.trans hbL)⟩)
          (hsub ⟨le_rfl, hab⟩) hle1
        have hb1 := Γ.strictMonoOn_angle.monotoneOn (hsub ⟨hab, le_rfl⟩)
          (Γ.Icc_subset_paramDomain ⟨(ha0.trans hab).trans hle2, min_le_left _ _⟩) hle2
        linarith
    have hmu : Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r₂) ≤
        ENNReal.ofReal (D ^ K) * Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r₁) := by
      calc Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r₂)
          ≤ Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) ((2 : ℝ) ^ m * r₁)) :=
            measure_mono (Γ.intrinsicBall_mono h2m_ge)
        _ ≤ ENNReal.ofReal (D ^ m) * Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r₁) :=
            Γ.turningMeasure_ball_le_pow_doubling hD hmid_ball.1 hr₁ m h2m_bd
        _ ≤ ENNReal.ofReal (D ^ K) * Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r₁) := by
            gcongr
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Γ.turningMeasure_ne_top _)) hmu
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDK_pos.le, hmid_ball.2] at hreal
    have hcomb : Γ.angle b - Γ.angle a ≤ D ^ K * (Γ.angle b' - Γ.angle a') := hball2.trans hreal
    rw [inv_mul_eq_div, div_le_iff₀ hDK_pos]
    linarith

private lemma turningMeasure_image_eq_paramTurningMeasure (Γ : ConvexPlanarCurve) {S : Set ℝ}
    (hS_sub : S ⊆ Set.Icc 0 Γ.length) (hS_comp : IsCompact S) :
    Γ.turningMeasure (Γ.pos '' S) = Γ.paramTurningMeasure S := by
  have hcomp_img : IsCompact (Γ.pos '' S) :=
    hS_comp.image_of_continuousOn
      (Γ.continuousOn_pos.mono (hS_sub.trans Γ.Icc_subset_paramDomain))
  have hmeas : MeasurableSet (Γ.pos '' S) := hcomp_img.measurableSet
  rw [turningMeasure_def, Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos_turning hmeas]
  have hae : Γ.pos ⁻¹' (Γ.pos '' S) =ᵐ[Γ.paramTurningMeasure] S := by
    rw [paramTurningMeasure_def, arcLengthMeasure_def,
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have h1 : Γ.pos ⁻¹' (Γ.pos '' S) =ᵐ[volume.restrict (Set.Ioo 0 Γ.length)] S := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine ⟨?_, fun hts ↦ ⟨t, hts, rfl⟩⟩
      rintro ⟨s, hs, hpos_eq⟩
      have hs_icc : s ∈ Set.Icc 0 Γ.length := hS_sub hs
      by_cases hc : Γ.isClosed = true
      · have ht_dom : t ∈ if Γ.isClosed then Set.Ico 0 Γ.length else Set.Icc 0 Γ.length := by
          simp only [hc, ↓reduceIte, Set.mem_Ico]
          exact ⟨ht.1.le, ht.2⟩
        rcases lt_or_eq_of_le hs_icc.2 with hs_lt | rfl
        · have hs_dom : s ∈ if Γ.isClosed then Set.Ico 0 Γ.length else Set.Icc 0 Γ.length := by
            simp only [hc, ↓reduceIte, Set.mem_Ico]
            exact ⟨hs_icc.1, hs_lt⟩
          have hst : s = t := Γ.injOn_pos hs_dom ht_dom hpos_eq
          rwa [← hst]
        · have hposL : Γ.pos Γ.length = Γ.pos 0 := by
            simpa [zero_add] using Γ.periodic_pos hc 0
          have h0_dom : (0 : ℝ) ∈
              if Γ.isClosed then Set.Ico 0 Γ.length else Set.Icc 0 Γ.length := by
            simp only [hc, ↓reduceIte, Set.mem_Ico]
            exact ⟨le_rfl, Γ.length_pos⟩
          have h0t : (0 : ℝ) = t := Γ.injOn_pos h0_dom ht_dom (hposL.symm.trans hpos_eq)
          linarith [ht.1]
      · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
        have hs_dom : s ∈ if Γ.isClosed then Set.Ico 0 Γ.length else Set.Icc 0 Γ.length := by
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact hs_icc
        have ht_dom : t ∈ if Γ.isClosed then Set.Ico 0 Γ.length else Set.Icc 0 Γ.length := by
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
          exact ⟨ht.1.le, ht.2.le⟩
        have hst : s = t := Γ.injOn_pos hs_dom ht_dom hpos_eq
        rwa [← hst]
    exact ae_eq_set.2
      ⟨withDensity_absolutelyContinuous _ _ (ae_eq_set.1 h1).1,
        withDensity_absolutelyContinuous _ _ (ae_eq_set.1 h1).2⟩
  exact measure_congr hae

private lemma turningMeasure_image_Icc_eq (Γ : ConvexPlanarCurve) {a b : ℝ}
    (hsub : Set.Icc a b ⊆ Γ.paramDomain) (hab : a ≤ b) (hlen : b - a < Γ.length) :
    Γ.turningMeasure (Γ.pos '' Set.Icc a b) = ENNReal.ofReal (Γ.angle b - Γ.angle a) := by
  by_cases hc : Γ.isClosed = true
  · set q : ℤ := ⌊a / Γ.length⌋
    set u := a - (q : ℝ) * Γ.length
    set v := b - (q : ℝ) * Γ.length
    have hu0 : 0 ≤ u := by
      have h1 : (q : ℝ) * Γ.length ≤ a := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le _)
      dsimp [u]; linarith
    have huL : u < Γ.length := by
      have h2 : a < ((q : ℝ) + 1) * Γ.length :=
        (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one _)
      dsimp [u]; linarith
    have huv : u ≤ v := by dsimp [u, v]; linarith
    have hv_sub_u : v - u < Γ.length := by dsimp [u, v]; linarith
    have himg_shift : Γ.pos '' Set.Icc a b = Γ.pos '' Set.Icc u v := by
      ext η
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
        refine ⟨s - (q : ℝ) * Γ.length, ⟨by dsimp [u]; linarith, by dsimp [v]; linarith⟩, ?_⟩
        have h1 := Γ.pos_shift_int hc q (s - (q : ℝ) * Γ.length)
        rw [sub_add_cancel] at h1
        exact h1.symm
      · rintro ⟨t, ⟨htu, htv⟩, rfl⟩
        refine ⟨t + (q : ℝ) * Γ.length,
          ⟨by dsimp [u] at htu; linarith, by dsimp [v] at htv; linarith⟩,
          Γ.pos_shift_int hc q t⟩
    have hang_eq : Γ.angle b - Γ.angle a = Γ.angle v - Γ.angle u := by
      have ha_eq : Γ.angle a = Γ.angle u + (q : ℝ) * (2 * Real.pi) := by
        have h1 := Γ.angle_shift_int hc q u
        rwa [show u + (q : ℝ) * Γ.length = a by dsimp [u]; ring] at h1
      have hb_eq : Γ.angle b = Γ.angle v + (q : ℝ) * (2 * Real.pi) := by
        have h1 := Γ.angle_shift_int hc q v
        rwa [show v + (q : ℝ) * Γ.length = b by dsimp [v]; ring] at h1
      rw [ha_eq, hb_eq]; ring
    rw [himg_shift, hang_eq]
    rcases le_or_gt v Γ.length with hvL | hvL
    · rw [turningMeasure_image_eq_paramTurningMeasure Γ
        (Set.Icc_subset_Icc hu0 hvL) isCompact_Icc,
        Γ.paramTurningMeasure_Icc hu0 huv hvL]
    · set S := Set.Icc u Γ.length ∪ Set.Icc 0 (v - Γ.length)
      have hS_sub : S ⊆ Set.Icc 0 Γ.length := by
        rintro t (ht | ht)
        · exact ⟨hu0.trans ht.1, ht.2⟩
        · exact ⟨ht.1, ht.2.trans (by linarith)⟩
      have hS_comp : IsCompact S := isCompact_Icc.union isCompact_Icc
      have himg_S : Γ.pos '' Set.Icc u v = Γ.pos '' S := by
        ext η
        simp only [Set.mem_image, Set.mem_Icc, Set.mem_union, S]
        constructor
        · rintro ⟨t, ⟨htu, htv⟩, rfl⟩
          rcases le_or_gt t Γ.length with htL | htL
          · exact ⟨t, Or.inl ⟨htu, htL⟩, rfl⟩
          · refine ⟨t - Γ.length, Or.inr ⟨by linarith, by linarith⟩, ?_⟩
            have h1 := Γ.periodic_pos hc (t - Γ.length)
            rw [sub_add_cancel] at h1
            exact h1.symm
        · rintro ⟨t, ⟨htu, htL⟩ | ⟨ht0, htv⟩, rfl⟩
          · exact ⟨t, ⟨htu, htL.trans hvL.le⟩, rfl⟩
          · refine ⟨t + Γ.length, ⟨by linarith, by linarith⟩, ?_⟩
            exact Γ.periodic_pos hc t
      have hdisj : Disjoint (Set.Icc u Γ.length) (Set.Icc 0 (v - Γ.length)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.1, hx2.2]
      rw [himg_S, turningMeasure_image_eq_paramTurningMeasure Γ hS_sub hS_comp,
        measure_union hdisj measurableSet_Icc,
        Γ.paramTurningMeasure_Icc hu0 huL.le le_rfl,
        Γ.paramTurningMeasure_Icc le_rfl (by linarith) (by linarith)]
      have hdom : ∀ t, t ∈ Γ.paramDomain := by simp [paramDomain_def, hc]
      have hnn1 : 0 ≤ Γ.angle Γ.length - Γ.angle u :=
        sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn (hdom _) (hdom _) huL.le)
      have hnn2 : 0 ≤ Γ.angle (v - Γ.length) - Γ.angle 0 :=
        sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn (hdom _) (hdom _) (by linarith))
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1
      have hper0 := Γ.periodic_angle hc 0
      rw [zero_add] at hper0
      have hperv := Γ.periodic_angle hc (v - Γ.length)
      rw [sub_add_cancel] at hperv
      linarith
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have habI : Set.Icc a b ⊆ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using hsub
    have ha0 : 0 ≤ a := (habI ⟨le_rfl, hab⟩).1
    have hbL : b ≤ Γ.length := (habI ⟨hab, le_rfl⟩).2
    rw [turningMeasure_image_eq_paramTurningMeasure Γ habI isCompact_Icc,
      Γ.paramTurningMeasure_Icc ha0 hab hbL]

/-- Measure form of `doubling_local_comparison_subarcs` for `[a', b'] ⊆ [a, b] ⊆ Γ.paramDomain`
with `b - a ≤ r_*` and `b' - a' ≥ c (b - a)` (including wrap-around subarcs of closed curves). -/
lemma doubling_local_comparison_subarcs_measure {D c : ℝ} (hD1 : 1 ≤ D)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ c_dbl > 0, ∀ (Γ : ConvexPlanarCurve), Γ.IsLocallyDoubling D →
      ∀ {a b a' b' : ℝ},
        Set.Icc a b ⊆ Γ.paramDomain → a ≤ a' → a' ≤ b' → b' ≤ b →
        b - a ≤ Γ.structuralRadius → c * (b - a) ≤ b' - a' →
        ENNReal.ofReal c_dbl * Γ.turningMeasure (Γ.pos '' Set.Icc a b) ≤
          Γ.turningMeasure (Γ.pos '' Set.Icc a' b') := by
  obtain ⟨c_dbl, hc_pos, hsub_ang⟩ := doubling_local_comparison_subarcs hD1 hc0 hc1
  refine ⟨c_dbl, hc_pos, fun Γ hD {a b a' b'} hsub haa' ha'b' hb'b hlen hfrac ↦ ?_⟩
  have hab : a ≤ b := haa'.trans (ha'b'.trans hb'b)
  have hlen_ab : b - a < Γ.length := by
    linarith [Γ.structuralRadius_pos, Γ.eight_mul_structuralRadius_le]
  have hlen_a'b' : b' - a' < Γ.length := by linarith
  have hsub' : Set.Icc a' b' ⊆ Γ.paramDomain := (Set.Icc_subset_Icc haa' hb'b).trans hsub
  rw [turningMeasure_image_Icc_eq Γ hsub hab hlen_ab,
    turningMeasure_image_Icc_eq Γ hsub' ha'b' hlen_a'b',
    ← ENNReal.ofReal_mul hc_pos.le]
  exact ENNReal.ofReal_le_ofReal (hsub_ang Γ hD hsub haa' ha'b' hb'b hlen hfrac)

/-! ### 5. Slow Variation of Terminal Scale and Cutoff (`lem:slow-variation`) -/

section

variable (Γ : ConvexPlanarCurve)

/-- Lemma `lem:slow-variation`: under local doubling, if `d_Γ(ξ, ξ') ≤ A r_R(ξ)` for `A ≥ 1` and
`R ≥ 1`, then `r_R(ξ') ≍_{Γ, D, A} r_R(ξ)` and `ρ_R(ξ') ≍_{Γ, D, A} ρ_R(ξ)`. -/
lemma slow_variation_terminalScale {D A : ℝ} (hD : Γ.IsLocallyDoubling D) (hA : 1 ≤ A) :
    ∃ C > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ ξ ∈ Γ.carrier, ∀ ξ' ∈ Γ.carrier,
      Γ.intrinsicDist ξ ξ' ≤ A * Γ.terminalScale R ξ →
      (C⁻¹ * Γ.terminalScale R ξ ≤ Γ.terminalScale R ξ' ∧
        Γ.terminalScale R ξ' ≤ C * Γ.terminalScale R ξ) ∧
      (C⁻¹ * Γ.terminalCutoff R ξ ≤ Γ.terminalCutoff R ξ' ∧
        Γ.terminalCutoff R ξ' ≤ C * Γ.terminalCutoff R ξ) := by
  have hD1 : 1 ≤ D := (Γ.isLocallyDoubling_iff D).mp hD |>.1
  have hA1pos : 0 < A + 1 := by linarith
  set rA := Γ.structuralRadius / (A + 1)
  have hrA_pos : 0 < rA := div_pos Γ.structuralRadius_pos hA1pos
  have hrA_le : rA ≤ Γ.structuralRadius := div_le_self Γ.structuralRadius_pos.le (by linarith)
  obtain ⟨mA, hmA_pos, hmA⟩ :=
    Γ.exists_pos_le_terminalProd hrA_pos (by linarith [Γ.structuralRadius_pos])
  set RA := max Γ.terminalThreshold mA⁻¹
  have hRA_geT : Γ.terminalThreshold ≤ RA := le_max_left _ _
  have hRA_pos : 0 < RA := lt_of_lt_of_le (by linarith [Γ.one_le_terminalThreshold]) hRA_geT
  set kA := ⌈Real.logb 2 (A + 1)⌉₊
  have hDk_pos : 0 < D ^ kA := pow_pos (by linarith) kA
  set M := (Γ.turningMeasure Set.univ).toReal
  have hMpos : 0 < M := by
    have h0 : Γ.pos 0 ∈ Γ.carrier := by
      rw [carrier_def]; exact ⟨0, ⟨le_rfl, Γ.length_pos.le⟩, rfl⟩
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (Γ.turningMeasure_intrinsicBall_pos_of_pos h0 Γ.structuralRadius_pos)
        (measure_mono (Set.subset_univ _))).ne' (Γ.turningMeasure_ne_top _)
  set C := max (max (A + 1) (D ^ kA)) (max 1 (RA * M * Γ.structuralRadius))
  have hC1 : 1 ≤ C := (le_max_left 1 _).trans (le_max_right _ _)
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, fun {R} hR1 ξ hξ ξ' hξ' hdist ↦ ?_⟩
  set r := Γ.terminalScale R ξ
  set r' := Γ.terminalScale R ξ'
  have hr_pos : 0 < r := Γ.terminalScale_pos R hξ
  have hr'_pos : 0 < r' := Γ.terminalScale_pos R hξ'
  have hscale : C⁻¹ * r ≤ r' ∧ r' ≤ C * r := by
    rcases le_or_gt RA R with hlarge | hsmall
    · have hR_geT : Γ.terminalThreshold ≤ R := hRA_geT.trans hlarge
      have hsmall_r : (A + 1) * r ≤ Γ.structuralRadius := by
        have h1 : Γ.terminalProd ξ r ≤ Γ.terminalProd ξ rA := by
          rw [Γ.terminalProd_terminalScale_eq hR_geT hξ]
          calc R⁻¹ ≤ RA⁻¹ := inv_anti₀ hRA_pos hlarge
            _ ≤ mA := by
              have hle : mA⁻¹ ≤ RA := le_max_right _ _
              simpa using (inv_le_comm₀ hRA_pos hmA_pos).mpr hle
            _ ≤ Γ.terminalProd ξ rA := hmA ξ hξ
        have hle_rA : r ≤ rA := by
          by_contra hgt
          push Not at hgt
          have hlt := Γ.strictMonoOn_terminalProd hξ
            ⟨hrA_pos.le, by linarith [Γ.structuralRadius_pos]⟩
            ⟨hr_pos.le, (Γ.terminalScale_le_structuralRadius R hξ).trans
              (by linarith [Γ.structuralRadius_pos])⟩ hgt
          dsimp only at hlt; linarith
        have := (le_div_iff₀ hA1pos).mp hle_rA
        linarith
      have hupper : r' ≤ (A + 1) * r := by
        have hsub : Γ.intrinsicBall ξ r ⊆ Γ.intrinsicBall ξ' ((A + 1) * r) := by
          have := Γ.intrinsicBall_subset_of_dist_le (r := r) hdist
          rwa [show r + A * r = (A + 1) * r by ring] at this
        have hprod_le : Γ.terminalProd ξ' r' ≤ Γ.terminalProd ξ' ((A + 1) * r) := by
          rw [Γ.terminalProd_terminalScale_eq hR_geT hξ',
            ← Γ.terminalProd_terminalScale_eq hR_geT hξ, terminalProd_def, terminalProd_def]
          have hmu := ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) (measure_mono hsub)
          calc r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal
              ≤ (A + 1) * r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
                mul_le_mul_of_nonneg_right (by nlinarith) ENNReal.toReal_nonneg
            _ ≤ (A + 1) * r * (Γ.turningMeasure (Γ.intrinsicBall ξ' ((A + 1) * r))).toReal :=
                mul_le_mul_of_nonneg_left hmu (by positivity)
        by_contra hgt
        push Not at hgt
        have hlt := Γ.strictMonoOn_terminalProd hξ'
          ⟨by positivity, hsmall_r.trans (by linarith [Γ.structuralRadius_pos])⟩
          ⟨hr'_pos.le, (Γ.terminalScale_le_structuralRadius R hξ').trans
            (by linarith [Γ.structuralRadius_pos])⟩ hgt
        dsimp only at hlt; linarith
      have hlower : (D ^ kA)⁻¹ * r ≤ r' := by
        set cA := (D ^ kA)⁻¹
        have hcA_pos : 0 < cA := inv_pos.mpr hDk_pos
        have hcA_le1 : cA ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
        have h2k_ge : A + 1 ≤ (2 : ℝ) ^ kA := le_two_pow_ceil_logb (by linarith)
        have h2k_bd : (2 : ℝ) ^ kA * r ≤ 4 * Γ.structuralRadius := by
          have := two_pow_ceil_logb_lt (show 1 ≤ A + 1 by linarith)
          nlinarith
        have hsub : Γ.intrinsicBall ξ' (cA * r) ⊆ Γ.intrinsicBall ξ ((2 : ℝ) ^ kA * r) := by
          have h1 : Γ.intrinsicBall ξ' (cA * r) ⊆ Γ.intrinsicBall ξ (cA * r + A * r) :=
            Γ.intrinsicBall_subset_of_dist_le (by rw [Γ.intrinsicDist_comm]; exact hdist)
          exact h1.trans (Γ.intrinsicBall_mono (by nlinarith))
        have hmu_enn : Γ.turningMeasure (Γ.intrinsicBall ξ' (cA * r)) ≤
            ENNReal.ofReal (D ^ kA) * Γ.turningMeasure (Γ.intrinsicBall ξ r) :=
          (measure_mono hsub).trans (Γ.turningMeasure_ball_le_pow_doubling hD hξ hr_pos kA h2k_bd)
        have hmu_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Γ.turningMeasure_ne_top _)) hmu_enn
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDk_pos.le] at hmu_real
        have hprod_le : Γ.terminalProd ξ' (cA * r) ≤ Γ.terminalProd ξ' r' := by
          rw [Γ.terminalProd_terminalScale_eq hR_geT hξ',
            ← Γ.terminalProd_terminalScale_eq hR_geT hξ, terminalProd_def, terminalProd_def]
          calc cA * r * (Γ.turningMeasure (Γ.intrinsicBall ξ' (cA * r))).toReal
              ≤ cA * r * (D ^ kA * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal) :=
                mul_le_mul_of_nonneg_left hmu_real (by positivity)
            _ = (cA * D ^ kA) * (r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal) := by ring
            _ = r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by
                rw [inv_mul_cancel₀ hDk_pos.ne', one_mul]
        by_contra hlt'
        push Not at hlt'
        have hlt := Γ.strictMonoOn_terminalProd hξ'
          ⟨hr'_pos.le, (Γ.terminalScale_le_structuralRadius R hξ').trans
            (by linarith [Γ.structuralRadius_pos])⟩
          ⟨by positivity, (mul_le_of_le_one_left hr_pos.le hcA_le1).trans
            ((Γ.terminalScale_le_structuralRadius R hξ).trans
              (by linarith [Γ.structuralRadius_pos]))⟩ hlt'
        dsimp only at hlt; linarith
      have hC_A1 : A + 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      have hC_Dk : D ^ kA ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      refine ⟨?_, hupper.trans (mul_le_mul_of_nonneg_right hC_A1 hr_pos.le)⟩
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ hDk_pos hC_Dk) hr_pos.le).trans hlower
    · have hmax_le : max R Γ.terminalThreshold ≤ RA := max_le hsmall.le hRA_geT
      have hlb : ∀ ζ ∈ Γ.carrier, (RA * M)⁻¹ ≤ Γ.terminalScale R ζ := fun ζ hζ ↦
        (inv_anti₀ (mul_pos (lt_of_lt_of_le (by linarith [Γ.one_le_terminalThreshold])
          (le_max_right R _)) hMpos) (mul_le_mul_of_nonneg_right hmax_le hMpos.le)).trans
          (Γ.terminalScale_ge_inv_mul R hζ)
      have hC_bd : RA * M * Γ.structuralRadius ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      have hr_lb := hlb ξ hξ
      have hr'_lb := hlb ξ' hξ'
      have hr_ub := Γ.terminalScale_le_structuralRadius R hξ
      have hr'_ub := Γ.terminalScale_le_structuralRadius R hξ'
      have hRAM_pos : 0 < RA * M := mul_pos hRA_pos hMpos
      refine ⟨?_, ?_⟩
      · have hle : C⁻¹ * Γ.structuralRadius ≤ (RA * M)⁻¹ := by
          rw [inv_mul_eq_div, div_le_iff₀ hCpos, mul_comm, ← div_eq_mul_inv,
            le_div_iff₀ hRAM_pos]; linarith
        exact (mul_le_mul_of_nonneg_left hr_ub (inv_nonneg.mpr hCpos.le)).trans (hle.trans hr'_lb)
      · have hle : Γ.structuralRadius ≤ C * (RA * M)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hRAM_pos]; linarith
        exact hr'_ub.trans (hle.trans (mul_le_mul_of_nonneg_left hr_lb hCpos.le))
  refine ⟨hscale, ?_⟩
  have hRpos : 0 < R := by linarith
  have hinv_pos : 0 < R⁻¹ := inv_pos.mpr hRpos
  rw [terminalCutoff_def, terminalCutoff_def]
  refine ⟨?_, ?_⟩
  · have h1 : R⁻¹ / (C * r) ≤ R⁻¹ / r' :=
      div_le_div_of_nonneg_left hinv_pos.le hr'_pos hscale.2
    have heq : C⁻¹ * (R⁻¹ / r) = R⁻¹ / (C * r) := by field_simp [hCpos.ne', hr_pos.ne']
    exact heq.le.trans h1
  · have h1 : R⁻¹ / r' ≤ R⁻¹ / (C⁻¹ * r) :=
      div_le_div_of_nonneg_left hinv_pos.le (mul_pos (inv_pos.mpr hCpos) hr_pos) hscale.1
    have heq : R⁻¹ / (C⁻¹ * r) = C * (R⁻¹ / r) := by field_simp [hCpos.ne', hr_pos.ne']
    exact h1.trans heq.le

end

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
