/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.Comparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Preliminary A Priori Bounds and Hyperbolic Barrier Profile

Global density bounds, exponential radius bounds, positive outer-radius persistence `s(t) > ε`
for all `t ≥ 0`, exponential transient decay time `T₁`, and the hyperbolic comparison barrier
`v(r, t)` used in the survival analysis.

## Main declarations

* `Papers.arxiv_2607_05610.radial_solution_bounds`: invariant bounds
  `\Gamma u_B / \lambda \le u(r, t) \le \overline u` on `[\varepsilon, s(t)]` for all `t \ge 0`.
* `Papers.arxiv_2607_05610.eps_lt_radius`, `Papers.arxiv_2607_05610.radius_deriv_bounds`,
  `Papers.arxiv_2607_05610.radius_exp_bounds`: global persistence `s(t) > \varepsilon`,
  velocity bounds `-\mu(\widetilde u - \Gamma u_B / \lambda)(s(t) - \varepsilon) \le \dot s(t) \le
  \mu(\overline u - \widetilde u)(s(t) - \varepsilon)`, and exponential radius bounds.
* `Papers.arxiv_2607_05610.decayAux`, `Papers.arxiv_2607_05610.thresholdTimeT1`,
  `Papers.arxiv_2607_05610.sub_decayAux_pos`: transient exponential bound
  `\gamma(t) = \overline u e^{-\lambda(t - T_0)/\kappa}` and threshold `T_1 > T_0`.
* `Papers.arxiv_2607_05610.survivalBarrierV`, `Papers.arxiv_2607_05610.survivalBarrierV_ode`:
  hyperbolic barrier `v(r, t)` solving `\partial_r^2 v - M^2 v + M^2 \Gamma u_B / \lambda = 0`
  with Dirichlet boundary values `v(\varepsilon, t) = \underline u` and `v(s(t), t) = \overline u`.

## Source correspondence

* **Section 3 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: `\label{lemma0<u<utilde}`,
  and `\label{vdefinition}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Local-in-time invariant region and bootstrap to global `s(t) > ε` -/

/-- Density bounds `\Gamma u_B / \lambda \le u(r, t) \le \overline u` on any initial time interval
`[0, T]` along which `s(t) > \varepsilon`. -/
private theorem radial_solution_bounds_on_Icc {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {T : ℝ} (hT : 0 ≤ T) (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t ∧ u r t ≤ P.uOver := by
  have hs_cont : ContinuousOn s (Icc 0 T) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} := by
    refine hsol.continuousOn_u.mono ?_
    intro p hp
    exact ⟨hp.1.1, hs_gt p.2 hp.1, hp.2.1, hp.2.2⟩
  have hlower : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t :=
    parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
      (c := fun _ _ ↦ P.lam) (v := fun _ _ ↦ P.equilDensity) (u := u)
      hT hsol.κ_pos hs_cont (fun _ _ _ _ ↦ P.lam_pos.le)
      continuousOn_const hu_cont
      (fun r hr ↦ by rw [hsol.ic_eq r hr]; exact (hinit r hr).1)
      (fun t ht ↦ by
        have hst : P.ε < s t := hs_gt t ⟨ht.1.le, ht.2⟩
        rw [hsol.bc_inner t ht.1.le hst, hsol.bc_outer t ht.1.le hst]
        exact ⟨(hsurv.1.trans hsurv.2.1).le,
          ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2).le⟩)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun t ht r hr ↦
        (hsol.contDiffAt_r_two t ht.1 r hr).differentiableAt (by norm_num))
      (fun _ _ _ _ ↦ by rw [deriv_const']; exact differentiableAt_const _)
      (fun t ht r hr ↦
        ((hsol.contDiffAt_r_two t ht.1 r hr).derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num))
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun t ht r hr ↦ hsol.differentiableAt_t t ht.1 r hr)
      (fun t ht r hr ↦ by
        simp only [deriv_const', mul_zero, sub_self, zero_add]
        have hpde := hsol.pde_eq t ht.1 r hr
        have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
          rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
        linarith)
  have hupper : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t), u r t ≤ P.uOver :=
    parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
      (c := fun _ _ ↦ P.lam) (v := u) (u := fun _ _ ↦ P.uOver)
      hT hsol.κ_pos hs_cont (fun _ _ _ _ ↦ P.lam_pos.le)
      hu_cont continuousOn_const
      (fun r hr ↦ by rw [hsol.ic_eq r hr]; exact (hinit r hr).2)
      (fun t ht ↦ by
        have hst : P.ε < s t := hs_gt t ⟨ht.1.le, ht.2⟩
        rw [hsol.bc_inner t ht.1.le hst, hsol.bc_outer t ht.1.le hst]
        exact ⟨hsurv.2.2.le, le_rfl⟩)
      (fun t ht r hr ↦
        (hsol.contDiffAt_r_two t ht.1 r hr).differentiableAt (by norm_num))
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun t ht r hr ↦
        ((hsol.contDiffAt_r_two t ht.1 r hr).derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num))
      (fun _ _ _ _ ↦ by rw [deriv_const']; exact differentiableAt_const _)
      (fun t ht r hr ↦ hsol.differentiableAt_t t ht.1 r hr)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun t ht r hr ↦ by
        simp only [deriv_const', mul_zero, sub_self, zero_add]
        have hpde := hsol.pde_eq t ht.1 r hr
        have hgt : P.Γ * P.uB < P.lam * P.uOver := by
          have h1 := hsurv.uOver_sub_equilDensity_pos
          rw [AngiogenesisParams.equilDensity_def] at h1
          have h2 := (div_lt_iff₀ P.lam_pos).mp (sub_pos.mp h1)
          linarith
        linarith)
  exact fun t ht r hr ↦ ⟨hlower t ht r hr, hupper t ht r hr⟩

/-- Velocity bounds on `[0, T]` when `s > \varepsilon` on `[0, T]`. -/
private theorem radius_deriv_bounds_on_Icc {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {T : ℝ} (hT : 0 ≤ T) (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) :
    ∀ t ∈ Icc 0 T,
      -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ derivWithin s (Ici 0) t ∧
      derivWithin s (Ici 0) t ≤ P.μ * (P.uOver - P.uTilde) * (s t - P.ε) := by
  have hbnds := radial_solution_bounds_on_Icc hsurv hinit hsol hT hs_gt
  intro t ht
  have hst : P.ε < s t := hs_gt t ht
  have hs_pos : 0 < s t := P.ε_pos.trans hst
  have hs_sq_pos : 0 < s t ^ 2 := sq_pos_of_pos hs_pos
  have hfb := hsol.free_boundary t ht.1
  rw [max_eq_left hst.le] at hfb
  have hcont_u : ContinuousOn (fun r ↦ u r t) (Icc P.ε (s t)) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨ht.1, hst, hr.1, hr.2⟩
  have hcont_int : ContinuousOn (fun r ↦ (u r t - P.uTilde) * r ^ 2) (Icc P.ε (s t)) :=
    (hcont_u.sub continuousOn_const).mul (continuous_pow 2).continuousOn
  have hint_lo : -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
      ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 := by
    calc
      -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3)
        = ∫ r in P.ε..(s t), -(P.uTilde - P.equilDensity) * r ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
      _ ≤ ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 := by
          refine intervalIntegral.integral_mono_on hst.le
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t))
            (uIcc_of_le hst.le ▸ hcont_int).intervalIntegrable fun r hr ↦ ?_
          exact mul_le_mul_of_nonneg_right (by linarith [(hbnds t ht r hr).1]) (sq_nonneg r)
  have hint_hi : (∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2) ≤
      (P.uOver - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) := by
    calc
      ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2
        ≤ ∫ r in P.ε..(s t), (P.uOver - P.uTilde) * r ^ 2 := by
          refine intervalIntegral.integral_mono_on hst.le
            (uIcc_of_le hst.le ▸ hcont_int).intervalIntegrable
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t))
            fun r hr ↦ ?_
          exact mul_le_mul_of_nonneg_right (by linarith [(hbnds t ht r hr).2]) (sq_nonneg r)
      _ = (P.uOver - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hquad_pos : 0 < s t ^ 2 + s t * P.ε + P.ε ^ 2 := by nlinarith [P.ε_pos, hs_pos]
  have hquad_le : s t ^ 2 + s t * P.ε + P.ε ^ 2 ≤ 3 * s t ^ 2 := by nlinarith [P.ε_pos, hst]
  have hcube_eq : (s t ^ 3 - P.ε ^ 3) / 3 =
      (s t - P.ε) * ((s t ^ 2 + s t * P.ε + P.ε ^ 2) / 3) := by ring
  have hpos_sub : 0 < s t - P.ε := sub_pos.mpr hst
  have hfac_nonneg : 0 ≤ (s t ^ 2 + s t * P.ε + P.ε ^ 2) / 3 := by positivity
  have hfac_le : (s t ^ 2 + s t * P.ε + P.ε ^ 2) / 3 ≤ s t ^ 2 := by linarith
  constructor
  · have hsub := hsurv.uTilde_sub_equilDensity_pos
    have hcube_le : (s t ^ 3 - P.ε ^ 3) / 3 ≤ (s t - P.ε) * s t ^ 2 := by
      rw [hcube_eq]
      exact mul_le_mul_of_nonneg_left hfac_le hpos_sub.le
    have h1 : -(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2) ≤
        -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) := by nlinarith
    have h2 : -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) * s t ^ 2 ≤
        s t ^ 2 * derivWithin s (Ici 0) t := by
      rw [hfb]
      have hμ := P.μ_pos
      have hprod : -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) * s t ^ 2 =
          P.μ * (-(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2)) := by ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_left (h1.trans hint_lo) hμ.le
    exact le_of_mul_le_mul_right (by linarith) hs_sq_pos
  · have hsub := hsurv.uOver_sub_uTilde_pos
    have hcube_le : (s t ^ 3 - P.ε ^ 3) / 3 ≤ (s t - P.ε) * s t ^ 2 := by
      rw [hcube_eq]
      exact mul_le_mul_of_nonneg_left hfac_le hpos_sub.le
    have h1 : (P.uOver - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
        (P.uOver - P.uTilde) * ((s t - P.ε) * s t ^ 2) := by nlinarith
    have h2 : s t ^ 2 * derivWithin s (Ici 0) t ≤
        P.μ * (P.uOver - P.uTilde) * (s t - P.ε) * s t ^ 2 := by
      rw [hfb]
      have hμ := P.μ_pos
      have hprod : P.μ * (P.uOver - P.uTilde) * (s t - P.ε) * s t ^ 2 =
          P.μ * ((P.uOver - P.uTilde) * ((s t - P.ε) * s t ^ 2)) := by ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_left (hint_hi.trans h1) hμ.le
    exact le_of_mul_le_mul_right (by linarith) hs_sq_pos

/-- Exponential radius bounds on `[0, T]` when `s > \varepsilon` on `[0, T]`. -/
private theorem radius_exp_bounds_on_Icc {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {T : ℝ} (hT : 0 ≤ T) (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) :
    ∀ t ∈ Icc 0 T,
      (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * t) + P.ε ≤ s t ∧
      s t ≤ (s 0 - P.ε) * Real.exp (P.μ * (P.uOver - P.uTilde) * t) + P.ε := by
  have hderiv := radius_deriv_bounds_on_Icc hsurv hinit hsol hT hs_gt
  have hs_diff : ∀ t ∈ Icc 0 T, DifferentiableWithinAt ℝ s (Ici 0) t := fun t ht ↦
    hsol.contDiffOn_s.differentiableOn one_ne_zero t ht.1
  set a := P.μ * (P.uTilde - P.equilDensity)
  set b := P.μ * (P.uOver - P.uTilde)
  have hlower_mono : MonotoneOn (fun t ↦ (s t - P.ε) * Real.exp (a * t)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) ?_ ?_ ?_
      (f' := fun t ↦ (derivWithin s (Ici 0) t + a * (s t - P.ε)) * Real.exp (a * t))
    · exact ((hsol.continuousOn_s.mono Icc_subset_Ici_self).sub continuousOn_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Icc]
      intro t ht
      have hdt : HasDerivWithinAt s (derivWithin s (Ici 0) t) (Icc 0 T) t :=
        ((hs_diff t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).mono Icc_subset_Ici_self
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (a * τ)) (Real.exp (a * t) * a) (Icc 0 T) t :=
        (((hasDerivAt_id' t).const_mul a).exp.congr_deriv (by ring)).hasDerivWithinAt
      exact (((hdt.sub_const P.ε).mul hexp).congr_deriv (by dsimp only [a]; ring)).mono
        Ioo_subset_Icc_self
    · rw [interior_Icc]
      intro t ht
      have hd1 := (hderiv t (Ioo_subset_Icc_self ht)).1
      have hexp_pos : 0 < Real.exp (a * t) := Real.exp_pos _
      dsimp only [a] at hd1 ⊢
      nlinarith
  have hupper_anti : AntitoneOn (fun t ↦ (s t - P.ε) * Real.exp (-b * t)) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) ?_ ?_ ?_
      (f' := fun t ↦ (derivWithin s (Ici 0) t - b * (s t - P.ε)) * Real.exp (-b * t))
    · exact ((hsol.continuousOn_s.mono Icc_subset_Ici_self).sub continuousOn_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Icc]
      intro t ht
      have hdt : HasDerivWithinAt s (derivWithin s (Ici 0) t) (Icc 0 T) t :=
        ((hs_diff t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).mono Icc_subset_Ici_self
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-b * τ))
          (Real.exp (-b * t) * (-b)) (Icc 0 T) t :=
        (((hasDerivAt_id' t).const_mul (-b)).exp.congr_deriv (by ring)).hasDerivWithinAt
      exact (((hdt.sub_const P.ε).mul hexp).congr_deriv (by dsimp only [b]; ring)).mono
        Ioo_subset_Icc_self
    · rw [interior_Icc]
      intro t ht
      have hd2 := (hderiv t (Ioo_subset_Icc_self ht)).2
      have hexp_pos : 0 < Real.exp (-b * t) := Real.exp_pos _
      dsimp only [b] at hd2 ⊢
      nlinarith
  intro t ht
  constructor
  · have h0 := hlower_mono ⟨le_rfl, hT⟩ ht ht.1
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-(a * t))).le
    have hcancel : (s t - P.ε) * Real.exp (a * t) * Real.exp (-(a * t)) = s t - P.ε := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have harg : -(a * t) = -P.μ * (P.uTilde - P.equilDensity) * t := by
      dsimp only [a]; ring
    rw [hcancel, harg] at hmul
    linarith
  · have h0 := hupper_anti ⟨le_rfl, hT⟩ ht ht.1
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (b * t)).le
    have hcancel : (s t - P.ε) * Real.exp (-b * t) * Real.exp (b * t) = s t - P.ε := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have harg : b * t = P.μ * (P.uOver - P.uTilde) * t := rfl
    rw [hcancel, harg] at hmul
    linarith

/-! ### Global persistence `s(t) > ε`, density bounds, and radius bounds -/

/-- Global persistence of the active tumor shell: for every classical radial solution under
`P.HasSurvivalRegime` and `P.HasInitialBounds (s 0) u₀`, `s(t) > \varepsilon` for all
`t \ge 0`. -/
theorem eps_lt_radius {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    ∀ t ≥ 0, P.ε < s t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad_nonneg, hs_bad⟩ := hnot
  let Z : Set ℝ := {t | 0 ≤ t ∧ s t ≤ P.ε}
  have hZ_closed : IsClosed Z :=
    isClosed_Ici.isClosed_le hsol.continuousOn_s continuousOn_const
  have hZ_ne : Z.Nonempty := ⟨t_bad, ht_bad_nonneg, hs_bad⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
  set tStar := sInf Z
  have htStar_mem : tStar ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1 with heq | hlt
    · exfalso
      have h0 := htStar_mem.2
      rw [← heq] at h0
      linarith [hsol.ε_lt_s_zero]
    · exact hlt
  have hbefore : ∀ τ ∈ Ico 0 tStar, P.ε < s τ := by
    intro τ hτ
    by_contra hle
    push Not at hle
    have hge : tStar ≤ τ := csInf_le hZ_bdd ⟨hτ.1, hle⟩
    linarith [hτ.2]
  have hlower_Ico : ∀ τ ∈ Ico 0 tStar,
      (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * τ) + P.ε ≤ s τ := by
    intro τ hτ
    exact (radius_exp_bounds_on_Icc hsurv hinit hsol hτ.1
      (fun θ hθ ↦ hbefore θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hτ.2⟩) τ ⟨hτ.1, le_rfl⟩).1
  have hlim_lhs : Tendsto
      (fun τ ↦ (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * τ) + P.ε)
      (𝓝[<] tStar)
      (𝓝 ((s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * tStar) + P.ε)) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_rhs : Tendsto s (𝓝[<] tStar) (𝓝 (s tStar)) := by
    have hc : ContinuousWithinAt s (Ici 0) tStar := hsol.continuousOn_s tStar htStar_mem.1
    refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ
    exact hτ.1.le
  have hev : (fun τ ↦ (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * τ) + P.ε)
      ≤ᶠ[𝓝[<] tStar] s := by
    filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ
    exact hlower_Ico τ ⟨hτ.1.le, hτ.2⟩
  have hlim_le := tendsto_le_of_eventuallyLE hlim_lhs hlim_rhs hev
  have hpos_term : 0 < (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * tStar) :=
    mul_pos (sub_pos.mpr hsol.ε_lt_s_zero) (Real.exp_pos _)
  linarith [htStar_mem.2]

/-- Invariant density bounds `\Gamma u_B / \lambda \le u(r, t) \le \overline u` for all `t \ge 0`
and `\varepsilon \le r \le s(t)`. -/
theorem radial_solution_bounds {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    ∀ t ≥ 0, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t ∧ u r t ≤ P.uOver := by
  have hs_gt := eps_lt_radius hsurv hinit hsol
  intro t ht r hr
  exact radial_solution_bounds_on_Icc hsurv hinit hsol ht
    (fun τ hτ ↦ hs_gt τ hτ.1) t ⟨ht, le_rfl⟩ r hr

/-- Velocity bounds `-\mu(\widetilde u - \Gamma u_B / \lambda)(s(t) - \varepsilon) \le \dot s(t) \le
\mu(\overline u - \widetilde u)(s(t) - \varepsilon)` for all `t > 0`. -/
theorem radius_deriv_bounds {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    ∀ t > 0,
      -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ deriv s t ∧
      deriv s t ≤ P.μ * (P.uOver - P.uTilde) * (s t - P.ε) := by
  have hs_gt := eps_lt_radius hsurv hinit hsol
  intro t ht
  rw [← hsol.derivWithin_s_eq_deriv ht]
  exact radius_deriv_bounds_on_Icc hsurv hinit hsol ht.le
    (fun τ hτ ↦ hs_gt τ hτ.1) t ⟨ht.le, le_rfl⟩

/-- Global exponential lower and upper bounds for `s(t)`. -/
theorem radius_exp_bounds {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    ∀ t ≥ 0,
      (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * t) + P.ε ≤ s t ∧
      s t ≤ (s 0 - P.ε) * Real.exp (P.μ * (P.uOver - P.uTilde) * t) + P.ε := by
  have hs_gt := eps_lt_radius hsurv hinit hsol
  intro t ht
  exact radius_exp_bounds_on_Icc hsurv hinit hsol ht
    (fun τ hτ ↦ hs_gt τ hτ.1) t ⟨ht, le_rfl⟩

/-! ### Exponential decay barrier `\gamma(t)` and threshold time `T_1` (Lemma `\label{lemmaT1}`) -/

/-- Auxiliary exponential decay function
`\gamma(t) = \overline u e^{-\lambda(t - T_0) / \kappa}`. -/
def decayAux (P : AngiogenesisParams) (κ T₀ t : ℝ) : ℝ :=
  P.uOver * Real.exp (-P.lam * (t - T₀) / κ)

/-- Explicit formula for `decayAux`. -/
theorem decayAux_def (P : AngiogenesisParams) (κ T₀ t : ℝ) :
    decayAux P κ T₀ t = P.uOver * Real.exp (-P.lam * (t - T₀) / κ) := rfl

/-- Initial value `\gamma(T_0) = \overline u`. -/
@[simp]
theorem decayAux_self (P : AngiogenesisParams) (κ T₀ : ℝ) :
    decayAux P κ T₀ T₀ = P.uOver := by
  simp [decayAux]

/-- Positivity of `\gamma(t)`. -/
theorem decayAux_pos (P : AngiogenesisParams) (κ T₀ t : ℝ) :
    0 < decayAux P κ T₀ t :=
  mul_pos P.uOver_pos (Real.exp_pos _)

/-- Exponential ODE `\kappa \dot\gamma(t) + \lambda \gamma(t) = 0`. -/
theorem decayAux_ode (P : AngiogenesisParams) {κ : ℝ} (hκ : κ ≠ 0) (T₀ t : ℝ) :
    κ * deriv (decayAux P κ T₀) t + P.lam * decayAux P κ T₀ t = 0 := by
  have hd : HasDerivAt (decayAux P κ T₀)
      (P.uOver * (Real.exp (-P.lam * (t - T₀) / κ) * (-P.lam / κ))) t := by
    unfold decayAux
    have hlin : HasDerivAt (fun τ ↦ -P.lam * (τ - T₀) / κ) (-P.lam / κ) t := by
      refine (((hasDerivAt_id' t).sub_const T₀).const_mul (-P.lam) |>.div_const κ).congr_deriv ?_
      ring
    exact ((Real.hasDerivAt_exp (-P.lam * (t - T₀) / κ)).comp t hlin).const_mul P.uOver
  rw [hd.deriv, decayAux_def]
  field_simp [hκ]
  ring

/-- Threshold time
`T_1 := T_0 - (\kappa / \lambda) \log((\underline u - \widetilde u) / \overline u)`. -/
def thresholdTimeT1 (P : AngiogenesisParams) (κ T₀ : ℝ) : ℝ :=
  T₀ - (κ / P.lam) * Real.log ((P.uUnder - P.uTilde) / P.uOver)

/-- Explicit formula for `thresholdTimeT1`. -/
theorem thresholdTimeT1_def (P : AngiogenesisParams) (κ T₀ : ℝ) :
    thresholdTimeT1 P κ T₀ =
      T₀ - (κ / P.lam) * Real.log ((P.uUnder - P.uTilde) / P.uOver) := rfl

/-- Strictly positive delay `T_0 < T_1` when `\kappa > 0` and
`\widetilde u < \underline u < \overline u`. -/
theorem lt_thresholdTimeT1 (P : AngiogenesisParams) (hbnd : P.HasBoundaryOrder)
    {κ : ℝ} (hκ : 0 < κ) (T₀ : ℝ) :
    T₀ < thresholdTimeT1 P κ T₀ := by
  rw [thresholdTimeT1_def]
  have hnum : 0 < P.uUnder - P.uTilde := sub_pos.mpr hbnd.1
  have hlt1 : (P.uUnder - P.uTilde) / P.uOver < 1 :=
    (div_lt_one P.uOver_pos).mpr (by linarith [hbnd.1, hbnd.2, P.uTilde_pos])
  have hlog : Real.log ((P.uUnder - P.uTilde) / P.uOver) < 0 :=
    Real.log_neg (div_pos hnum P.uOver_pos) hlt1
  have hmul : (κ / P.lam) * Real.log ((P.uUnder - P.uTilde) / P.uOver) < 0 :=
    mul_neg_of_pos_of_neg (div_pos hκ P.lam_pos) hlog
  linarith

/-- For all `t > T_1`, `\underline u - \widetilde u - \gamma(t) > 0`. -/
theorem sub_decayAux_pos (P : AngiogenesisParams) (hbnd : P.HasBoundaryOrder)
    {κ : ℝ} (hκ : 0 < κ) (T₀ : ℝ) {t : ℝ} (ht : thresholdTimeT1 P κ T₀ < t) :
    0 < P.uUnder - P.uTilde - decayAux P κ T₀ t := by
  rw [thresholdTimeT1_def] at ht
  have hnum : 0 < P.uUnder - P.uTilde := sub_pos.mpr hbnd.1
  have hratio_pos : 0 < (P.uUnder - P.uTilde) / P.uOver := div_pos hnum P.uOver_pos
  have h1 : -(κ / P.lam) * Real.log ((P.uUnder - P.uTilde) / P.uOver) < t - T₀ := by linarith
  have h2 : -Real.log ((P.uUnder - P.uTilde) / P.uOver) < P.lam * (t - T₀) / κ := by
    have hmul := mul_lt_mul_of_pos_left h1 (div_pos P.lam_pos hκ)
    have hcancel : (P.lam / κ) * (-(κ / P.lam) * Real.log ((P.uUnder - P.uTilde) / P.uOver)) =
        -Real.log ((P.uUnder - P.uTilde) / P.uOver) := by
      field_simp [hκ.ne', P.lam_pos.ne']
    rw [hcancel] at hmul
    convert hmul using 1
    ring
  have h3 : -P.lam * (t - T₀) / κ < Real.log ((P.uUnder - P.uTilde) / P.uOver) := by
    have hneg : -P.lam * (t - T₀) / κ = -(P.lam * (t - T₀) / κ) := by ring
    linarith
  have hexp : Real.exp (-P.lam * (t - T₀) / κ) < (P.uUnder - P.uTilde) / P.uOver := by
    rw [← Real.exp_log hratio_pos]
    exact Real.exp_lt_exp.mpr h3
  rw [decayAux_def]
  have hmul2 := (lt_div_iff₀ P.uOver_pos).mp hexp
  linarith

/-! ### Hyperbolic barrier `v(r, t)` (Lemma `\label{lemmasoluzionev}`) -/

/-- Hyperbolic spatial barrier `v(r, t)` on `[\varepsilon, s(t)]` with frequency `M > 0`. -/
def survivalBarrierV (P : AngiogenesisParams) (M : ℝ) (s : ℝ → ℝ) (r t : ℝ) : ℝ :=
  ((P.uOver - P.equilDensity) * Real.sinh (M * (r - P.ε)) +
      (P.uUnder - P.equilDensity) * Real.sinh (M * (s t - r))) /
    Real.sinh (M * (s t - P.ε)) + P.equilDensity

/-- Explicit formula for `survivalBarrierV`. -/
theorem survivalBarrierV_def (P : AngiogenesisParams) (M : ℝ) (s : ℝ → ℝ) (r t : ℝ) :
    survivalBarrierV P M s r t =
      ((P.uOver - P.equilDensity) * Real.sinh (M * (r - P.ε)) +
          (P.uUnder - P.equilDensity) * Real.sinh (M * (s t - r))) /
        Real.sinh (M * (s t - P.ε)) + P.equilDensity := rfl

/-- Inner Dirichlet boundary value `v(\varepsilon, t) = \underline u` when `M > 0` and
`s(t) > \varepsilon`. -/
@[simp]
theorem survivalBarrierV_eps (P : AngiogenesisParams) {M : ℝ} (hM : 0 < M)
    {s : ℝ → ℝ} {t : ℝ} (hst : P.ε < s t) :
    survivalBarrierV P M s P.ε t = P.uUnder := by
  have hsh : Real.sinh (M * (s t - P.ε)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hM (sub_pos.mpr hst))).ne'
  rw [survivalBarrierV_def, sub_self, mul_zero, Real.sinh_zero, mul_zero, zero_add,
    mul_div_cancel_right₀ _ hsh, sub_add_cancel]

/-- Outer Dirichlet boundary value `v(s(t), t) = \overline u` when `M > 0` and
`s(t) > \varepsilon`. -/
@[simp]
theorem survivalBarrierV_outer (P : AngiogenesisParams) {M : ℝ} (hM : 0 < M)
    {s : ℝ → ℝ} {t : ℝ} (hst : P.ε < s t) :
    survivalBarrierV P M s (s t) t = P.uOver := by
  have hsh : Real.sinh (M * (s t - P.ε)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hM (sub_pos.mpr hst))).ne'
  rw [survivalBarrierV_def, sub_self, mul_zero, Real.sinh_zero, mul_zero, add_zero,
    mul_div_cancel_right₀ _ hsh, sub_add_cancel]

/-- Smoothness (`C^\infty`) of `r \mapsto survivalBarrierV P M s r t`. -/
theorem contDiff_r_survivalBarrierV (P : AngiogenesisParams) (M : ℝ) (s : ℝ → ℝ) (t : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun r ↦ survivalBarrierV P M s r t) := by
  unfold survivalBarrierV
  refine (((contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
    (contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))))).div_const _).add contDiff_const

/-- First spatial derivative of `survivalBarrierV`. -/
theorem hasDerivAt_r_survivalBarrierV (P : AngiogenesisParams) (M : ℝ) (s : ℝ → ℝ) (r t : ℝ) :
    HasDerivAt (fun ρ ↦ survivalBarrierV P M s ρ t)
      (((P.uOver - P.equilDensity) * M * Real.cosh (M * (r - P.ε)) -
          (P.uUnder - P.equilDensity) * M * Real.cosh (M * (s t - r))) /
        Real.sinh (M * (s t - P.ε))) r := by
  unfold survivalBarrierV
  have h1 : HasDerivAt (fun ρ ↦ Real.sinh (M * (ρ - P.ε)))
      (Real.cosh (M * (r - P.ε)) * M) r := by
    refine (((hasDerivAt_id' r).sub_const P.ε).const_mul M).sinh.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun ρ ↦ Real.sinh (M * (s t - ρ)))
      (Real.cosh (M * (s t - r)) * (-M)) r := by
    refine (((hasDerivAt_id' r).const_sub (s t)).const_mul M).sinh.congr_deriv ?_
    ring
  refine ((((h1.const_mul (P.uOver - P.equilDensity)).add
      (h2.const_mul (P.uUnder - P.equilDensity))).div_const _).add_const P.equilDensity).congr_deriv
    ?_
  ring

/-- Second-order spatial ODE `\partial_r^2 v(r, t) - M^2 v(r, t) + M^2 \Gamma u_B / \lambda = 0`. -/
theorem survivalBarrierV_ode (P : AngiogenesisParams) (M : ℝ) (s : ℝ → ℝ) (r t : ℝ) :
    deriv (deriv (fun ρ ↦ survivalBarrierV P M s ρ t)) r -
      M ^ 2 * survivalBarrierV P M s r t + M ^ 2 * P.equilDensity = 0 := by
  have hd1 : deriv (fun ρ ↦ survivalBarrierV P M s ρ t) = fun x ↦
      (((P.uOver - P.equilDensity) * M * Real.cosh (M * (x - P.ε)) -
          (P.uUnder - P.equilDensity) * M * Real.cosh (M * (s t - x))) /
        Real.sinh (M * (s t - P.ε))) := by
    funext x
    exact (hasDerivAt_r_survivalBarrierV P M s x t).deriv
  have hc1 : HasDerivAt (fun x ↦ Real.cosh (M * (x - P.ε)))
      (Real.sinh (M * (r - P.ε)) * M) r := by
    refine (((hasDerivAt_id' r).sub_const P.ε).const_mul M).cosh.congr_deriv ?_
    ring
  have hc2 : HasDerivAt (fun x ↦ Real.cosh (M * (s t - x)))
      (Real.sinh (M * (s t - r)) * (-M)) r := by
    refine (((hasDerivAt_id' r).const_sub (s t)).const_mul M).cosh.congr_deriv ?_
    ring
  have hd2 : HasDerivAt (deriv (fun ρ ↦ survivalBarrierV P M s ρ t))
      ((((P.uOver - P.equilDensity) * M * (Real.sinh (M * (r - P.ε)) * M)) -
          ((P.uUnder - P.equilDensity) * M * (Real.sinh (M * (s t - r)) * (-M)))) /
        Real.sinh (M * (s t - P.ε))) r := by
    rw [hd1]
    exact (((hc1.const_mul _).sub (hc2.const_mul _)).div_const _)
  rw [hd2.deriv, survivalBarrierV_def]
  ring

/-- Time derivative of `survivalBarrierV P M s r t` when `s` is differentiable at `t` and
`\sinh(M (s(t) - \varepsilon)) \ne 0`. -/
theorem hasDerivAt_t_survivalBarrierV (P : AngiogenesisParams) (M : ℝ) {s : ℝ → ℝ} {t : ℝ}
    (hs : DifferentiableAt ℝ s t) (hsh : Real.sinh (M * (s t - P.ε)) ≠ 0) (r : ℝ) :
    HasDerivAt (fun τ ↦ survivalBarrierV P M s r τ)
      ((M * deriv s t / Real.sinh (M * (s t - P.ε))) *
        ((P.uUnder - P.equilDensity) * Real.cosh (M * (s t - r)) -
          ((P.uOver - P.equilDensity) * Real.sinh (M * (r - P.ε)) +
            (P.uUnder - P.equilDensity) * Real.sinh (M * (s t - r))) *
            (Real.cosh (M * (s t - P.ε)) / Real.sinh (M * (s t - P.ε))))) t := by
  unfold survivalBarrierV
  have hnum : HasDerivAt
      (fun τ ↦ (P.uOver - P.equilDensity) * Real.sinh (M * (r - P.ε)) +
        (P.uUnder - P.equilDensity) * Real.sinh (M * (s τ - r)))
      ((P.uUnder - P.equilDensity) * (Real.cosh (M * (s t - r)) * (M * deriv s t))) t := by
    have h1 : HasDerivAt (fun τ ↦ Real.sinh (M * (s τ - r)))
        (Real.cosh (M * (s t - r)) * (M * deriv s t)) t := by
      refine ((hs.hasDerivAt.sub_const r).const_mul M).sinh.congr_deriv ?_
      ring
    exact (h1.const_mul (P.uUnder - P.equilDensity)).const_add _
  have hden : HasDerivAt (fun τ ↦ Real.sinh (M * (s τ - P.ε)))
      (Real.cosh (M * (s t - P.ε)) * (M * deriv s t)) t := by
    refine ((hs.hasDerivAt.sub_const P.ε).const_mul M).sinh.congr_deriv ?_
    ring
  refine ((hnum.div hden hsh).add_const P.equilDensity).congr_deriv ?_
  field_simp [hsh]

end Papers.arxiv_2607_05610
