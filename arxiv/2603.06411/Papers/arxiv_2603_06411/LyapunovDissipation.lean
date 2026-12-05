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

public import Papers.arxiv_2603_06411.BoundaryEstimate
public import Papers.arxiv_2603_06411.InteriorEstimate
public import Papers.arxiv_2603_06411.LyapunovNorm
public import Papers.arxiv_2603_06411.Operator

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov Dissipation Along Classical Linearized Solutions (Proposition 4.1)

This module combines the Lyapunov energy identity (Appendix B), the negative definiteness of the
interior quadratic form `ϕ(μ, γ)` (Proposition 4.2), and the nonpositivity of the boundary quadratic
form `ℬ` (Proposition 4.3) to prove Proposition 4.1 (2) of Hayat and
Lichtlé (`arXiv:2603.06411v1`): for sufficiently small viscosity `μ ∈ (0, μ_∘)`, there exists
`γ > 0` such that every `C²` state `(h, v)` satisfying the linearized boundary conditions obeys
`2 ∫₀ᴸ y(x)ᵀ Q(x) (𝒜 y)(x) dx + γ W(y) ≤ 0`.

To apply the `C²` matrix integration-by-parts identity `lyapunov_energy_identity` cleanly on `ℝ`,
we first construct a globally positive `C²` extension `H_ext` of `H*` and a global `C³` extension
`V_ext` of `V*` matching `(H*, V*)` on `[0, L]` via twofold antiderivative integration of the
steady-state momentum ODE.

## Main declarations

* `extend_positive_C2_of_steady`: global positive `C²` extension of `H*` from `[0, L]`.
* `extend_steadyState_V_C3`: global `C³` extension of `V*` from `[0, L]` using the steady-state
  momentum balance.
* `lyapFunctional_deriv_le_of_bounds`, `lyapFunctional_deriv_le`: Proposition 4.1 establishing
  both `L²` norm equivalence of `W` and the exponential
  dissipation inequality `2 ∫₀ᴸ yᵀ Q (𝒜 y) dx ≤ -γ W(y)`.

## Source correspondence

* Section 4, Proposition 4.1, Equation (25):
  `lyapFunctional_deriv_le_of_bounds`, `lyapFunctional_deriv_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Interval Topology ContDiff

namespace Papers.arxiv_2603_06411

/-! ## Global `C²` / `C³` Extensions of Steady-State Profiles from `[0, L]` -/

private lemma deriv_eqOn_Icc_of_eqOn {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (heq : EqOn f g (Icc 0 L)) :
    EqOn (deriv f) (deriv g) (Icc 0 L) := by
  intro x hx
  have h1 : HasDerivWithinAt f (deriv f x) (Icc 0 L) x := (hf x).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt g (deriv g x) (Icc 0 L) x := (hg x).hasDerivAt.hasDerivWithinAt
  exact (h1.derivWithin (uniqueDiffOn_Icc hL x hx)).symm.trans
    ((h2.congr heq (heq hx)).derivWithin (uniqueDiffOn_Icc hL x hx))

private lemma eqOn_Icc_of_deriv_eqOn {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Icc 0 L)) (hg : DifferentiableOn ℝ g (Icc 0 L))
    (h0 : f 0 = g 0) (hderiv : EqOn (deriv f) (deriv g) (Ioo 0 L)) :
    EqOn f g (Icc 0 L) := by
  have hdiff : DifferentiableOn ℝ (f - g) (Icc 0 L) := hf.sub hg
  have hdiff_oo : DifferentiableOn ℝ (f - g) (Ioo 0 L) := hdiff.mono Ioo_subset_Icc_self
  have hzero : EqOn (deriv (f - g)) 0 (Ioo 0 L) := by
    intro t ht
    have h2 : DifferentiableAt ℝ f t :=
      ((hf t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).differentiableAt
        (isOpen_Ioo.mem_nhds ht)
    have h3 : DifferentiableAt ℝ g t :=
      ((hg t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).differentiableAt
        (isOpen_Ioo.mem_nhds ht)
    simp [deriv_sub h2 h3, hderiv ht]
  have hmid : L / 2 ∈ Ioo (0 : ℝ) L := ⟨half_pos hL, half_lt_self hL⟩
  have hconst_oo : ∀ t ∈ Ioo (0 : ℝ) L, f t - g t = f (L / 2) - g (L / 2) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 L).isPreconnected hdiff_oo hzero ht hmid
  have hsub_cl : closure (Ioo (0 : ℝ) L) ⊆
      Icc (0 : ℝ) L ∩ (f - g) ⁻¹' {f (L / 2) - g (L / 2)} :=
    (hdiff.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton).closure_subset_iff.mpr
      fun t ht ↦ ⟨Ioo_subset_Icc_self ht, mem_preimage.mpr (hconst_oo t ht)⟩
  rw [closure_Ioo hL.ne] at hsub_cl
  have hc0 : f 0 - g 0 = f (L / 2) - g (L / 2) := (hsub_cl ⟨le_rfl, hL.le⟩).2
  intro x hx
  have hcx : f x - g x = f (L / 2) - g (L / 2) := (hsub_cl hx).2
  linarith [h0, hc0, hcx]

/-- Extend a `C²` function `H` positive on `[0, L]` to a globally `C²` function `H_ext : ℝ → ℝ`
strictly positive everywhere on `ℝ` and agreeing with `H` on `[0, L]`. -/
theorem extend_positive_C2_of_steady {L H_lo : ℝ} (hL : 0 < L) (hH_lo_pos : 0 < H_lo)
    {H : ℝ → ℝ} (hH_cd2 : ContDiff ℝ 2 H) (hH_pos : ∀ x ∈ Icc 0 L, H_lo ≤ H x) :
    ∃ H_ext : ℝ → ℝ, ContDiff ℝ 2 H_ext ∧ EqOn H_ext H (Icc 0 L) ∧ ∀ t : ℝ, 0 < H_ext t := by
  have hopen : IsOpen {t : ℝ | H_lo / 2 < H t} := isOpen_lt continuous_const hH_cd2.continuous
  have hsub : Icc (0 : ℝ) L ⊆ {t : ℝ | H_lo / 2 < H t} := fun x hx ↦
    lt_of_lt_of_le (half_lt_self hH_lo_pos) (hH_pos x hx)
  obtain ⟨r, hr_pos, hr_sub⟩ := isCompact_Icc.exists_thickening_subset_open hopen hsub
  let b : ContDiffBump (L / 2) := ⟨L / 2, L / 2 + r / 2, by linarith, by linarith⟩
  let c₀ : ℝ := H_lo / 2
  let H_ext : ℝ → ℝ := fun t ↦ b t * H t + (1 - b t) * c₀
  have hH_ext_cd2 : ContDiff ℝ 2 H_ext :=
    (b.contDiff.mul hH_cd2).add ((contDiff_const.sub b.contDiff).mul contDiff_const)
  have hH_ext_eq : EqOn H_ext H (Icc 0 L) := by
    intro x hx
    have hx_ball : x ∈ Metric.closedBall (L / 2) b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [b]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [H_ext, b.one_of_mem_closedBall hx_ball]
  have hH_ext_pos : ∀ t : ℝ, 0 < H_ext t := by
    intro t
    by_cases ht_supp : t ∈ tsupport (b : ℝ → ℝ)
    · rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht_supp
      dsimp [b] at ht_supp
      have ht_thick : t ∈ Metric.thickening r (Icc (0 : ℝ) L) := by
        rw [Metric.mem_thickening_iff]
        by_cases ht0 : t < 0
        · refine ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith [ht_supp.1, hr_pos]
        · push Not at ht0
          by_cases htL : L < t
          · refine ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            linarith [ht_supp.2, hr_pos]
          · push Not at htL
            refine ⟨t, ⟨ht0, htL⟩, ?_⟩
            simpa using hr_pos
      have hHt : c₀ < H t := hr_sub ht_thick
      have hb_nn : 0 ≤ b t := b.nonneg
      have hb_le : b t ≤ 1 := b.le_one
      dsimp only [H_ext]
      nlinarith [show 0 < c₀ by dsimp [c₀]; positivity]
    · have hb0 : (b : ℝ → ℝ) t = 0 := image_eq_zero_of_notMem_tsupport ht_supp
      dsimp only [H_ext]
      rw [hb0]
      dsimp [c₀]
      linarith
  exact ⟨H_ext, hH_ext_cd2, hH_ext_eq, hH_ext_pos⟩

/-- Extend the velocity profile `V*` of a `C²` steady state `(H*, V*)` on `[0, L]` to a globally
`C³` function `V_ext : ℝ → ℝ` agreeing with `V*` on `[0, L]`, by integrating the steady-state
momentum ODE twice on a neighborhood of `[0, L]` and cutting off smoothly. -/
theorem extend_steadyState_V_C3 {L g κ μ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hμ : 0 < μ)
    (hSteady : IsSteadyState L g κ μ Hstar Vstar) :
    ∃ V_ext : ℝ → ℝ, ContDiff ℝ 3 V_ext ∧ EqOn V_ext Vstar (Icc 0 L) := by
  obtain ⟨hH_cd2, hV_cd2, hHV_pos, _, hmom⟩ := hSteady
  have hopen : IsOpen {t : ℝ | 0 < Hstar t} := isOpen_lt continuous_const hH_cd2.continuous
  have hsub : Icc (0 : ℝ) L ⊆ {t : ℝ | 0 < Hstar t} := fun x hx ↦ (hHV_pos x hx).1
  obtain ⟨r, hr_pos, hr_sub⟩ := isCompact_Icc.exists_thickening_subset_open hopen hsub
  let U : Set ℝ := Ioo (-r) (L + r)
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_sub_thick : U ⊆ Metric.thickening r (Icc (0 : ℝ) L) := by
    intro t ht
    rw [Metric.mem_thickening_iff]
    by_cases ht0 : t < 0
    · refine ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [ht.1]
    · push Not at ht0
      by_cases htL : L < t
      · refine ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [ht.2]
      · push Not at htL
        exact ⟨t, ⟨ht0, htL⟩, by simpa using hr_pos⟩
  have hH_pos_U : ∀ t ∈ U, 0 < Hstar t := fun t ht ↦ hr_sub (hU_sub_thick ht)
  let rhs : ℝ → ℝ := fun t ↦
    (Vstar t * deriv Vstar t + g * deriv Hstar t +
      frictionTerm κ μ (Hstar t) (Vstar t) / Hstar t -
      4 * μ * deriv Hstar t * deriv Vstar t / Hstar t) / (4 * μ)
  have hdH_cd1 : ContDiff ℝ 1 (deriv Hstar) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hH_cd2).2.2
  have hdV_cd1 : ContDiff ℝ 1 (deriv Vstar) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hV_cd2).2.2
  have hrhs_cd1 : ContDiffOn ℝ 1 rhs U := by
    have hH_cd1_U : ContDiffOn ℝ 1 Hstar U := (hH_cd2.of_le one_le_two).contDiffOn
    have hV_cd1_U : ContDiffOn ℝ 1 Vstar U := (hV_cd2.of_le one_le_two).contDiffOn
    have hden_ne : ∀ t ∈ U, 1 + κ * Hstar t / (3 * μ) ≠ 0 := fun t ht ↦ by
      have hHt := hH_pos_U t ht
      positivity
    have hf_cd1 : ContDiffOn ℝ 1 (fun t ↦ frictionTerm κ μ (Hstar t) (Vstar t)) U := by
      simp only [frictionTerm_def]
      exact (contDiffOn_const.mul hV_cd1_U).div
        (contDiffOn_const.add ((contDiffOn_const.mul hH_cd1_U).div_const _)) hden_ne
    have h1 : ContDiffOn ℝ 1 (fun t ↦ Vstar t * deriv Vstar t + g * deriv Hstar t) U :=
      (hV_cd1_U.mul hdV_cd1.contDiffOn).add (contDiffOn_const.mul hdH_cd1.contDiffOn)
    have h2 : ContDiffOn ℝ 1 (fun t ↦ frictionTerm κ μ (Hstar t) (Vstar t) / Hstar t) U :=
      hf_cd1.div hH_cd1_U (fun t ht ↦ (hH_pos_U t ht).ne')
    have h3 : ContDiffOn ℝ 1 (fun t ↦ 4 * μ * deriv Hstar t * deriv Vstar t / Hstar t) U :=
      (((contDiffOn_const.mul hdH_cd1.contDiffOn).mul hdV_cd1.contDiffOn).div
        hH_cd1_U (fun t ht ↦ (hH_pos_U t ht).ne'))
    exact ((h1.add h2).sub h3).div_const _
  have hddV_eq_rhs : EqOn (deriv (deriv Vstar)) rhs (Icc 0 L) := by
    intro x hx
    have hHx : Hstar x ≠ 0 := (hHV_pos x hx).1.ne'
    have hprod : deriv (fun s ↦ Hstar s * deriv Vstar s) x =
        deriv Hstar x * deriv Vstar x + Hstar x * deriv (deriv Vstar) x := by
      have hd1 : HasDerivAt Hstar (deriv Hstar x) x :=
        (hH_cd2.differentiable two_ne_zero x).hasDerivAt
      have hd2 : HasDerivAt (deriv Vstar) (deriv (deriv Vstar) x) x :=
        (hdV_cd1.differentiable one_ne_zero x).hasDerivAt
      exact (hd1.mul hd2).deriv
    have hmom_x := hmom x hx
    rw [hprod] at hmom_x
    dsimp only [rhs]
    have hcleared : Vstar x * deriv Vstar x + g * deriv Hstar x +
        frictionTerm κ μ (Hstar x) (Vstar x) / Hstar x -
        4 * μ * (deriv Hstar x * deriv Vstar x / Hstar x + deriv (deriv Vstar) x) = 0 := by
      have hdiv : (deriv Hstar x * deriv Vstar x + Hstar x * deriv (deriv Vstar) x) / Hstar x =
          deriv Hstar x * deriv Vstar x / Hstar x + deriv (deriv Vstar) x := by
        field_simp [hHx]
      rw [← hdiv]
      exact hmom_x
    field_simp [hμ.ne', hHx] at hcleared ⊢
    linarith only [hcleared]
  let z_int : ℝ → ℝ := fun t ↦ deriv Vstar 0 + ∫ s in (0 : ℝ)..t, rhs s
  have h0_U : (0 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
  have hz_deriv : ∀ t ∈ U, HasDerivAt z_int (rhs t) t := by
    intro t ht
    have huIcc : uIcc 0 t ⊆ U := fun s hs ↦ by
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs
        exact ⟨by linarith [hs.1, hr_pos], by linarith [hs.2, ht.2]⟩
      · rw [uIcc_of_ge ht0] at hs
        exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, hr_pos, hL]⟩
    have hint : IntervalIntegrable rhs volume 0 t :=
      (hrhs_cd1.continuousOn.mono huIcc).intervalIntegrable
    have hftc := intervalIntegral.integral_hasDerivAt_right hint
      (hrhs_cd1.continuousOn.stronglyMeasurableAtFilter hU_open t ht)
      (hrhs_cd1.continuousOn.continuousAt (hU_open.mem_nhds ht))
    simpa [z_int] using hftc.const_add (deriv Vstar 0)
  have hz_cd2 : ContDiffOn ℝ 2 z_int U := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun t ht ↦ (hz_deriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hrhs_cd1.congr fun t ht ↦ (hz_deriv t ht).deriv
  have hIcc_U : Icc (0 : ℝ) L ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz_eqOn : EqOn z_int (deriv Vstar) (Icc 0 L) :=
    eqOn_Icc_of_deriv_eqOn hL
      (fun t ht ↦ (hz_deriv t (hIcc_U ht)).differentiableAt.differentiableWithinAt)
      (hdV_cd1.differentiable one_ne_zero).differentiableOn
      (by simp [z_int])
      fun t ht ↦ by
        rw [(hz_deriv t (hIcc_U (Ioo_subset_Icc_self ht))).deriv]
        exact (hddV_eq_rhs (Ioo_subset_Icc_self ht)).symm
  let v_int : ℝ → ℝ := fun t ↦ Vstar 0 + ∫ s in (0 : ℝ)..t, z_int s
  have hv_deriv : ∀ t ∈ U, HasDerivAt v_int (z_int t) t := by
    intro t ht
    have huIcc : uIcc 0 t ⊆ U := fun s hs ↦ by
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs
        exact ⟨by linarith [hs.1, hr_pos], by linarith [hs.2, ht.2]⟩
      · rw [uIcc_of_ge ht0] at hs
        exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, hr_pos, hL]⟩
    have hint : IntervalIntegrable z_int volume 0 t :=
      (hz_cd2.continuousOn.mono huIcc).intervalIntegrable
    have hftc := intervalIntegral.integral_hasDerivAt_right hint
      (hz_cd2.continuousOn.stronglyMeasurableAtFilter hU_open t ht)
      (hz_cd2.continuousOn.continuousAt (hU_open.mem_nhds ht))
    simpa [v_int] using hftc.const_add (Vstar 0)
  have hv_cd3 : ContDiffOn ℝ 3 v_int U := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun t ht ↦ (hv_deriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hz_cd2.congr fun t ht ↦ (hv_deriv t ht).deriv
  have hv_eqOn : EqOn v_int Vstar (Icc 0 L) :=
    eqOn_Icc_of_deriv_eqOn hL
      (fun t ht ↦ (hv_deriv t (hIcc_U ht)).differentiableAt.differentiableWithinAt)
      (hV_cd2.differentiable two_ne_zero).differentiableOn
      (by simp [v_int])
      fun t ht ↦ by
        rw [(hv_deriv t (hIcc_U (Ioo_subset_Icc_self ht))).deriv]
        exact hz_eqOn (Ioo_subset_Icc_self ht)
  let b : ContDiffBump (L / 2) := ⟨L / 2, L / 2 + r / 2, by linarith, by linarith⟩
  let V_ext : ℝ → ℝ := fun t ↦ b t * v_int t
  have hb_supp : tsupport (b : ℝ → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    dsimp [b] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hV_ext_cd3 : ContDiff ℝ 3 V_ext := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ U
    · exact b.contDiff.contDiffAt.mul (hv_cd3.contDiffAt (hU_open.mem_nhds ht))
    · have hev : (b : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ ht (hb_supp hmem)
      have hev_prod : V_ext =ᶠ[𝓝 t] 0 := by
        filter_upwards [hev] with s hs
        simp [V_ext, hs]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev_prod
  have hV_ext_eqOn : EqOn V_ext Vstar (Icc 0 L) := by
    intro x hx
    have hx_ball : x ∈ Metric.closedBall (L / 2) b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [b]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [V_ext, b.one_of_mem_closedBall hx_ball, hv_eqOn hx]
  exact ⟨V_ext, hV_ext_cd3, hV_ext_eqOn⟩

/-! ## Proposition 4.1 (2): Lyapunov Dissipation Inequality -/

private lemma lyapWeightQ_contDiff_two {g μ : ℝ} {H_ext V_ext : ℝ → ℝ}
    (hH_cd2 : ContDiff ℝ 2 H_ext) (hV_cd3 : ContDiff ℝ 3 V_ext)
    (hH_ne : ∀ t : ℝ, H_ext t ≠ 0) :
    ContDiff ℝ 2 (lyapWeightQ g μ H_ext V_ext) := by
  have hdV_cd2 : ContDiff ℝ 2 (deriv V_ext) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hV_cd3).2.2
  have hq00 : ContDiff ℝ 2 (fun t ↦ g + μ * lyapTildeQ1 g μ H_ext V_ext t) := by
    simp only [lyapTildeQ1_def]
    exact contDiff_const.add
      (contDiff_const.mul (contDiff_const.sub ((contDiff_const.mul hdV_cd2).div hH_cd2 hH_ne)))
  have hq11 : ContDiff ℝ 2 (fun t ↦ H_ext t + μ * lyapTildeQ2 H_ext t) := by
    simp only [lyapTildeQ2_def]
    exact hH_cd2.add (contDiff_const.mul hH_cd2)
  have hq_eq : lyapWeightQ g μ H_ext V_ext = fun t ↦
      (g + μ * lyapTildeQ1 g μ H_ext V_ext t) • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      (H_ext t + μ * lyapTildeQ2 H_ext t) • (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [lyapWeightQ_def]
  rw [hq_eq]
  exact (hq00.smul contDiff_const).add (hq11.smul contDiff_const)

private lemma deriv_eq_of_eqOn_Icc_vec {L : ℝ} (hL : 0 < L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (heq : EqOn f g (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv f x = deriv g x :=
  (hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)).symm.trans
    ((hg.hasDerivAt.hasDerivWithinAt.congr heq (heq hx)).derivWithin
      (uniqueDiffOn_Icc hL x hx))

private lemma lyapWeightQ_orig_contDiffOn_nhds {L g μ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hH_cd2 : ContDiff ℝ 2 Hstar) (hV_cd2 : ContDiff ℝ 2 Vstar)
    (hH_pos : ∀ x ∈ Icc 0 L, 0 < Hstar x) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc (0 : ℝ) L ⊆ U ∧ (∀ t ∈ U, 0 < Hstar t) ∧
      ContDiffOn ℝ 1 (lyapWeightQ g μ Hstar Vstar) U := by
  have hopen : IsOpen {t : ℝ | 0 < Hstar t} := isOpen_lt continuous_const hH_cd2.continuous
  obtain ⟨r, hr_pos, hr_sub⟩ := isCompact_Icc.exists_thickening_subset_open hopen hH_pos
  let U : Set ℝ := Ioo (-r) (L + r)
  have hU_open : IsOpen U := isOpen_Ioo
  have hIcc_U : Icc (0 : ℝ) L ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hH_pos_U : ∀ t ∈ U, 0 < Hstar t := by
    intro t ht
    refine hr_sub ?_
    rw [Metric.mem_thickening_iff]
    by_cases ht0 : t < 0
    · refine ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [ht.1]
    · push Not at ht0
      by_cases htL : L < t
      · refine ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht.2]
      · push Not at htL
        exact ⟨t, ⟨ht0, htL⟩, by simpa using hr_pos⟩
  have hdV_cd1 : ContDiff ℝ 1 (deriv Vstar) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hV_cd2).2.2
  have hq00 : ContDiffOn ℝ 1 (fun t ↦ g + μ * lyapTildeQ1 g μ Hstar Vstar t) U := by
    simp only [lyapTildeQ1_def]
    exact contDiffOn_const.add
      (contDiffOn_const.mul (contDiffOn_const.sub
        ((contDiffOn_const.mul hdV_cd1.contDiffOn).div
          (hH_cd2.of_le one_le_two).contDiffOn fun t ht ↦ (hH_pos_U t ht).ne')))
  have hq11 : ContDiffOn ℝ 1 (fun t ↦ Hstar t + μ * lyapTildeQ2 Hstar t) U := by
    simp only [lyapTildeQ2_def]
    exact (hH_cd2.of_le one_le_two).contDiffOn.add
      (contDiffOn_const.mul (hH_cd2.of_le one_le_two).contDiffOn)
  have hq_eq : lyapWeightQ g μ Hstar Vstar = fun t ↦
      (g + μ * lyapTildeQ1 g μ Hstar Vstar t) • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      (Hstar t + μ * lyapTildeQ2 Hstar t) • (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [lyapWeightQ_def]
  rw [hq_eq]
  exact ⟨U, hU_open, hIcc_U, hH_pos_U,
    (hq00.smul contDiffOn_const).add (hq11.smul contDiffOn_const)⟩

/-- If a steady state `(H*, V*)` satisfies `ℬ ≤ 0` on `(H*, V*)` and `ℐ ≤ 0` on its smooth
extension `(H_ext, V_ext)` at `(μ, γ)` for a classical `C²` state `(h, v)`, then
`2 ∫₀ᴸ y(x)ᵀ Q(x) (𝒜 y)(x) dx + γ W(y) ≤ 0` (Equation (25)). -/
theorem lyapFunctional_deriv_le_of_bounds {L g κ μ γ : ℝ} {Hstar Vstar h v : ℝ → ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hμ : 0 < μ)
    (hSteady : IsSteadyState L g κ μ Hstar Vstar)
    (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v)
    (hint_ext : ∀ H_e V_e : ℝ → ℝ,
      EqOn H_e Hstar (Icc 0 L) → EqOn V_e Vstar (Icc 0 L) →
      ContDiff ℝ 2 H_e → ContDiff ℝ 3 V_e → (∀ t : ℝ, 0 < H_e t) →
      lyapIntegralTerm L g κ μ γ H_e V_e (lyapWeightQ g μ H_e V_e) h v ≤ 0)
    (hbdry_le : lyapBoundaryTerm L g μ Hstar Vstar (lyapWeightQ g μ Hstar Vstar) h v ≤ 0) :
    2 * (∫ x in (0 : ℝ)..L,
      dotProduct ![h x, v x]
        ((lyapWeightQ g μ Hstar Vstar x).mulVec
          (linDifferentialExpr g κ μ Hstar Vstar h v x).ofLp)) +
      γ * lyapFunctional L g μ Hstar Vstar (stateVec h v) ≤ 0 := by
  have hH_cd2 := hSteady.1
  have hV_cd2 := hSteady.2.1
  have hHV_pos := hSteady.2.2.1
  obtain ⟨H_lo, hH_lo_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.div hH_cd2.continuous.continuousOn fun x hx ↦ (hHV_pos x hx).1.ne')
  let cH := min (Hstar 0 / 2) (1 / (max H_lo 1))
  have hcH_pos : 0 < cH := lt_min (half_pos (hHV_pos 0 ⟨le_rfl, hL.le⟩).1) (by positivity)
  have hH_ge_cH : ∀ x ∈ Icc 0 L, cH ≤ Hstar x := by
    intro x hx
    have hHx := (hHV_pos x hx).1
    have h1 : 1 / Hstar x ≤ max H_lo 1 :=
      le_trans (le_of_abs_le (hH_lo_bd x hx)) (le_max_left _ _)
    have h2 : 1 / max H_lo 1 ≤ Hstar x := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hHx).mp h1
      linarith only [this]
    exact le_trans (min_le_right _ _) h2
  obtain ⟨H_ext, hH_ext_cd2, hH_ext_eq, hH_ext_pos⟩ :=
    extend_positive_C2_of_steady hL hcH_pos hH_cd2 hH_ge_cH
  obtain ⟨V_ext, hV_ext_cd3, hV_ext_eq⟩ := extend_steadyState_V_C3 hL hκ hμ hSteady
  have hV_ext_cd2 : ContDiff ℝ 2 V_ext := hV_ext_cd3.of_le (by norm_num)
  let Q_ext := lyapWeightQ g μ H_ext V_ext
  let Q_orig := lyapWeightQ g μ Hstar Vstar
  have hQ_ext_cd2 : ContDiff ℝ 2 Q_ext :=
    lyapWeightQ_contDiff_two hH_ext_cd2 hV_ext_cd3 fun t ↦ (hH_ext_pos t).ne'
  have hid := lyapunov_energy_identity (L := L) (g := g) (κ := κ) (μ := μ) (γ := γ)
    hμ hκ hH_ext_cd2 hV_ext_cd2
    (fun x hx ↦ by
      rw [uIcc_of_le hL.le] at hx
      exact ⟨hH_ext_pos x, hV_ext_eq hx ▸ (hHV_pos x hx).2⟩)
    hQ_ext_cd2 hh hv
    (fun x ↦ ⟨by simp [Q_ext, lyapWeightQ_def], by simp [Q_ext, lyapWeightQ_def]⟩)
    (fun x ↦ lyapWeightQ_mul_linMatrixB_transpose (hH_ext_pos x).ne')
  have hdH_eq : EqOn (deriv H_ext) (deriv Hstar) (Icc 0 L) :=
    deriv_eqOn_Icc_of_eqOn hL (hH_ext_cd2.differentiable two_ne_zero)
      (hH_cd2.differentiable two_ne_zero) hH_ext_eq
  have hdV_eq : EqOn (deriv V_ext) (deriv Vstar) (Icc 0 L) :=
    deriv_eqOn_Icc_of_eqOn hL (hV_ext_cd2.differentiable two_ne_zero)
      (hV_cd2.differentiable two_ne_zero) hV_ext_eq
  have hQ_eqOn : EqOn Q_ext Q_orig (Icc 0 L) := by
    intro x hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_ext, Q_orig, lyapWeightQ_def, lyapTildeQ1_def, lyapTildeQ2_def,
        hH_ext_eq hx, hdV_eq hx]
  obtain ⟨U, hU_open, hIcc_U, _, hQ_orig_cd1_U⟩ :=
    lyapWeightQ_orig_contDiffOn_nhds (g := g) (μ := μ) hL hH_cd2 hV_cd2
      fun x hx ↦ (hHV_pos x hx).1
  have hdQ_eqOn : EqOn (deriv Q_ext) (deriv Q_orig) (Icc 0 L) := fun x hx ↦
    deriv_eq_of_eqOn_Icc_vec hL hQ_eqOn hx
      (hQ_ext_cd2.differentiable two_ne_zero x)
      ((hQ_orig_cd1_U.differentiableOn one_ne_zero x (hIcc_U hx)).differentiableAt
        (hU_open.mem_nhds (hIcc_U hx)))
  have hB_eqOn : EqOn (linMatrixB g μ H_ext V_ext) (linMatrixB g μ Hstar Vstar) (Icc 0 L) := by
    intro x hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linMatrixB_def, hH_ext_eq hx, hV_ext_eq hx, hdH_eq hx, hdV_eq hx]
  have hC_eqOn : EqOn (linMatrixC κ μ H_ext V_ext) (linMatrixC κ μ Hstar Vstar) (Icc 0 L) := by
    intro x hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linMatrixC_def, hH_ext_eq hx, hV_ext_eq hx, hdH_eq hx, hdV_eq hx]
  have hbdry_eq : lyapBoundaryTerm L g μ H_ext V_ext Q_ext h v =
      lyapBoundaryTerm L g μ Hstar Vstar Q_orig h v := by
    have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
    have hL' : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
    simp only [lyapBoundaryTerm_def, hQ_eqOn h0, hQ_eqOn hL', hdQ_eqOn h0, hdQ_eqOn hL',
      hB_eqOn h0, hB_eqOn hL']
  have hlhs_int_eq :
      (∫ x in (0 : ℝ)..L,
        dotProduct ![h x, v x]
          ((Q_ext x).mulVec (linDifferentialExpr g κ μ H_ext V_ext h v x).ofLp)) =
      ∫ x in (0 : ℝ)..L,
        dotProduct ![h x, v x]
          ((Q_orig x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x).ofLp) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hL.le] at hx
    have hExpr : linDifferentialExpr g κ μ H_ext V_ext h v x =
        linDifferentialExpr g κ μ Hstar Vstar h v x := by
      ext i
      fin_cases i <;>
        simp [linDifferentialExpr_def, hB_eqOn hx, hC_eqOn hx]
    simp only [hQ_eqOn hx, hExpr]
  have hW_eq : generalLyapFunctional L Q_ext (stateVec h v) =
      lyapFunctional L g μ Hstar Vstar (stateVec h v) := by
    rw [generalLyapFunctional_def, lyapFunctional_def]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hL.le] at hx
    rw [hQ_eqOn hx]
  have hint_ext_le := hint_ext H_ext V_ext hH_ext_eq hV_ext_eq hH_ext_cd2 hV_ext_cd3 hH_ext_pos
  have hid' : 2 * (∫ x in (0 : ℝ)..L,
      dotProduct ![h x, v x]
        ((Q_orig x).mulVec (linDifferentialExpr g κ μ Hstar Vstar h v x).ofLp)) +
      γ * lyapFunctional L g μ Hstar Vstar (stateVec h v) =
      lyapIntegralTerm L g κ μ γ H_ext V_ext Q_ext h v +
      lyapBoundaryTerm L g μ Hstar Vstar Q_orig h v := by
    have h_sv_fun : stateVec h v = fun x ↦ WithLp.toLp 2 ![h x, v x] :=
      funext fun _ ↦ stateVec_def h v _
    have hid_rewritten : 2 * (∫ x in (0 : ℝ)..L,
        dotProduct ![h x, v x]
          ((Q_ext x).mulVec (linDifferentialExpr g κ μ H_ext V_ext h v x).ofLp)) +
        γ * generalLyapFunctional L Q_ext (stateVec h v) =
        lyapIntegralTerm L g κ μ γ H_ext V_ext Q_ext h v +
        lyapBoundaryTerm L g μ H_ext V_ext Q_ext h v := by
      rw [h_sv_fun]
      exact hid
    rw [← hlhs_int_eq, ← hW_eq, ← hbdry_eq]
    exact hid_rewritten
  linarith only [hid', hint_ext_le, hbdry_le]

/-- Proposition 4.1: in the subcritical regime
`V₀² < g H₀ < (2 + √2) V₀²` under the boundary feedback constraints `SatisfiesBCConstraints`, there
exists a viscosity threshold `μ_∘ > 0` and the unique subcritical steady-state family
`(H*(μ), V*(μ))` on `[0, L]` with inlet data `H*(μ, 0) = H₀`, `V*(μ, 0) = V₀`, and `V*_x(μ, 0) = 0`
such that for every `μ ∈ (0, μ_∘)`:
1. `W(y)` is uniformly equivalent to `‖y‖²_{L²((0, L); ℝ²)}` with constants
   `c₁ = min(g/2, H₀/2)` and `c₂ = max(2g, 4H₀)`;
2. there exists `γ > 0` such that along every classical `C²` domain state `(h, v)`,
   `2 ∫₀ᴸ y(x)ᵀ Q(x) (𝒜 y)(x) dx + γ W(y) ≤ 0`. -/
theorem lyapFunctional_deriv_le
    {L g κ H₀ V₀ b₀ b₁ c₁ : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀)
    (hsub₀ : IsSubcritical g H₀ V₀) (hthresh : HasSteadyStateThreshold g H₀ V₀)
    (hbc : SatisfiesBCConstraints g H₀ V₀ H₀ V₀ b₀ b₁ c₁) :
    ∃ μ_circ > 0, ∃ Hstar Vstar : ℝ → ℝ → ℝ,
      let k₁ := min (g / 2) (H₀ / 2)
      let k₂ := max (2 * g) (4 * H₀)
      0 < k₁ ∧ k₁ ≤ k₂ ∧
      ∀ μ ∈ Ioo (0 : ℝ) μ_circ,
        IsSteadyState L g κ μ (Hstar μ) (Vstar μ) ∧
        (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x)) ∧
        Hstar μ 0 = H₀ ∧ Vstar μ 0 = V₀ ∧ deriv (Vstar μ) 0 = 0 ∧
        (∀ H' V' : ℝ → ℝ,
          IsSteadyState L g κ μ H' V' →
          (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (H' x) (V' x)) →
          H' 0 = H₀ → V' 0 = V₀ → deriv V' 0 = 0 →
          EqOn H' (Hstar μ) (Icc (0 : ℝ) L) ∧ EqOn V' (Vstar μ) (Icc (0 : ℝ) L)) ∧
        HasRegularSteadyCoeffs L κ μ (Hstar μ) (Vstar μ) ∧
        (∀ x ∈ Icc (0 : ℝ) L,
          g / 2 ≤ (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 0 0 ∧
          (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 0 0 ≤ 2 * g ∧
          H₀ / 2 ≤ (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 1 1 ∧
          (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 1 1 ≤ 4 * H₀) ∧
        (∀ u : L2StateSpace L,
          k₁ * ‖u‖ ^ 2 ≤
            ∫ x in (0 : ℝ)..L,
              dotProduct (u x).ofLp
                ((lyapWeightQ g μ (Hstar μ) (Vstar μ) x).mulVec (u x).ofLp) ∧
          (∫ x in (0 : ℝ)..L,
              dotProduct (u x).ofLp
                ((lyapWeightQ g μ (Hstar μ) (Vstar μ) x).mulVec (u x).ofLp)) ≤
            k₂ * ‖u‖ ^ 2) ∧
        ∃ γ > 0, ∀ h v : ℝ → ℝ,
          IsClassicalDomainState L b₀ b₁ c₁ μ h v →
          2 * (∫ x in (0 : ℝ)..L,
            dotProduct ![h x, v x]
              ((lyapWeightQ g μ (Hstar μ) (Vstar μ) x).mulVec
                (linDifferentialExpr g κ μ (Hstar μ) (Vstar μ) h v x).ofLp)) +
            γ * lyapFunctional L g μ (Hstar μ) (Vstar μ) (stateVec h v) ≤ 0 := by
  obtain ⟨μ_star, hμ_star, Hstar_raw, Vstar_raw,
    C_V, hCV, C_H, hCH, C_Vx1, hCVx1, C_Hx1, hCHx1,
    _, _, _, _, _, _,
    C_Vxx1, hCVxx1, C_Γ_lo, hCΓlo, _, _, hss_raw⟩ :=
    exists_unique_steadyState hL hg hκ hH₀ hV₀ hsub₀
  have hex_smooth : ∀ μ ∈ Ioo (0 : ℝ) μ_star,
      ∃ H_e V_e : ℝ → ℝ,
        ContDiff ℝ 2 H_e ∧ ContDiff ℝ 3 V_e ∧ (∀ t : ℝ, 0 < H_e t) ∧
        EqOn H_e (Hstar_raw μ) (Icc 0 L) ∧ EqOn V_e (Vstar_raw μ) (Icc 0 L) := by
    intro μ hμ
    have hSt := (hss_raw μ hμ).1
    obtain ⟨H_e, hHe_cd2, hHe_eq, hHe_pos⟩ :=
      extend_positive_C2_of_steady hL (half_pos hH₀) hSt.1
        fun x hx ↦ ((hss_raw μ hμ).2.2.2.2.2.2 x hx).2.2.2.2.1
    obtain ⟨V_e, hVe_cd3, hVe_eq⟩ := extend_steadyState_V_C3 hL hκ.le hμ.1 hSt
    exact ⟨H_e, V_e, hHe_cd2, hVe_cd3, hHe_pos, hHe_eq, hVe_eq⟩
  let Hstar : ℝ → ℝ → ℝ := fun μ ↦
    if hμ : μ ∈ Ioo (0 : ℝ) μ_star then (hex_smooth μ hμ).choose else fun _ ↦ H₀
  let Vstar : ℝ → ℝ → ℝ := fun μ ↦
    if hμ : μ ∈ Ioo (0 : ℝ) μ_star then (hex_smooth μ hμ).choose_spec.choose else fun _ ↦ V₀
  have hsmooth_spec : ∀ μ ∈ Ioo (0 : ℝ) μ_star,
      ContDiff ℝ 2 (Hstar μ) ∧ ContDiff ℝ 3 (Vstar μ) ∧ (∀ t : ℝ, 0 < Hstar μ t) ∧
      EqOn (Hstar μ) (Hstar_raw μ) (Icc 0 L) ∧ EqOn (Vstar μ) (Vstar_raw μ) (Icc 0 L) := by
    intro μ hμ
    have h1 : Hstar μ = (hex_smooth μ hμ).choose := by dsimp only [Hstar]; split_ifs; rfl
    have h2 : Vstar μ = (hex_smooth μ hμ).choose_spec.choose := by
      dsimp only [Vstar]; split_ifs; rfl
    rw [h1, h2]
    exact (hex_smooth μ hμ).choose_spec.choose_spec
  have hss : ∀ μ ∈ Ioo (0 : ℝ) μ_star,
      IsSteadyState L g κ μ (Hstar μ) (Vstar μ) ∧
      (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x)) ∧
      Hstar μ 0 = H₀ ∧ Vstar μ 0 = V₀ ∧ deriv (Vstar μ) 0 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) L,
        0 ≤ deriv (Vstar μ) x ∧
        Hstar μ x * Vstar μ x = H₀ * V₀ ∧
        V₀ / 2 ≤ Vstar μ x ∧ Vstar μ x ≤ 2 * V₀ ∧
        H₀ / 2 ≤ Hstar μ x ∧ Hstar μ x ≤ 2 * H₀ ∧
        C_Γ_lo ≤ steadyStateDamping g (H₀ * V₀) (Vstar μ x) ∧
        |Vstar μ x - V₀| ≤ C_V * μ ∧
        |Hstar μ x - H₀| ≤ C_H * μ ∧
        |deriv (Vstar μ) x| ≤ C_Vx1 * μ ∧
        |deriv (Hstar μ) x| ≤ C_Hx1 * μ ∧
        |deriv (deriv (Vstar μ)) x -
          (steadyStateC0 g κ μ H₀ V₀ / (4 * Vstar μ x) *
            (g * Hstar μ x - Vstar μ x ^ 2) *
            Real.exp (-(1 / (4 * μ)) *
              ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)))| ≤
          C_Vxx1 * μ) := by
    intro μ hμ
    obtain ⟨hHe_cd2, hVe_cd3, hHe_pos, hHe_eq, hVe_eq⟩ := hsmooth_spec μ hμ
    have hVe_cd2 : ContDiff ℝ 2 (Vstar μ) := hVe_cd3.of_le (by norm_num)
    obtain ⟨hSt_raw, hsub_raw, hH0_raw, hV0_raw, hdV0_raw, _, hpt_raw⟩ := hss_raw μ hμ
    have hdH_eq : EqOn (deriv (Hstar μ)) (deriv (Hstar_raw μ)) (Icc 0 L) :=
      deriv_eqOn_Icc_of_eqOn hL (hHe_cd2.differentiable two_ne_zero)
        (hSt_raw.1.differentiable two_ne_zero) hHe_eq
    have hdV_eq : EqOn (deriv (Vstar μ)) (deriv (Vstar_raw μ)) (Icc 0 L) :=
      deriv_eqOn_Icc_of_eqOn hL (hVe_cd2.differentiable two_ne_zero)
        (hSt_raw.2.1.differentiable two_ne_zero) hVe_eq
    have hddV_eq : EqOn (deriv (deriv (Vstar μ))) (deriv (deriv (Vstar_raw μ))) (Icc 0 L) :=
      deriv_eqOn_Icc_of_eqOn hL
        (((contDiff_succ_iff_deriv (n := 1)).mp hVe_cd2).2.2.differentiable one_ne_zero)
        (((contDiff_succ_iff_deriv (n := 1)).mp hSt_raw.2.1).2.2.differentiable one_ne_zero)
        hdV_eq
    have h0_mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
    have hSt : IsSteadyState L g κ μ (Hstar μ) (Vstar μ) := by
      refine ⟨hHe_cd2, hVe_cd2, fun x hx ↦ ⟨hHe_pos x, hVe_eq hx ▸ (hSt_raw.2.2.1 x hx).2⟩,
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hprod : EqOn (fun s ↦ Hstar μ s * Vstar μ s)
            (fun s ↦ Hstar_raw μ s * Vstar_raw μ s) (Icc 0 L) := fun s hs ↦ by
          simp only [hHe_eq hs, hVe_eq hs]
        rw [deriv_eq_of_eqOn_Icc_vec hL hprod hx
          ((hHe_cd2.differentiable two_ne_zero x).mul (hVe_cd2.differentiable two_ne_zero x))
          ((hSt_raw.1.differentiable two_ne_zero x).mul
            (hSt_raw.2.1.differentiable two_ne_zero x))]
        exact hSt_raw.2.2.2.1 x hx
      · have hprod2 : EqOn (fun s ↦ Hstar μ s * deriv (Vstar μ) s)
            (fun s ↦ Hstar_raw μ s * deriv (Vstar_raw μ) s) (Icc 0 L) := fun s hs ↦ by
          simp only [hHe_eq hs, hdV_eq hs]
        have hdV1_e := ((contDiff_succ_iff_deriv (n := 1)).mp hVe_cd2).2.2
        have hdV1_r := ((contDiff_succ_iff_deriv (n := 1)).mp hSt_raw.2.1).2.2
        rw [hHe_eq hx, hVe_eq hx, hdH_eq hx, hdV_eq hx,
          deriv_eq_of_eqOn_Icc_vec hL hprod2 hx
            ((hHe_cd2.differentiable two_ne_zero x).mul (hdV1_e.differentiable one_ne_zero x))
            ((hSt_raw.1.differentiable two_ne_zero x).mul (hdV1_r.differentiable one_ne_zero x))]
        exact hSt_raw.2.2.2.2 x hx
    refine ⟨hSt, fun x hx ↦ by
        have hsub_x := hsub_raw x hx
        rw [isSubcritical_iff] at hsub_x ⊢
        rw [hHe_eq hx, hVe_eq hx]
        exact hsub_x,
      (hHe_eq h0_mem).trans hH0_raw, (hVe_eq h0_mem).trans hV0_raw,
      (hdV_eq h0_mem).trans hdV0_raw, fun x hx ↦ ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, a9, a10, a11, a12, _, _, _, a16⟩ := hpt_raw x hx
    have hint_eq : (∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)) =
        ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar_raw μ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.1] at hs
      simp only [hVe_eq ⟨hs.1, le_trans hs.2 hx.2⟩]
    rw [hHe_eq hx, hVe_eq hx, hdH_eq hx, hdV_eq hx, hddV_eq hx, hint_eq]
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a9, a10, a11, a12, a16⟩
  obtain ⟨μ_b, hμ_b_pos, hμ_b_le, hbdry⟩ :=
    lyapBoundaryTerm_nonpos hL hg hH₀ hV₀ hsub₀ hbc hμ_star hCV hCH hCVx1 hCHx1
      fun μ hμ ↦ by
        obtain ⟨hSt, _, _, _, _, hpt⟩ := hss μ hμ
        obtain ⟨hH, hV, hHV, _, _⟩ := hSt
        refine ⟨hH, hV, hHV, fun x hx ↦ ?_⟩
        obtain ⟨_, _, a3, a4, a5, a6, _, a8, a9, a10, a11, _⟩ := hpt x hx
        exact ⟨a3, a4, a5, a6, a8, a9, a10, a11⟩
  obtain ⟨μ_a, hμ_a_pos, hneg_int⟩ :=
    interior_matrix_negDef_of_steadyState hL hg hκ hH₀ hV₀ hsub₀ hthresh
      hμ_star hCVx1 hCVxx1 hCΓlo
      (fun μ hμ ↦ by
        obtain ⟨h1, h2, h3, h4, h5, hpt⟩ := hss μ hμ
        refine ⟨h1, h2, h3, h4, h5, fun x hx ↦ ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, _, a10, _, a12⟩ := hpt x hx
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a10, a12⟩)
  let μ_Q := min 1 (g * H₀ / (16 * (C_Vx1 + 1)))
  have hμ_Q_pos : 0 < μ_Q := lt_min zero_lt_one (by positivity)
  let μ_circ := min μ_a (min μ_b μ_Q)
  have hμ_circ_pos : 0 < μ_circ := lt_min hμ_a_pos (lt_min hμ_b_pos hμ_Q_pos)
  dsimp only
  refine ⟨μ_circ, hμ_circ_pos, Hstar, Vstar, by positivity, ?_, fun μ hμ ↦ ?_⟩
  · exact le_trans (min_le_left _ _) (le_trans (by linarith only [hg]) (le_max_left _ _))
  · have hμ_lt_a : μ ∈ Ioo 0 μ_a := ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_left _ _)⟩
    have hμ_lt_b : μ ∈ Ioo 0 μ_b :=
      ⟨hμ.1, lt_of_lt_of_le hμ.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
    have hμ_lt_star : μ ∈ Ioo 0 μ_star := ⟨hμ.1, lt_of_lt_of_le hμ_lt_b.2 hμ_b_le⟩
    have hμ_le_Q : μ ≤ μ_Q :=
      le_trans hμ.2.le (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨hSteady, hsub, hH0, hV0, hdV0, hpt⟩ := hss μ hμ_lt_star
    obtain ⟨hHe_cd2, hVe_cd3, hHe_pos, hHe_eq, hVe_eq⟩ := hsmooth_spec μ hμ_lt_star
    have huniq : ∀ H' V' : ℝ → ℝ,
        IsSteadyState L g κ μ H' V' →
        (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (H' x) (V' x)) →
        H' 0 = H₀ → V' 0 = V₀ → deriv V' 0 = 0 →
        EqOn H' (Hstar μ) (Icc (0 : ℝ) L) ∧ EqOn V' (Vstar μ) (Icc (0 : ℝ) L) := by
      intro H' V' hSt' hsub' hH'0 hV'0 hdV'0
      obtain ⟨heqH, heqV⟩ := (hss_raw μ hμ_lt_star).2.2.2.2.2.1 H' V' hSt' hsub' hH'0 hV'0 hdV'0
      exact ⟨heqH.trans hHe_eq.symm, heqV.trans hVe_eq.symm⟩
    have hreg := HasRegularSteadyCoeffs.of_pos hL hκ.le hμ.1 hSteady.1 hSteady.2.1 hSteady.2.2.1
    have hdV_cont : ContinuousOn (deriv (Vstar μ)) (Icc 0 L) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hSteady.2.1).2.2.continuous.continuousOn
    have hQ_bds : ∀ x ∈ Icc (0 : ℝ) L,
        g / 2 ≤ (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 0 0 ∧
        (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 0 0 ≤ 2 * g ∧
        H₀ / 2 ≤ (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 1 1 ∧
        (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 1 1 ≤ 4 * H₀ := fun x hx ↦ by
      obtain ⟨hdV_nn, _, _, _, hH_lo, hH_hi, _, _, _, hdV_abs, _, _⟩ := hpt x hx
      exact lyapWeightQ_bounds_of_deriv_nonneg hg hH₀ hμ.1 hCVx1 hH_lo hH_hi hdV_nn hdV_abs hμ_le_Q
    have hLp_eq : ∀ u : L2StateSpace L,
        min (g / 2) (H₀ / 2) * ‖u‖ ^ 2 ≤
          ∫ x in (0 : ℝ)..L,
            dotProduct (u x).ofLp ((lyapWeightQ g μ (Hstar μ) (Vstar μ) x).mulVec (u x).ofLp) ∧
        (∫ x in (0 : ℝ)..L,
            dotProduct (u x).ofLp ((lyapWeightQ g μ (Hstar μ) (Vstar μ) x).mulVec (u x).ofLp)) ≤
          max (2 * g) (4 * H₀) * ‖u‖ ^ 2 := fun u ↦ by
      have hres := lyapFunctional_lp_equiv hL hg hH₀ hμ.1 hCVx1
        hSteady.1.continuous.continuousOn hdV_cont
        (fun x hx ↦ (hpt x hx).2.2.2.2.1)
        (fun x hx ↦ (hpt x hx).2.2.2.2.2.1)
        (fun x hx ↦ (hpt x hx).1)
        (fun x hx ↦ (hpt x hx).2.2.2.2.2.2.2.2.2.1)
        hμ_le_Q u
      exact ⟨hres.1, hres.2.1⟩
    refine ⟨hSteady, hsub, hH0, hV0, hdV0, huniq, hreg, hQ_bds, hLp_eq, ?_⟩
    obtain ⟨γ, hγ_pos, hΦ⟩ := hneg_int μ hμ_lt_a
    refine ⟨γ, hγ_pos, fun h v hdom ↦ ?_⟩
    let Q_orig := lyapWeightQ g μ (Hstar μ) (Vstar μ)
    have hQ_cd2 : ContDiff ℝ 2 Q_orig :=
      lyapWeightQ_contDiff_two hHe_cd2 hVe_cd3 fun t ↦ (hHe_pos t).ne'
    have hid := lyapunov_energy_identity (L := L) (g := g) (κ := κ) (μ := μ) (γ := γ)
      hμ.1 hκ.le hHe_cd2 hSteady.2.1
      (fun x hx ↦ by
        rw [uIcc_of_le hL.le] at hx
        exact hSteady.2.2.1 x hx)
      hQ_cd2 hdom.1 hdom.2.1
      (fun x ↦ ⟨by simp [Q_orig, lyapWeightQ_def], by simp [Q_orig, lyapWeightQ_def]⟩)
      (fun x ↦ lyapWeightQ_mul_linMatrixB_transpose (hHe_pos x).ne')
    have hint_le : lyapIntegralTerm L g κ μ γ (Hstar μ) (Vstar μ) Q_orig h v ≤ 0 :=
      lyapIntegralTerm_nonpos_of_interiorMatrixPhi_nonpos hL hμ.1.le
        (fun x _ ↦ (hHe_pos x).le) (fun x hx w ↦ (hΦ x hx w).1) h v
    have hbdry_le : lyapBoundaryTerm L g μ (Hstar μ) (Vstar μ) Q_orig h v ≤ 0 :=
      hbdry μ hμ_lt_b h v hdom
    have h_sv_fun : stateVec h v = fun x ↦ WithLp.toLp 2 ![h x, v x] :=
      funext fun _ ↦ stateVec_def h v _
    have hid' : 2 * (∫ x in (0 : ℝ)..L,
        dotProduct ![h x, v x]
          ((Q_orig x).mulVec (linDifferentialExpr g κ μ (Hstar μ) (Vstar μ) h v x).ofLp)) +
        γ * lyapFunctional L g μ (Hstar μ) (Vstar μ) (stateVec h v) =
        lyapIntegralTerm L g κ μ γ (Hstar μ) (Vstar μ) Q_orig h v +
        lyapBoundaryTerm L g μ (Hstar μ) (Vstar μ) Q_orig h v := by
      rw [h_sv_fun]
      exact hid
    linarith only [hid', hint_le, hbdry_le]

end Papers.arxiv_2603_06411

end

