module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_01447.Model
public import Papers.arxiv_2601_01447.TailIDE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Volterra Forcing, Kernel Bounds, and Boundary Limits on the Interior Interval

This module defines the coupling threshold $u_0 := \mu \mathbb{E}[\xi] + 1$, the interior source
function $H(u)$, the Volterra forcing function $f(u)$, and the Volterra kernel $K(u, y)$ from
Section 2, Lemma 2 of Platon Promyslov's *"On the integro-differential equation arising in the
ruin problem for annuity payment models"* (`arXiv:2601.01447`), and establishes their continuity,
right-limits as $u \downarrow 0$, and uniform bounds on $(0, u_0]$.

## Main declarations

* `Papers.arxiv_2601_01447.tailThreshold`,
  `Papers.arxiv_2601_01447.tailThreshold_gt`,
  `Papers.arxiv_2601_01447.tailThreshold_pos`.
* `Papers.arxiv_2601_01447.interiorSourceH`,
  `Papers.arxiv_2601_01447.interiorSourceH_nonneg`,
  `Papers.arxiv_2601_01447.interiorSourceH_mono`,
  `Papers.arxiv_2601_01447.interiorSourceH_le_sSup`,
  `Papers.arxiv_2601_01447.interiorSourceH_continuous`,
  `Papers.arxiv_2601_01447.interiorSourceH_zero_eq_tailCdfLeft`,
  `Papers.arxiv_2601_01447.tendsto_interiorSourceH_nhdsGT_zero`.
* `Papers.arxiv_2601_01447.volterraForcing`,
  `Papers.arxiv_2601_01447.volterraForcing_pos`,
  `Papers.arxiv_2601_01447.volterraForcing_continuousOn`,
  `Papers.arxiv_2601_01447.tendsto_volterraForcing_nhdsGT_zero`,
  `Papers.arxiv_2601_01447.exists_bound_volterraForcing`.
* `Papers.arxiv_2601_01447.volterraKernel`,
  `Papers.arxiv_2601_01447.volterraDelta`,
  `Papers.arxiv_2601_01447.volterraKernelBound`,
  `Papers.arxiv_2601_01447.volterraKernelBound_pos`,
  `Papers.arxiv_2601_01447.volterraKernel_nonneg`,
  `Papers.arxiv_2601_01447.volterraKernel_le_bound`,
  `Papers.arxiv_2601_01447.tendsto_volterraKernel_nhdsGT_zero`,
  `Papers.arxiv_2601_01447.volterraKernel_continuousOn`.

## Source correspondence

* Section 2, Lemma 2 (lines 257–306) and eqs. (11)–(12):
  `tailThreshold`, `interiorSourceH`, `volterraForcing`, `volterraKernel`, `volterraKernelBound`,
  and their regularity, limit, and bound theorems.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory BoundedContinuousFunction
open scoped Topology NNReal

namespace Papers.arxiv_2601_01447

/-! ### 1. Threshold Choice and Analytic Preliminaries -/

/-- Canonical threshold $u_0 := \mu \mathbb{E}[\xi] + 1 > \mu \mathbb{E}[\xi]$ for coupling
the interior and tail equations. -/
def tailThreshold (p : AnnuityParams) (ν : Measure ℝ) : ℝ :=
  p.mu * ∫ y, y ∂ν + 1

theorem tailThreshold_def (p : AnnuityParams) (ν : Measure ℝ) :
    tailThreshold p ν = p.mu * ∫ y, y ∂ν + 1 :=
  rfl

theorem tailThreshold_gt (p : AnnuityParams) (ν : Measure ℝ) :
    p.mu * ∫ y, y ∂ν < tailThreshold p ν := by
  rw [tailThreshold_def]
  linarith

theorem tailThreshold_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    0 < tailThreshold p ν := by
  rw [tailThreshold_def]
  linarith [mul_pos hp.mu_pos hν.expectation_pos]

private lemma u₀_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) : 0 < u₀ :=
  (mul_pos hp.mu_pos hν.expectation_pos).trans hu₀

private lemma tailSolution_abs_le {p : AnnuityParams} {ν : Measure ℝ} {u₀ x : ℝ}
    (hx : u₀ ≤ x) (hx_pos : 0 < x) :
    |tailSolution p ν u₀ x| ≤ ‖tailFixedPoint p ν u₀‖ * x ^ (-p.gamma) := by
  rw [tailSolution_of_mem p ν hx, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using (tailFixedPoint p ν u₀).norm_coe_le_norm ⟨x, hx⟩)
    (Real.rpow_nonneg hx_pos.le _)

private lemma integrableOn_tailSolution_Ioi {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    IntegrableOn (tailSolution p ν u₀) (Ioi u₀) volume := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  have hmeas : AEStronglyMeasurable (tailSolution p ν u₀) (volume.restrict (Ioi u₀)) :=
    ((tailSolution_continuousOn hp hν hγ0 hu₀).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have hdom : IntegrableOn (fun y : ℝ ↦ ‖tailFixedPoint p ν u₀‖ * y ^ (-p.gamma))
      (Ioi u₀) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hu₀_pos).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : u₀ < y)
  rw [Real.norm_eq_abs]
  exact tailSolution_abs_le hy.le (hu₀_pos.trans hy)

private lemma continuousOn_Icc_of_tendsto_nhdsGT {f : ℝ → ℝ} {b L : ℝ}
    (hf_cont : ContinuousOn f (Ioc 0 b))
    (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    ContinuousOn (fun x ↦ if x = 0 then L else f x) (Icc 0 b) := by
  let fExt : ℝ → ℝ := fun x ↦ if x = 0 then L else f x
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [ContinuousWithinAt, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_lim ε hε
    refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simpa [fExt] using hε
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy_pos.ne')]
      exact hδ hy_pos hdist
  · have hmem : Ioc 0 b ∈ 𝓝[Icc 0 b] x := by
      have hsub : Icc 0 b ∩ Ioi 0 = Ioc 0 b := by
        ext y
        simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩
      rw [← hsub]
      exact inter_mem_nhdsWithin (Icc 0 b) (isOpen_Ioi.mem_nhds hx_pos)
    have hcont_within : ContinuousWithinAt f (Icc 0 b) x :=
      (hf_cont x ⟨hx_pos, hx.2⟩).mono_of_mem_nhdsWithin hmem
    have hev : fExt =ᶠ[𝓝[Icc 0 b] x] f := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos)] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hy.ne'
    have hat : fExt x = f x := ite_eq_right_iff.mpr fun h ↦ absurd h hx_pos.ne'
    exact hcont_within.congr_of_eventuallyEq hev hat

private lemma tendsto_inv_integratingFactor_nhdsGT_zero {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) :
    Tendsto (fun u ↦ (integratingFactor p u)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun u ↦ (integratingFactor p u)⁻¹) =ᶠ[𝓝[>] 0]
      (fun u ↦ (u⁻¹) ^ p.gamma * Real.exp (-p.alpha * u⁻¹)) := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [integratingFactor_def, mul_inv, Real.inv_rpow hu.le, ← Real.exp_neg,
      div_eq_mul_inv, neg_mul]
  refine Tendsto.congr' heq.symm ?_
  exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p.gamma p.alpha hp.alpha_pos).comp
    tendsto_inv_nhdsGT_zero

private lemma integratingFactor_phi_continuousOn (p : AnnuityParams) :
    ContinuousOn (fun t : ℝ ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)) (Ioi 0) :=
  (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht))

private lemma hasDerivAt_neg_integratingFactor (p : AnnuityParams) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ -integratingFactor p x)
      ((p.alpha - p.gamma * t) * (t ^ (p.gamma - 2) * Real.exp (p.alpha / t))) t := by
  refine (hasDerivAt_integratingFactor p ht).neg.congr_deriv ?_
  ring

private lemma inv_integratingFactor_mul_integral_phi_bound {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) (hγ : 0 < p.gamma) {u δ : ℝ} (hu : 0 < u) (hle : u ≤ δ)
    (hδ : δ ≤ p.alpha / (2 * p.gamma)) :
    (integratingFactor p u)⁻¹ *
        ∫ t in u..δ, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) ≤ 2 / p.alpha ∧
      |(integratingFactor p u)⁻¹ *
          (∫ t in u..δ, t ^ (p.gamma - 2) * Real.exp (p.alpha / t)) - 1 / p.alpha| ≤
        integratingFactor p δ / (p.alpha * integratingFactor p u) +
          2 * p.gamma * δ / p.alpha ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)
  have hsub : uIcc u δ ⊆ Ioi 0 := by
    rw [uIcc_of_le hle]
    exact fun t ht ↦ lt_of_lt_of_le hu ht.1
  have hφ_cont : ContinuousOn φ (uIcc u δ) := (integratingFactor_phi_continuousOn p).mono hsub
  have hφ_int : IntervalIntegrable φ volume u δ := hφ_cont.intervalIntegrable
  have htφ_int : IntervalIntegrable (fun t ↦ t * φ t) volume u δ :=
    (continuousOn_id.mono hsub |>.mul hφ_cont).intervalIntegrable
  have hlin_int : IntervalIntegrable (fun t ↦ (p.alpha - p.gamma * t) * φ t) volume u δ := by
    have heq : (fun t ↦ (p.alpha - p.gamma * t) * φ t) =
        fun t ↦ p.alpha * φ t - p.gamma * (t * φ t) := by ext t; ring
    rw [heq]
    exact (hφ_int.const_mul p.alpha).sub (htφ_int.const_mul p.gamma)
  have hftc : ∫ t in u..δ, (p.alpha - p.gamma * t) * φ t =
      integratingFactor p u - integratingFactor p δ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_neg_integratingFactor p (hsub ht)) hlin_int
    linarith
  have hmono_le : ∀ t ∈ Icc u δ, φ t ≤ (2 / p.alpha) * ((p.alpha - p.gamma * t) * φ t) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have hφ_pos : 0 ≤ φ t :=
      mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le
    have hcoef : p.alpha / 2 ≤ p.alpha - p.gamma * t := by
      have hmul : p.gamma * t ≤ p.gamma * δ := mul_le_mul_of_nonneg_left ht.2 hγ.le
      have h2 : p.gamma * δ ≤ p.alpha / 2 := by
        calc p.gamma * δ ≤ p.gamma * (p.alpha / (2 * p.gamma)) :=
              mul_le_mul_of_nonneg_left hδ hγ.le
          _ = p.alpha / 2 := by field_simp [hγ.ne']
      linarith
    have h1 : 1 ≤ (2 / p.alpha) * (p.alpha - p.gamma * t) := by
      have ha : 0 < p.alpha := hp.alpha_pos
      calc (1 : ℝ) = (2 / p.alpha) * (p.alpha / 2) := by field_simp
        _ ≤ (2 / p.alpha) * (p.alpha - p.gamma * t) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
    calc φ t = 1 * φ t := (one_mul _).symm
      _ ≤ ((2 / p.alpha) * (p.alpha - p.gamma * t)) * φ t :=
          mul_le_mul_of_nonneg_right h1 hφ_pos
      _ = (2 / p.alpha) * ((p.alpha - p.gamma * t) * φ t) := by ring
  have hint_phi_le : ∫ t in u..δ, φ t ≤ (2 / p.alpha) * integratingFactor p u := by
    have hmono := intervalIntegral.integral_mono_on hle hφ_int (hlin_int.const_mul (2 / p.alpha))
      hmono_le
    rw [intervalIntegral.integral_const_mul, hftc] at hmono
    have hMδ_pos : 0 < integratingFactor p δ := integratingFactor_pos p (hu.trans_le hle)
    have hsub_le : integratingFactor p u - integratingFactor p δ ≤ integratingFactor p u := by
      linarith
    exact hmono.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity [hp.alpha_pos]))
  have hMu_pos : 0 < integratingFactor p u := integratingFactor_pos p hu
  have hbound1 : (integratingFactor p u)⁻¹ * ∫ t in u..δ, φ t ≤ 2 / p.alpha := by
    calc (integratingFactor p u)⁻¹ * ∫ t in u..δ, φ t
        ≤ (integratingFactor p u)⁻¹ * ((2 / p.alpha) * integratingFactor p u) :=
          mul_le_mul_of_nonneg_left hint_phi_le (inv_nonneg.mpr hMu_pos.le)
      _ = 2 / p.alpha := by field_simp [hMu_pos.ne']
  have hint_tphi_nonneg : 0 ≤ ∫ t in u..δ, t * φ t := by
    refine intervalIntegral.integral_nonneg hle fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    exact mul_nonneg ht_pos.le (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)
  have hint_tphi_le : ∫ t in u..δ, t * φ t ≤ δ * ((2 / p.alpha) * integratingFactor p u) := by
    have hmono := intervalIntegral.integral_mono_on hle htφ_int (hφ_int.const_mul δ)
      fun t ht ↦ mul_le_mul_of_nonneg_right ht.2
        (mul_nonneg (Real.rpow_nonneg (hu.trans_le ht.1).le _) (Real.exp_pos _).le)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hδ_nonneg : 0 ≤ δ := hu.le.trans hle
    exact hmono.trans (mul_le_mul_of_nonneg_left hint_phi_le hδ_nonneg)
  have hlin_split : p.alpha * (∫ t in u..δ, φ t) - p.gamma * (∫ t in u..δ, t * φ t) =
      integratingFactor p u - integratingFactor p δ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hφ_int.const_mul p.alpha) (htφ_int.const_mul p.gamma)]
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hftc
    ring
  have hdiff_eq : (integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t) - 1 / p.alpha =
      -(integratingFactor p δ / (p.alpha * integratingFactor p u)) +
        (p.gamma / (p.alpha * integratingFactor p u)) * ∫ t in u..δ, t * φ t := by
    have ha : p.alpha ≠ 0 := hp.alpha_pos.ne'
    have hMu : integratingFactor p u ≠ 0 := hMu_pos.ne'
    field_simp
    linarith
  have hbound2 : |(integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t) - 1 / p.alpha| ≤
      integratingFactor p δ / (p.alpha * integratingFactor p u) +
        2 * p.gamma * δ / p.alpha ^ 2 := by
    rw [hdiff_eq]
    have hMδ_pos : 0 < integratingFactor p δ := integratingFactor_pos p (hu.trans_le hle)
    have hterm1 : |-(integratingFactor p δ / (p.alpha * integratingFactor p u))| =
        integratingFactor p δ / (p.alpha * integratingFactor p u) := by
      rw [abs_neg, abs_of_nonneg (div_nonneg hMδ_pos.le (mul_pos hp.alpha_pos hMu_pos).le)]
    have hterm2 : |(p.gamma / (p.alpha * integratingFactor p u)) * ∫ t in u..δ, t * φ t| ≤
        2 * p.gamma * δ / p.alpha ^ 2 := by
      have hcoef_nn : 0 ≤ p.gamma / (p.alpha * integratingFactor p u) :=
        div_nonneg hγ.le (mul_pos hp.alpha_pos hMu_pos).le
      rw [abs_of_nonneg (mul_nonneg hcoef_nn hint_tphi_nonneg)]
      calc (p.gamma / (p.alpha * integratingFactor p u)) * ∫ t in u..δ, t * φ t
          ≤ (p.gamma / (p.alpha * integratingFactor p u)) *
              (δ * ((2 / p.alpha) * integratingFactor p u)) :=
            mul_le_mul_of_nonneg_left hint_tphi_le hcoef_nn
        _ = 2 * p.gamma * δ / p.alpha ^ 2 := by
            field_simp [hp.alpha_pos.ne', hMu_pos.ne']
    exact (abs_add_le _ _).trans (add_le_add (le_of_eq hterm1) hterm2)
  exact ⟨hbound1, hbound2⟩

private lemma tendsto_inv_integratingFactor_mul_integral {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) (hγ : 0 < p.gamma) {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ_int : ∀ u ∈ Ioc 0 a,
      IntervalIntegrable (fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ψ t) volume u a)
    {L : ℝ} (hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun u ↦ (integratingFactor p u)⁻¹ *
        ∫ t in u..a, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ψ t)
      (𝓝[>] 0) (𝓝 (L / p.alpha)) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε1 : 0 < p.alpha * ε / 8 := by positivity [hp.alpha_pos]
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hψ_lim (p.alpha * ε / 8) hε1
  let δ : ℝ := min (min a (p.alpha / (2 * p.gamma)))
    (min (η₁ / 2) (p.alpha ^ 2 * ε / (8 * p.gamma * (|L| + 1))))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < p.alpha / (2 * p.gamma) := div_pos hp.alpha_pos (mul_pos zero_lt_two hγ)
    have h2 : 0 < η₁ / 2 := half_pos hη₁_pos
    have h3 : 0 < p.alpha ^ 2 * ε / (8 * p.gamma * (|L| + 1)) := by
      positivity [hp.alpha_pos]
    exact lt_min (lt_min ha h1) (lt_min h2 h3)
  have hδ_le_a : δ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_half : δ ≤ p.alpha / (2 * p.gamma) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_η₁ : δ < η₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁_pos)
  have hδ_err : |L| * (2 * p.gamma * δ / p.alpha ^ 2) < ε / 4 := by
    have hδ_le : δ ≤ p.alpha ^ 2 * ε / (8 * p.gamma * (|L| + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc |L| * (2 * p.gamma * δ / p.alpha ^ 2)
        ≤ |L| * (2 * p.gamma * (p.alpha ^ 2 * ε / (8 * p.gamma * (|L| + 1))) / p.alpha ^ 2) := by
          gcongr
      _ = (|L| / (|L| + 1)) * (ε / 4) := by
          field_simp [hp.alpha_pos.ne', hγ.ne', show |L| + 1 ≠ 0 by linarith [abs_nonneg L]]
          calc |L| * 2 * p.alpha * 4 / p.alpha = (|L| * 8) * (p.alpha / p.alpha) := by ring
            _ = (|L| * 8) * 1 := by rw [div_self hp.alpha_pos.ne']
            _ = |L| * 8 := mul_one _
      _ < 1 * (ε / 4) := by
          have hpos : 0 < |L| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg L) zero_lt_one
          gcongr
          rw [div_lt_one hpos]
          linarith
      _ = ε / 4 := one_mul _
  let tailInt : ℝ := ∫ t in δ..a, φ t * ψ t
  let C_δ : ℝ := |L| * integratingFactor p δ / p.alpha + |tailInt| + 1
  have hC_δ_pos : 0 < C_δ := by
    have hnn : 0 ≤ |L| * integratingFactor p δ / p.alpha := by
      positivity [hp.alpha_pos, integratingFactor_pos p hδ_pos]
    dsimp only [C_δ]
    linarith [abs_nonneg tailInt]
  have hinv_lim := tendsto_inv_integratingFactor_nhdsGT_zero hp
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hinv_lim (ε / (4 * C_δ))
    (div_pos hε (mul_pos (by norm_num) hC_δ_pos))
  refine ⟨min δ η₂, lt_min hδ_pos hη₂_pos, fun u hu_pos hu_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hu_dist
  have hu_lt_δ : u < δ := hu_dist.trans_le (min_le_left _ _)
  have hu_lt_η₂ : u < η₂ := hu_dist.trans_le (min_le_right _ _)
  have hMu_pos : 0 < integratingFactor p u := integratingFactor_pos p hu_pos
  have hinv_small : (integratingFactor p u)⁻¹ * C_δ < ε / 4 := by
    have hd := hη₂ hu_pos (by simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_lt_η₂)
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hMu_pos)] at hd
    calc (integratingFactor p u)⁻¹ * C_δ < (ε / (4 * C_δ)) * C_δ :=
          mul_lt_mul_of_pos_right hd hC_δ_pos
      _ = ε / 4 := by field_simp [hC_δ_pos.ne']
  have hψ_u_a : IntervalIntegrable (fun t ↦ φ t * ψ t) volume u a :=
    hψ_int u ⟨hu_pos, hu_lt_δ.le.trans hδ_le_a⟩
  have hψ_u_δ : IntervalIntegrable (fun t ↦ φ t * ψ t) volume u δ :=
    hψ_u_a.mono_set (uIcc_subset_uIcc_left (uIcc_of_le (hu_lt_δ.le.trans hδ_le_a) ▸
      ⟨hu_lt_δ.le, hδ_le_a⟩))
  have hψ_δ_a : IntervalIntegrable (fun t ↦ φ t * ψ t) volume δ a :=
    hψ_u_a.mono_set (uIcc_subset_uIcc_right (uIcc_of_le (hu_lt_δ.le.trans hδ_le_a) ▸
      ⟨hu_lt_δ.le, hδ_le_a⟩))
  have hsub_uδ : uIcc u δ ⊆ Ioi 0 := by
    rw [uIcc_of_le hu_lt_δ.le]
    exact fun t ht ↦ lt_of_lt_of_le hu_pos ht.1
  have hφ_int : IntervalIntegrable φ volume u δ :=
    ((integratingFactor_phi_continuousOn p).mono hsub_uδ).intervalIntegrable
  have hsplit : ∫ t in u..a, φ t * ψ t = (∫ t in u..δ, φ t * ψ t) + tailInt :=
    (intervalIntegral.integral_add_adjacent_intervals hψ_u_δ hψ_δ_a).symm
  have hsplit_L : ∫ t in u..δ, φ t * ψ t =
      (∫ t in u..δ, φ t * (ψ t - L)) + L * ∫ t in u..δ, φ t := by
    have hL_int : IntervalIntegrable (fun t ↦ φ t * L) volume u δ := hφ_int.mul_const L
    have hdiff_int : IntervalIntegrable (fun t ↦ φ t * (ψ t - L)) volume u δ := by
      have heq : (fun t ↦ φ t * (ψ t - L)) = fun t ↦ φ t * ψ t - φ t * L := by ext t; ring
      rw [heq]
      exact hψ_u_δ.sub hL_int
    rw [mul_comm L, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add hdiff_int hL_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hdiff_bound : |∫ t in u..δ, φ t * (ψ t - L)| ≤
      (p.alpha * ε / 8) * ∫ t in u..δ, φ t := by
    have hmono := intervalIntegral.norm_integral_le_of_norm_le hu_lt_δ.le
      (f := fun t ↦ φ t * (ψ t - L)) (g := fun t ↦ (p.alpha * ε / 8) * φ t) ?_
      (hφ_int.const_mul _)
    · simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using hmono
    · refine Filter.Eventually.of_forall fun t ht ↦ ?_
      have ht_pos : 0 < t := hu_pos.trans ht.1
      have ht_dist : dist t 0 < η₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht.2.trans_lt hδ_lt_η₁
      have hψ_diff : |ψ t - L| ≤ p.alpha * ε / 8 :=
        (by simpa only [Real.dist_eq] using hη₁ ht_pos ht_dist : |ψ t - L| < p.alpha * ε / 8).le
      have hφ_nn : 0 ≤ φ t :=
        mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hψ_diff hφ_nn
  obtain ⟨hb1, hb2⟩ := inv_integratingFactor_mul_integral_phi_bound hp hγ hu_pos hu_lt_δ.le
    hδ_le_half
  have hdecomp : (integratingFactor p u)⁻¹ * (∫ t in u..a, φ t * ψ t) - L / p.alpha =
      (integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t * (ψ t - L)) +
        L * ((integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t) - 1 / p.alpha) +
        (integratingFactor p u)⁻¹ * tailInt := by
    rw [hsplit, hsplit_L]
    ring
  rw [Real.dist_eq, hdecomp]
  have h1 : |(integratingFactor p u)⁻¹ * ∫ t in u..δ, φ t * (ψ t - L)| ≤ ε / 4 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hMu_pos)]
    calc (integratingFactor p u)⁻¹ * |∫ t in u..δ, φ t * (ψ t - L)|
        ≤ (integratingFactor p u)⁻¹ * ((p.alpha * ε / 8) * ∫ t in u..δ, φ t) :=
          mul_le_mul_of_nonneg_left hdiff_bound (inv_nonneg.mpr hMu_pos.le)
      _ = (p.alpha * ε / 8) * ((integratingFactor p u)⁻¹ * ∫ t in u..δ, φ t) := by ring
      _ ≤ (p.alpha * ε / 8) * (2 / p.alpha) := mul_le_mul_of_nonneg_left hb1 hε1.le
      _ = (p.alpha / p.alpha) * (ε / 4) := by ring
      _ = 1 * (ε / 4) := by rw [div_self hp.alpha_pos.ne']
      _ = ε / 4 := one_mul _
  have h2 : |L * ((integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t) - 1 / p.alpha)| ≤
      (integratingFactor p u)⁻¹ * (|L| * integratingFactor p δ / p.alpha) +
        |L| * (2 * p.gamma * δ / p.alpha ^ 2) := by
    rw [abs_mul]
    calc |L| * |(integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t) - 1 / p.alpha|
        ≤ |L| * (integratingFactor p δ / (p.alpha * integratingFactor p u) +
            2 * p.gamma * δ / p.alpha ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (abs_nonneg L)
      _ = (integratingFactor p u)⁻¹ * (|L| * integratingFactor p δ / p.alpha) +
            |L| * (2 * p.gamma * δ / p.alpha ^ 2) := by
          ring
  have h3 : |(integratingFactor p u)⁻¹ * tailInt| = (integratingFactor p u)⁻¹ * |tailInt| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hMu_pos)]
  calc |(integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t * (ψ t - L)) +
          L * ((integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t) - 1 / p.alpha) +
          (integratingFactor p u)⁻¹ * tailInt|
      ≤ |(integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t * (ψ t - L)) +
            L * ((integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t) - 1 / p.alpha)| +
          |(integratingFactor p u)⁻¹ * tailInt| := abs_add_le _ _
    _ ≤ |(integratingFactor p u)⁻¹ * ∫ t in u..δ, φ t * (ψ t - L)| +
          |L * ((integratingFactor p u)⁻¹ * (∫ t in u..δ, φ t) - 1 / p.alpha)| +
          |(integratingFactor p u)⁻¹ * tailInt| := add_le_add_left (abs_add_le _ _) _
    _ ≤ ε / 4 + ((integratingFactor p u)⁻¹ * (|L| * integratingFactor p δ / p.alpha) +
            |L| * (2 * p.gamma * δ / p.alpha ^ 2)) +
          (integratingFactor p u)⁻¹ * |tailInt| := by
        rw [h3]
        exact add_le_add_left (add_le_add h1 h2) _
    _ ≤ ε / 4 + (integratingFactor p u)⁻¹ * C_δ + |L| * (2 * p.gamma * δ / p.alpha ^ 2) := by
        have hsum : (integratingFactor p u)⁻¹ * (|L| * integratingFactor p δ / p.alpha) +
              (integratingFactor p u)⁻¹ * |tailInt| ≤ (integratingFactor p u)⁻¹ * C_δ := by
          dsimp only [C_δ]
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (inv_nonneg.mpr hMu_pos.le)
        linarith
    _ < ε / 4 + ε / 4 + ε / 4 := add_lt_add (add_lt_add_right hinv_small _) hδ_err
    _ < ε := by linarith

/-! ### 2. Interior Source Term $H(u)$ -/

/-- Interior source function $H(u) := \mu \int_{u_0}^\infty g^*(y) \bar{F}(y - u)\,dy$. -/
def interiorSourceH (p : AnnuityParams) (ν : Measure ℝ) (u₀ u : ℝ) : ℝ :=
  p.mu * ∫ y in Ioi u₀, tailSolution p ν u₀ y * tailCdf ν (y - u)

theorem interiorSourceH_def (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ) :
    interiorSourceH p ν u₀ =
      fun u ↦ p.mu * ∫ y in Ioi u₀, tailSolution p ν u₀ y * tailCdf ν (y - u) :=
  rfl

@[simp]
theorem interiorSourceH_apply (p : AnnuityParams) (ν : Measure ℝ) (u₀ u : ℝ) :
    interiorSourceH p ν u₀ u =
      p.mu * ∫ y in Ioi u₀, tailSolution p ν u₀ y * tailCdf ν (y - u) :=
  rfl

private lemma integrableOn_interiorSourceH_integrand {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) :
    IntegrableOn (fun y ↦ tailSolution p ν u₀ y * tailCdf ν (y - u)) (Ioi u₀) volume := by
  have := hν.isProbabilityMeasure
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  have hmeas_g : AEStronglyMeasurable (tailSolution p ν u₀) (volume.restrict (Ioi u₀)) :=
    ((tailSolution_continuousOn hp hν hγ0 hu₀).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have hmeas_F : AEStronglyMeasurable (fun y ↦ tailCdf ν (y - u))
      (volume.restrict (Ioi u₀)) :=
    ((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  refine (integrableOn_tailSolution_Ioi hp hν hγ hu₀).mono' (hmeas_g.mul hmeas_F) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hg_pos := tailSolution_pos hp hν hγ0 hu₀ y hy.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg_pos, abs_of_nonneg (tailCdf_nonneg ν _)]
  exact mul_le_of_le_one_right hg_pos.le (tailCdf_le_one ν _)

theorem interiorSourceH_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) :
    0 ≤ interiorSourceH p ν u₀ u := by
  rw [interiorSourceH_apply]
  refine mul_nonneg hp.mu_pos.le (setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_)
  exact mul_nonneg (tailSolution_pos hp hν (zero_lt_one.trans hγ) hu₀ y hy.le).le
    (tailCdf_nonneg ν _)

theorem interiorSourceH_mono {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Monotone (interiorSourceH p ν u₀) := by
  have := hν.isProbabilityMeasure
  intro u₁ u₂ hu
  rw [interiorSourceH_apply, interiorSourceH_apply]
  refine mul_le_mul_of_nonneg_left ?_ hp.mu_pos.le
  refine setIntegral_mono_on (integrableOn_interiorSourceH_integrand hp hν hγ hu₀ u₁)
    (integrableOn_interiorSourceH_integrand hp hν hγ hu₀ u₂) measurableSet_Ioi fun y hy ↦ ?_
  exact mul_le_mul_of_nonneg_left ((tailCdf_antitone ν) (sub_le_sub_left hu y))
    (tailSolution_pos hp hν (zero_lt_one.trans hγ) hu₀ y hy.le).le

private lemma bddAbove_tailSolution_image {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    BddAbove (tailSolution p ν u₀ '' Ici u₀) := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  refine ⟨‖tailFixedPoint p ν u₀‖ * u₀ ^ (-p.gamma), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy_pos : 0 < y := hu₀_pos.trans_le hy
  calc tailSolution p ν u₀ y ≤ |tailSolution p ν u₀ y| := le_abs_self _
    _ ≤ ‖tailFixedPoint p ν u₀‖ * y ^ (-p.gamma) := tailSolution_abs_le hy hy_pos
    _ ≤ ‖tailFixedPoint p ν u₀‖ * u₀ ^ (-p.gamma) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hu₀_pos hy (neg_nonpos.mpr hγ.le)) (norm_nonneg _)

theorem interiorSourceH_le_sSup {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {u : ℝ} (hu : u ≤ u₀) :
    interiorSourceH p ν u₀ u ≤
      p.mu * sSup (tailSolution p ν u₀ '' Ici u₀) * ∫ y, y ∂ν := by
  have := hν.isProbabilityMeasure
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  have hbdd : BddAbove (tailSolution p ν u₀ '' Ici u₀) :=
    bddAbove_tailSolution_image hp hν hγ0 hu₀
  let S : ℝ := sSup (tailSolution p ν u₀ '' Ici u₀)
  have hS_nonneg : 0 ≤ S :=
    (tailSolution_pos hp hν hγ0 hu₀ u₀ self_mem_Ici).le.trans
      (le_csSup hbdd (mem_image_of_mem _ self_mem_Ici))
  have hmap : (volume.restrict (Ioi (u₀ - u))).map (u + ·) = volume.restrict (Ioi u₀) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_add u) hs,
      Measure.restrict_apply ((measurable_const_add u) hs), Measure.restrict_apply hs]
    have hpre : (u + ·) ⁻¹' s ∩ Ioi (u₀ - u) = (u + ·) ⁻¹' (s ∩ Ioi u₀) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [hpre, ← Measure.map_apply (measurable_const_add u) (hs.inter measurableSet_Ioi),
      map_add_left_eq_self]
  have hint_tail : IntegrableOn (fun y ↦ tailCdf ν (y - u)) (Ioi u₀) volume := by
    have hint0 : Integrable (tailCdf ν) (volume.restrict (Ioi (u₀ - u))) :=
      (integral_tailCdf_Ioi_eq hν).1.mono_set (Ioi_subset_Ioi (sub_nonneg.mpr hu))
    dsimp only [IntegrableOn]
    rw [← hmap]
    refine (integrable_map_measure
      (((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable)
      (measurable_const_add u).aemeasurable).mpr ?_
    exact hint0.congr (.of_forall fun x ↦ by simp [Function.comp_def])
  have hint_eq : ∫ y in Ioi u₀, tailCdf ν (y - u) = ∫ z in Ioi (u₀ - u), tailCdf ν z := by
    rw [← hmap, integral_map (measurable_const_add u).aemeasurable]
    · refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      simp
    · exact ((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  have hint_le : ∫ y in Ioi u₀, tailCdf ν (y - u) ≤ ∫ y, y ∂ν := by
    rw [hint_eq, ← (integral_tailCdf_Ioi_eq hν).2]
    exact setIntegral_mono_set (integral_tailCdf_Ioi_eq hν).1
      (.of_forall fun z ↦ tailCdf_nonneg ν z)
      (ae_of_all _ fun z hz ↦ Ioi_subset_Ioi (sub_nonneg.mpr hu) hz)
  rw [interiorSourceH_apply]
  have hint_g : ∫ y in Ioi u₀, tailSolution p ν u₀ y * tailCdf ν (y - u) ≤
      ∫ y in Ioi u₀, S * tailCdf ν (y - u) := by
    refine setIntegral_mono_on (integrableOn_interiorSourceH_integrand hp hν hγ hu₀ u)
      (hint_tail.const_mul S) measurableSet_Ioi fun y hy ↦ ?_
    exact mul_le_mul_of_nonneg_right (le_csSup hbdd (mem_image_of_mem _ hy.le))
      (tailCdf_nonneg ν _)
  rw [integral_const_mul] at hint_g
  calc p.mu * ∫ y in Ioi u₀, tailSolution p ν u₀ y * tailCdf ν (y - u)
      ≤ p.mu * (S * ∫ y in Ioi u₀, tailCdf ν (y - u)) :=
        mul_le_mul_of_nonneg_left hint_g hp.mu_pos.le
    _ ≤ p.mu * (S * ∫ y, y ∂ν) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hS_nonneg) hp.mu_pos.le
    _ = p.mu * S * ∫ y, y ∂ν := by ring

theorem interiorSourceH_continuous {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Continuous (interiorSourceH p ν u₀) := by
  have := hν.isProbabilityMeasure
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, interiorSourceH_apply]
  refine Tendsto.const_mul p.mu ?_
  have hD_null : volume ((fun z ↦ u + z) '' {z : ℝ | ¬ContinuousAt (tailCdf ν) z}) = 0 :=
    ((tailCdf_antitone ν).countable_not_continuousAt.image _).measure_zero _
  refine tendsto_integral_filter_of_dominated_convergence (tailSolution p ν u₀) ?_ ?_
    (integrableOn_tailSolution_Ioi hp hν hγ hu₀) ?_
  · refine .of_forall fun x ↦ ?_
    have hmeas_g : AEStronglyMeasurable (tailSolution p ν u₀) (volume.restrict (Ioi u₀)) :=
      ((tailSolution_continuousOn hp hν hγ0 hu₀).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    exact hmeas_g.mul
      ((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  · refine .of_forall fun x ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun y hy ↦ ?_)
    have hg_pos := tailSolution_pos hp hν hγ0 hu₀ y hy.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg_pos, abs_of_nonneg (tailCdf_nonneg ν _)]
    exact mul_le_of_le_one_right hg_pos.le (tailCdf_le_one ν _)
  · have h_ae : ∀ᵐ y ∂(volume.restrict (Ioi u₀)),
        y ∉ (fun z ↦ u + z) '' {z : ℝ | ¬ContinuousAt (tailCdf ν) z} :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hD_null)
    filter_upwards [h_ae] with y hy
    have hcont_at : ContinuousAt (tailCdf ν) (y - u) := by
      by_contra hnc
      exact hy ⟨y - u, hnc, by ring⟩
    exact tendsto_const_nhds.mul (hcont_at.tendsto.comp (tendsto_const_nhds.sub tendsto_id))

theorem interiorSourceH_zero_eq_tailCdfLeft (p : AnnuityParams)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {u₀ : ℝ} :
    interiorSourceH p ν u₀ 0 =
      p.mu * ∫ y in Ioi u₀, tailSolution p ν u₀ y * tailCdfLeft ν y := by
  have := hν.isProbabilityMeasure
  rw [interiorSourceH_apply]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [tailCdfLeft_ae_eq ν] with y hy _
  rw [sub_zero, hy]

theorem tendsto_interiorSourceH_nhdsGT_zero {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Tendsto (interiorSourceH p ν u₀) (𝓝[>] 0) (𝓝 (interiorSourceH p ν u₀ 0)) :=
  (interiorSourceH_continuous hp hν hγ hu₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-! ### 3. Volterra Forcing $f(u)$ and Kernel $K(u, y)$ -/

/-- Volterra forcing function
$$f(u) := \frac{M(u_0)}{M(u)} g^*(u_0) + \frac{1}{M(u)} \int_u^{u_0} t^{\gamma - 2}
  e^{\alpha / t} H(t)\,dt.$$ -/
def volterraForcing (p : AnnuityParams) (ν : Measure ℝ) (u₀ u : ℝ) : ℝ :=
  (integratingFactor p u₀ / integratingFactor p u) * tailSolution p ν u₀ u₀ +
    (integratingFactor p u)⁻¹ *
      ∫ t in u..u₀, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t

theorem volterraForcing_def (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ) :
    volterraForcing p ν u₀ = fun u ↦
      (integratingFactor p u₀ / integratingFactor p u) * tailSolution p ν u₀ u₀ +
        (integratingFactor p u)⁻¹ *
          ∫ t in u..u₀, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t :=
  rfl

@[simp]
theorem volterraForcing_apply (p : AnnuityParams) (ν : Measure ℝ) (u₀ u : ℝ) :
    volterraForcing p ν u₀ u =
      (integratingFactor p u₀ / integratingFactor p u) * tailSolution p ν u₀ u₀ +
        (integratingFactor p u)⁻¹ *
          ∫ t in u..u₀, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t :=
  rfl

theorem volterraForcing_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {u : ℝ} (hu : u ∈ Ioc 0 u₀) :
    0 < volterraForcing p ν u₀ u := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  have hterm1 : 0 < (integratingFactor p u₀ / integratingFactor p u) *
      tailSolution p ν u₀ u₀ :=
    mul_pos (div_pos (integratingFactor_pos p hu₀_pos) (integratingFactor_pos p hu.1))
      (tailSolution_pos hp hν (zero_lt_one.trans hγ) hu₀ u₀ self_mem_Ici)
  have hint_nn : 0 ≤ ∫ t in u..u₀,
      t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t := by
    refine intervalIntegral.integral_nonneg hu.2 fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hu.1 ht.1
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)
      (interiorSourceH_nonneg hp hν hγ hu₀ t)
  have hterm2 : 0 ≤ (integratingFactor p u)⁻¹ * ∫ t in u..u₀,
      t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t :=
    mul_nonneg (inv_nonneg.mpr (integratingFactor_pos p hu.1).le) hint_nn
  rw [volterraForcing_apply]
  exact add_pos_of_pos_of_nonneg hterm1 hterm2

private lemma continuousOn_intervalIntegral_left {φ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hφ : ContinuousOn φ (Ioi 0)) :
    ContinuousOn (fun u ↦ ∫ t in u..b, φ t) (Ioi 0) := by
  intro u (hu : 0 < u)
  let a : ℝ := min u b / 2
  have ha_pos : 0 < a := half_pos (lt_min hu hb)
  have ha_lt_u : a < u := (half_lt_self (lt_min hu hb)).trans_le (min_le_left _ _)
  have ha_le_b : a ≤ b := (half_lt_self (lt_min hu hb)).le.trans (min_le_right _ _)
  let φ' : ℝ → ℝ := fun t ↦ φ (max a t)
  have hφ'_cont : Continuous φ' :=
    hφ.comp_continuous (continuous_const.max continuous_id)
      fun t ↦ ha_pos.trans_le (le_max_left a t)
  have hcont_at : ContinuousAt (fun x ↦ ∫ t in x..b, φ' t) u :=
    (intervalIntegral.integral_hasDerivAt_left (hφ'_cont.intervalIntegrable u b)
      hφ'_cont.stronglyMeasurable.stronglyMeasurableAtFilter hφ'_cont.continuousAt).continuousAt
  have hev : (fun x ↦ ∫ t in x..b, φ t) =ᶠ[𝓝 u] (fun x ↦ ∫ t in x..b, φ' t) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha_lt_u] with x (hx : a < x)
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hmin : a ≤ min x b := le_min hx.le ha_le_b
    have ht' : t ∈ Icc (min x b) (max x b) := by simpa [uIcc] using ht
    exact congrArg φ (max_eq_right (hmin.trans ht'.1)).symm
  exact (hcont_at.congr hev.symm).continuousWithinAt

theorem volterraForcing_continuousOn {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContinuousOn (volterraForcing p ν u₀) (Ioi 0) := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  have hM_cont : ContinuousOn (integratingFactor p) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht))
  have hM_inv : ContinuousOn (fun u ↦ (integratingFactor p u)⁻¹) (Ioi 0) :=
    hM_cont.inv₀ fun u hu ↦ (integratingFactor_pos p hu).ne'
  have h_ig_cont : ContinuousOn
      (fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t) (Ioi 0) :=
    (integratingFactor_phi_continuousOn p).mul
      (interiorSourceH_continuous hp hν hγ hu₀).continuousOn
  have h_int_cont : ContinuousOn
      (fun u ↦ ∫ t in u..u₀,
        t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t) (Ioi 0) :=
    continuousOn_intervalIntegral_left hu₀_pos h_ig_cont
  have heq : volterraForcing p ν u₀ = fun u ↦
      (integratingFactor p u₀ * tailSolution p ν u₀ u₀) * (integratingFactor p u)⁻¹ +
        (integratingFactor p u)⁻¹ * ∫ t in u..u₀,
          t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t := by
    ext u
    rw [volterraForcing_apply]
    ring
  rw [heq]
  exact (continuousOn_const.mul hM_inv).add (hM_inv.mul h_int_cont)

theorem tendsto_volterraForcing_nhdsGT_zero {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Tendsto (volterraForcing p ν u₀) (𝓝[>] 0) (𝓝 (interiorSourceH p ν u₀ 0 / p.alpha)) := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  have h1 : Tendsto (fun u ↦ (integratingFactor p u₀ / integratingFactor p u) *
      tailSolution p ν u₀ u₀) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun u ↦ (integratingFactor p u₀ / integratingFactor p u) *
        tailSolution p ν u₀ u₀) =
        fun u ↦ (integratingFactor p u₀ * tailSolution p ν u₀ u₀) *
          (integratingFactor p u)⁻¹ := by
      ext u; ring
    rw [heq]
    simpa only [mul_zero] using
      (tendsto_inv_integratingFactor_nhdsGT_zero hp).const_mul
        (integratingFactor p u₀ * tailSolution p ν u₀ u₀)
  have h_ig_cont : ContinuousOn
      (fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t) (Ioi 0) :=
    (integratingFactor_phi_continuousOn p).mul
      (interiorSourceH_continuous hp hν hγ hu₀).continuousOn
  have h_int : ∀ u ∈ Ioc 0 u₀,
      IntervalIntegrable (fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) *
        interiorSourceH p ν u₀ t) volume u u₀ := by
    intro u hu
    refine (h_ig_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hu.2]
    exact fun t ht ↦ lt_of_lt_of_le hu.1 ht.1
  have h2 : Tendsto (fun u ↦ (integratingFactor p u)⁻¹ *
      ∫ t in u..u₀, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t)
      (𝓝[>] 0) (𝓝 (interiorSourceH p ν u₀ 0 / p.alpha)) :=
    tendsto_inv_integratingFactor_mul_integral hp hγ0 hu₀_pos h_int
      (tendsto_interiorSourceH_nhdsGT_zero hp hν hγ hu₀)
  have hsum := h1.add h2
  simpa only [volterraForcing_def, zero_add] using hsum

theorem exists_bound_volterraForcing {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∃ C ≥ 0, ∀ u ∈ Ioc 0 u₀,
      0 ≤ volterraForcing p ν u₀ u ∧ volterraForcing p ν u₀ u ≤ C := by
  let fExt : ℝ → ℝ := fun u ↦
    if u = 0 then interiorSourceH p ν u₀ 0 / p.alpha else volterraForcing p ν u₀ u
  have hf_cont : ContinuousOn fExt (Icc 0 u₀) :=
    continuousOn_Icc_of_tendsto_nhdsGT
      ((volterraForcing_continuousOn hp hν hγ hu₀).mono fun _ hu ↦ hu.1)
      (tendsto_volterraForcing_nhdsGT_zero hp hν hγ hu₀)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  refine ⟨max C₀ 0, le_max_right C₀ 0, fun u hu ↦ ?_⟩
  have hnonneg : 0 ≤ volterraForcing p ν u₀ u := (volterraForcing_pos hp hν hγ hu₀ hu).le
  have hmem : u ∈ Icc 0 u₀ := ⟨hu.1.le, hu.2⟩
  have heq : fExt u = volterraForcing p ν u₀ u :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.ne'
  have hle : volterraForcing p ν u₀ u ≤ C₀ := by
    calc volterraForcing p ν u₀ u = fExt u := heq.symm
      _ ≤ ‖fExt u‖ := Real.le_norm_self _
      _ ≤ C₀ := hC₀ u hmem
  exact ⟨hnonneg, hle.trans (le_max_left C₀ 0)⟩

/-- Volterra kernel
$$K(u, y) := \frac{\mu}{M(u)} \int_u^y t^{\gamma - 2} e^{\alpha / t} \bar{F}(y - t)\,dt.$$ -/
def volterraKernel (p : AnnuityParams) (ν : Measure ℝ) (u y : ℝ) : ℝ :=
  (p.mu / integratingFactor p u) *
    ∫ t in u..y, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t)

theorem volterraKernel_def (p : AnnuityParams) (ν : Measure ℝ) :
    volterraKernel p ν = fun u y ↦
      (p.mu / integratingFactor p u) *
        ∫ t in u..y, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t) :=
  rfl

@[simp]
theorem volterraKernel_apply (p : AnnuityParams) (ν : Measure ℝ) (u y : ℝ) :
    volterraKernel p ν u y =
      (p.mu / integratingFactor p u) *
        ∫ t in u..y, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t) :=
  rfl

/-- Auxiliary threshold $\delta := \min(u_0, \alpha / (2\gamma))$ used to establish the uniform
constant bound on $K(u, y)$. -/
def volterraDelta (p : AnnuityParams) (u₀ : ℝ) : ℝ :=
  min u₀ (p.alpha / (2 * p.gamma))

theorem volterraDelta_def (p : AnnuityParams) (u₀ : ℝ) :
    volterraDelta p u₀ = min u₀ (p.alpha / (2 * p.gamma)) :=
  rfl

theorem volterraDelta_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p) (hγ : 0 < p.gamma)
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    0 < volterraDelta p u₀ :=
  lt_min hu₀ (div_pos hp.alpha_pos (mul_pos zero_lt_two hγ))

/-- Uniform constant upper bound $C_K > 0$ on $K(u, y)$ for $0 < u \le y \le u_0$. -/
def volterraKernelBound (p : AnnuityParams) (u₀ : ℝ) : ℝ :=
  let δ := volterraDelta p u₀
  p.mu * (2 / p.alpha +
    (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ) * u₀ /
      (δ ^ p.gamma * Real.exp (p.alpha / u₀)))

theorem volterraKernelBound_def (p : AnnuityParams) (u₀ : ℝ) :
    volterraKernelBound p u₀ =
      let δ := volterraDelta p u₀
      p.mu * (2 / p.alpha +
        (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ) * u₀ /
          (δ ^ p.gamma * Real.exp (p.alpha / u₀))) :=
  rfl

theorem volterraKernelBound_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    (hγ : 0 < p.gamma) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    0 < volterraKernelBound p u₀ := by
  have hδ : 0 < volterraDelta p u₀ := volterraDelta_pos hp hγ hu₀
  rw [volterraKernelBound_def]
  have h1 : 0 < 2 / p.alpha := div_pos zero_lt_two hp.alpha_pos
  have h2 : 0 ≤ (u₀ ^ (p.gamma - 2) + (volterraDelta p u₀) ^ (p.gamma - 2)) *
      Real.exp (p.alpha / volterraDelta p u₀) * u₀ /
        ((volterraDelta p u₀) ^ p.gamma * Real.exp (p.alpha / u₀)) := by
    positivity
  exact mul_pos hp.mu_pos (add_pos_of_pos_of_nonneg h1 h2)

theorem volterraKernel_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} {u y : ℝ} (hu : 0 < u) (hle : u ≤ y) :
    0 ≤ volterraKernel p ν u y := by
  rw [volterraKernel_apply]
  refine mul_nonneg (div_nonneg hp.mu_pos.le (integratingFactor_pos p hu).le) ?_
  refine intervalIntegral.integral_nonneg hle fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)
    (tailCdf_nonneg ν _)

private lemma intervalIntegrable_kernel_integrand (p : AnnuityParams) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {a b y : ℝ} (ha : 0 < a) (hle : a ≤ b) :
    IntervalIntegrable (fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t))
      volume a b := by
  have hsub : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hle]
    exact fun t ht ↦ lt_of_lt_of_le ha ht.1
  have hφ_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)) volume a b :=
    ((integratingFactor_phi_continuousOn p).mono hsub).intervalIntegrable
  have hmeas : AEStronglyMeasurable
      (fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t))
      (volume.restrict (uIoc a b)) :=
    (((measurable_id.pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))).mul
      ((measurable_tailCdf ν).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  refine hφ_int.mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le hle] at ht
  have ht_pos : 0 < t := ha.trans ht.1
  have hφ_nn : 0 ≤ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) :=
    mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg (tailCdf_nonneg ν _)]
  exact mul_le_of_le_one_right hφ_nn (tailCdf_le_one ν _)

private lemma integratingFactor_ge_on_Ioc {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    (hγ : 0 < p.gamma) {u₀ u : ℝ} (hu : u ∈ Ioc 0 u₀) :
    (volterraDelta p u₀) ^ p.gamma * Real.exp (p.alpha / u₀) ≤ integratingFactor p u := by
  let δ := volterraDelta p u₀
  have hu₀_pos : 0 < u₀ := hu.1.trans_le hu.2
  have hδ_pos : 0 < δ := volterraDelta_pos hp hγ hu₀_pos
  have hδ_le_u₀ : δ ≤ u₀ := min_le_left _ _
  have hδ_le_half : δ ≤ p.alpha / (2 * p.gamma) := min_le_right _ _
  have hMδ_ge : δ ^ p.gamma * Real.exp (p.alpha / u₀) ≤ integratingFactor p δ := by
    rw [integratingFactor_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hδ_pos.le _)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hp.alpha_pos.le hδ_pos hδ_le_u₀)
  rcases le_or_gt δ u with hδu | huδ
  · rw [integratingFactor_def]
    have hp1 : δ ^ p.gamma ≤ u ^ p.gamma := Real.rpow_le_rpow hδ_pos.le hδu hγ.le
    have hp2 : Real.exp (p.alpha / u₀) ≤ Real.exp (p.alpha / u) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hp.alpha_pos.le hu.1 hu.2)
    exact mul_le_mul hp1 hp2 (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _)
  · refine hMδ_ge.trans ?_
    have hsub : uIcc u δ ⊆ Ioi 0 := by
      rw [uIcc_of_le huδ.le]
      exact fun t ht ↦ lt_of_lt_of_le hu.1 ht.1
    have hφ_int : IntervalIntegrable
        (fun t : ℝ ↦ (p.alpha - p.gamma * t) * (t ^ (p.gamma - 2) * Real.exp (p.alpha / t)))
        volume u δ := by
      have hc : ContinuousOn
          (fun t : ℝ ↦ (p.alpha - p.gamma * t) * (t ^ (p.gamma - 2) * Real.exp (p.alpha / t)))
          (Ioi 0) :=
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
          (integratingFactor_phi_continuousOn p)
      exact (hc.mono hsub).intervalIntegrable
    have hftc : ∫ t in u..δ,
        (p.alpha - p.gamma * t) * (t ^ (p.gamma - 2) * Real.exp (p.alpha / t)) =
        integratingFactor p u - integratingFactor p δ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_neg_integratingFactor p (hsub ht)) hφ_int
      linarith
    have hint_nn : 0 ≤ ∫ t in u..δ,
        (p.alpha - p.gamma * t) * (t ^ (p.gamma - 2) * Real.exp (p.alpha / t)) := by
      refine intervalIntegral.integral_nonneg huδ.le fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hu.1 ht.1
      have hcoef : 0 ≤ p.alpha - p.gamma * t := by
        have h1 : p.gamma * t ≤ p.gamma * δ := mul_le_mul_of_nonneg_left ht.2 hγ.le
        have h2 : p.gamma * δ ≤ p.alpha / 2 := by
          calc p.gamma * δ ≤ p.gamma * (p.alpha / (2 * p.gamma)) :=
                mul_le_mul_of_nonneg_left hδ_le_half hγ.le
            _ = p.alpha / 2 := by field_simp [hγ.ne']
        linarith [hp.alpha_pos]
      exact mul_nonneg hcoef (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)
    linarith [hftc, hint_nn]

theorem volterraKernel_le_bound {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ u y : ℝ}
    (hu : 0 < u) (huy : u ≤ y) (hyu₀ : y ≤ u₀) :
    volterraKernel p ν u y ≤ volterraKernelBound p u₀ := by
  have := hν.isProbabilityMeasure
  have hu₀_pos : 0 < u₀ := hu.trans_le (huy.trans hyu₀)
  let δ := volterraDelta p u₀
  have hδ_pos : 0 < δ := volterraDelta_pos hp hγ hu₀_pos
  have hδ_le_u₀ : δ ≤ u₀ := min_le_left _ _
  have hδ_le_half : δ ≤ p.alpha / (2 * p.gamma) := min_le_right _ _
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)
  have hsub_uy : uIcc u y ⊆ Ioi 0 := by
    rw [uIcc_of_le huy]
    exact fun t ht ↦ lt_of_lt_of_le hu ht.1
  have hφ_int_uy : IntervalIntegrable φ volume u y :=
    ((integratingFactor_phi_continuousOn p).mono hsub_uy).intervalIntegrable
  have hk_le_φ : ∫ t in u..y, φ t * tailCdf ν (y - t) ≤ ∫ t in u..y, φ t := by
    refine intervalIntegral.integral_mono_on huy
      (intervalIntegrable_kernel_integrand p hu huy) hφ_int_uy fun t ht ↦ ?_
    have hφ_nn : 0 ≤ φ t :=
      mul_nonneg (Real.rpow_nonneg (hu.trans_le ht.1).le _) (Real.exp_pos _).le
    exact mul_le_of_le_one_right hφ_nn (tailCdf_le_one ν _)
  have hupper_on : ∀ a b : ℝ, δ ≤ a → a ≤ b → b ≤ u₀ →
      ∫ t in a..b, φ t ≤
        (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ) * u₀ := by
    intro a b hδa hab hbu₀
    have ha_pos : 0 < a := hδ_pos.trans_le hδa
    have hsub_ab : uIcc a b ⊆ Ioi 0 := by
      rw [uIcc_of_le hab]
      exact fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
    have hφ_int_ab : IntervalIntegrable φ volume a b :=
      ((integratingFactor_phi_continuousOn p).mono hsub_ab).intervalIntegrable
    let B : ℝ := (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ)
    have hmono := intervalIntegral.integral_mono_on hab hφ_int_ab
      (intervalIntegrable_const (c := B)) fun t ht ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : b - a ≤ u₀ := by linarith
      have hB_nn : 0 ≤ B := by positivity
      exact hmono.trans (by
        calc (b - a) * B ≤ u₀ * B := mul_le_mul_of_nonneg_right hlen hB_nn
          _ = (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ) * u₀ := by
              dsimp only [B]; ring)
    · have ht_pos : 0 < t := ha_pos.trans_le ht.1
      have hδt : δ ≤ t := hδa.trans ht.1
      have htu₀ : t ≤ u₀ := ht.2.trans hbu₀
      have hexp : Real.exp (p.alpha / t) ≤ Real.exp (p.alpha / δ) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hp.alpha_pos.le hδ_pos hδt)
      have hrpow : t ^ (p.gamma - 2) ≤ u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2) := by
        rcases le_or_gt 0 (p.gamma - 2) with hge | hlt
        · have hle : t ^ (p.gamma - 2) ≤ u₀ ^ (p.gamma - 2) :=
            Real.rpow_le_rpow ht_pos.le htu₀ hge
          linarith [Real.rpow_nonneg hδ_pos.le (p.gamma - 2)]
        · have hle : t ^ (p.gamma - 2) ≤ δ ^ (p.gamma - 2) :=
            Real.rpow_le_rpow_of_nonpos hδ_pos hδt hlt.le
          linarith [Real.rpow_nonneg hu₀_pos.le (p.gamma - 2)]
      exact mul_le_mul hrpow hexp (Real.exp_pos _).le (by positivity)
  have hMu_pos : 0 < integratingFactor p u := integratingFactor_pos p hu
  have hMu_ge : δ ^ p.gamma * Real.exp (p.alpha / u₀) ≤ integratingFactor p u :=
    integratingFactor_ge_on_Ioc hp hγ ⟨hu, huy.trans hyu₀⟩
  have hmain_int : (integratingFactor p u)⁻¹ * ∫ t in u..y, φ t ≤
      2 / p.alpha +
        (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ) * u₀ /
          (δ ^ p.gamma * Real.exp (p.alpha / u₀)) := by
    let B₀ : ℝ := (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ) * u₀
    have hB₀_nn : 0 ≤ B₀ := by positivity
    have hm₁_pos : 0 < δ ^ p.gamma * Real.exp (p.alpha / u₀) := by positivity
    rcases le_or_gt y δ with hyδ | hδy
    · have hb1 := (inv_integratingFactor_mul_integral_phi_bound hp hγ hu huy
        (hyδ.trans hδ_le_half)).1
      have hterm_nn : 0 ≤ B₀ / (δ ^ p.gamma * Real.exp (p.alpha / u₀)) :=
        div_nonneg hB₀_nn hm₁_pos.le
      linarith
    · rcases le_or_gt δ u with hδu | huδ
      · have h1 : ∫ t in u..y, φ t ≤ B₀ := hupper_on u y hδu huy hyu₀
        have h2 : (integratingFactor p u)⁻¹ * ∫ t in u..y, φ t ≤
            B₀ / (δ ^ p.gamma * Real.exp (p.alpha / u₀)) := by
          rw [div_eq_mul_inv, mul_comm B₀]
          exact mul_le_mul (inv_anti₀ hm₁_pos hMu_ge) h1
            (intervalIntegral.integral_nonneg huy fun t ht ↦
              mul_nonneg (Real.rpow_nonneg (hu.trans_le ht.1).le _) (Real.exp_pos _).le)
            (inv_nonneg.mpr hm₁_pos.le)
        linarith [div_pos zero_lt_two hp.alpha_pos]
      · have hδ_mem : δ ∈ uIcc u y := uIcc_of_le huy ▸ ⟨huδ.le, hδy.le⟩
        have hφ_int_uδ : IntervalIntegrable φ volume u δ :=
          hφ_int_uy.mono_set (uIcc_subset_uIcc_left hδ_mem)
        have hφ_int_δy : IntervalIntegrable φ volume δ y :=
          hφ_int_uy.mono_set (uIcc_subset_uIcc_right hδ_mem)
        have hsplit : ∫ t in u..y, φ t = (∫ t in u..δ, φ t) + ∫ t in δ..y, φ t :=
          (intervalIntegral.integral_add_adjacent_intervals hφ_int_uδ hφ_int_δy).symm
        have hb1 := (inv_integratingFactor_mul_integral_phi_bound hp hγ hu huδ.le
          hδ_le_half).1
        have h2 : ∫ t in δ..y, φ t ≤ B₀ := hupper_on δ y le_rfl hδy.le hyu₀
        have h3 : (integratingFactor p u)⁻¹ * ∫ t in δ..y, φ t ≤
            B₀ / (δ ^ p.gamma * Real.exp (p.alpha / u₀)) := by
          rw [div_eq_mul_inv, mul_comm B₀]
          exact mul_le_mul (inv_anti₀ hm₁_pos hMu_ge) h2
            (intervalIntegral.integral_nonneg hδy.le fun t ht ↦
              mul_nonneg (Real.rpow_nonneg (hδ_pos.trans_le ht.1).le _) (Real.exp_pos _).le)
            (inv_nonneg.mpr hm₁_pos.le)
        rw [hsplit, mul_add]
        exact add_le_add hb1 h3
  rw [volterraKernel_apply, volterraKernelBound_def, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp.mu_pos.le
  calc (integratingFactor p u)⁻¹ * ∫ t in u..y, φ t * tailCdf ν (y - t)
      ≤ (integratingFactor p u)⁻¹ * ∫ t in u..y, φ t :=
        mul_le_mul_of_nonneg_left hk_le_φ (inv_nonneg.mpr hMu_pos.le)
    _ ≤ _ := hmain_int

theorem tendsto_volterraKernel_nhdsGT_zero {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun u ↦ volterraKernel p ν u y) (𝓝[>] 0)
      (𝓝 (p.mu * tailCdfLeft ν y / p.alpha)) := by
  have := hν.isProbabilityMeasure
  let ψ : ℝ → ℝ := fun t ↦ p.mu * tailCdf ν (y - t)
  have hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝 (p.mu * tailCdfLeft ν y)) := by
    refine Tendsto.const_mul p.mu ((tendsto_tailCdf_nhdsLT ν y).comp ?_)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t ↦ y - t) ?_ ?_
    · have hsub : Tendsto (fun t : ℝ ↦ y - t) (𝓝 0) (𝓝 (y - 0)) :=
        (tendsto_const_nhds (x := y)).sub tendsto_id
      simpa only [sub_zero] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hsub
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact sub_lt_self y ht
  have hψ_int : ∀ u ∈ Ioc 0 y,
      IntervalIntegrable (fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ψ t) volume u y := by
    intro u hu
    have heq : (fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ψ t) =
        fun t ↦ p.mu * (t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t)) := by
      ext t; dsimp only [ψ]; ring
    rw [heq]
    exact (intervalIntegrable_kernel_integrand p hu.1 hu.2).const_mul p.mu
  have hlim := tendsto_inv_integratingFactor_mul_integral hp hγ hy hψ_int hψ_lim
  refine hlim.congr fun u ↦ ?_
  rw [volterraKernel_apply, div_eq_mul_inv, mul_comm p.mu, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [ψ]
  ring

/-- Joint continuity of `volterraKernel p ν` on `{(u, y) | 0 < u ∧ u ≤ y ∧ y ≤ u₀}`. -/
theorem volterraKernel_continuousOn (p : AnnuityParams) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) (u₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ volterraKernel p ν q.1 q.2)
      {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ u₀} := by
  have := hν.isProbabilityMeasure
  set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ u₀}
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)
  have hpref_cont : ContinuousOn (fun q : ℝ × ℝ ↦ p.mu / integratingFactor p q.1) S := by
    have hM_cont : ContinuousOn (fun q : ℝ × ℝ ↦ integratingFactor p q.1) S :=
      ((ContinuousOn.rpow_const (continuous_fst.continuousOn) fun q hq ↦
        Or.inl (by change 0 < q.1 ∧ _ at hq; exact hq.1.ne')).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuous_fst.continuousOn fun q hq ↦ by
            change 0 < q.1 ∧ _ at hq; exact hq.1.ne')))
    exact continuousOn_const.div hM_cont fun q hq ↦ by
      change 0 < q.1 ∧ _ at hq; exact (integratingFactor_pos p hq.1).ne'
  have hint_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ t in q.1..q.2, φ t * tailCdf ν (q.2 - t)) S := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro qn q₀ hqn
    rcases q₀ with ⟨⟨u₀', y₀⟩, hu₀'_pos, hu₀'y₀, hy₀u₀⟩
    let a : ℝ := u₀' / 2
    have ha_pos : 0 < a := half_pos hu₀'_pos
    have ha_lt_u₀' : a < u₀' := half_lt_self hu₀'_pos
    have ha_le_u₀ : a ≤ u₀ := ha_lt_u₀'.le.trans (hu₀'y₀.trans hy₀u₀)
    have hsub_au₀ : Icc a u₀ ⊆ Ioi 0 := fun t ht ↦ ha_pos.trans_le ht.1
    have hφ_int_au₀ : IntegrableOn φ (Icc a u₀) volume :=
      ((integratingFactor_phi_continuousOn p).mono hsub_au₀).integrableOn_Icc
    have hu_tend : Tendsto (fun n ↦ (qn n).1.1) atTop (𝓝 u₀') :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hqn
    have hy_tend : Tendsto (fun n ↦ (qn n).1.2) atTop (𝓝 y₀) :=
      (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hqn
    have hev_a : ∀ᶠ n in atTop, a ≤ (qn n).1.1 :=
      hu_tend.eventually (Ioi_mem_nhds ha_lt_u₀') |>.mono fun _ h ↦ h.le
    let f : ℕ → ℝ → ℝ := fun n t ↦
      (Ioc (qn n).1.1 (qn n).1.2).indicator (fun t ↦ φ t * tailCdf ν ((qn n).1.2 - t)) t
    let f₀ : ℝ → ℝ :=
      (Ioc u₀' y₀).indicator (fun t ↦ φ t * tailCdf ν (y₀ - t))
    have heq_int : ∀ᶠ n in atTop,
        (∫ t in (qn n).1.1..(qn n).1.2, φ t * tailCdf ν ((qn n).1.2 - t)) =
          ∫ t in Icc a u₀, f n t := by
      filter_upwards [hev_a] with n hna
      have hsub_n : Ioc (qn n).1.1 (qn n).1.2 ⊆ Icc a u₀ :=
        fun t ht ↦ ⟨hna.trans ht.1.le, ht.2.trans (qn n).2.2.2⟩
      rw [intervalIntegral.integral_of_le (qn n).2.2.1, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases hmem : t ∈ Ioc (qn n).1.1 (qn n).1.2
      · simp [f, hmem, hsub_n hmem]
      · by_cases hmem2 : t ∈ Icc a u₀ <;> simp [f, hmem, hmem2]
    have heq_int₀ : (∫ t in u₀'..y₀, φ t * tailCdf ν (y₀ - t)) = ∫ t in Icc a u₀, f₀ t := by
      have hsub_0 : Ioc u₀' y₀ ⊆ Icc a u₀ :=
        fun t ht ↦ ⟨ha_lt_u₀'.le.trans ht.1.le, ht.2.trans hy₀u₀⟩
      rw [intervalIntegral.integral_of_le hu₀'y₀, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases hmem : t ∈ Ioc u₀' y₀
      · simp [f₀, hmem, hsub_0 hmem]
      · by_cases hmem2 : t ∈ Icc a u₀ <;> simp [f₀, hmem, hmem2]
    have hD_null : volume ((fun z ↦ y₀ - z) '' {z : ℝ | ¬ContinuousAt (tailCdf ν) z}) = 0 :=
      ((tailCdf_antitone ν).countable_not_continuousAt.image _).measure_zero _
    have hlim_Icc : Tendsto (fun n ↦ ∫ t in Icc a u₀, f n t) atTop (𝓝 (∫ t in Icc a u₀, f₀ t)) := by
      refine tendsto_integral_filter_of_dominated_convergence φ ?_ ?_ hφ_int_au₀ ?_
      · refine .of_forall fun n ↦ ?_
        have hmeas_g : AEStronglyMeasurable
            (fun t ↦ φ t * tailCdf ν ((qn n).1.2 - t)) (volume.restrict (Icc a u₀)) :=
          (((measurable_id.pow_const _).mul
            (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))).mul
            ((measurable_tailCdf ν).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        exact hmeas_g.indicator measurableSet_Ioc
      · refine .of_forall fun n ↦
          (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht ↦ ?_)
        have ht_pos : 0 < t := ha_pos.trans_le ht.1
        have hφ_nn : 0 ≤ φ t := mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le
        dsimp only [f]
        by_cases hmem : t ∈ Ioc (qn n).1.1 (qn n).1.2
        · rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_nn,
            abs_of_nonneg (tailCdf_nonneg ν _)]
          exact mul_le_of_le_one_right hφ_nn (tailCdf_le_one ν _)
        · rw [indicator_of_notMem hmem, norm_zero]
          exact hφ_nn
      · have h_ae1 : ∀ᵐ t ∂(volume.restrict (Icc a u₀)), t ≠ u₀' :=
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton u₀'))
        have h_ae2 : ∀ᵐ t ∂(volume.restrict (Icc a u₀)), t ≠ y₀ :=
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton y₀))
        have h_ae3 : ∀ᵐ t ∂(volume.restrict (Icc a u₀)),
            t ∉ (fun z ↦ y₀ - z) '' {z : ℝ | ¬ContinuousAt (tailCdf ν) z} :=
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hD_null)
        filter_upwards [h_ae1, h_ae2, h_ae3] with t hne1 hne2 hcont_set
        rcases lt_trichotomy t u₀' with hlt_u | rfl | hgt_u
        · have hnot0 : t ∉ Ioc u₀' y₀ := fun h ↦ hlt_u.not_ge h.1.le
          have hev_not : ∀ᶠ n in atTop, t ∉ Ioc (qn n).1.1 (qn n).1.2 :=
            (hu_tend.eventually (Ioi_mem_nhds hlt_u)).mono fun n hn hmem ↦ hn.not_ge hmem.1.le
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev_not] with n hn
          simp [f, f₀, hnot0, hn]
        · exact absurd rfl hne1
        · rcases lt_trichotomy t y₀ with hlt_y | rfl | hgt_y
          · have hmem0 : t ∈ Ioc u₀' y₀ := ⟨hgt_u, hlt_y.le⟩
            have hev_mem : ∀ᶠ n in atTop, t ∈ Ioc (qn n).1.1 (qn n).1.2 :=
              ((hu_tend.eventually (Iio_mem_nhds hgt_u)).and
                (hy_tend.eventually (Ioi_mem_nhds hlt_y))).mono fun n ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩
            have hcont_at : ContinuousAt (tailCdf ν) (y₀ - t) := by
              by_contra hnc
              exact hcont_set ⟨y₀ - t, hnc, by ring⟩
            have hlim_prod : Tendsto (fun n ↦ φ t * tailCdf ν ((qn n).1.2 - t)) atTop
                (𝓝 (φ t * tailCdf ν (y₀ - t))) :=
              tendsto_const_nhds.mul (hcont_at.tendsto.comp (hy_tend.sub tendsto_const_nhds))
            rw [show f₀ t = φ t * tailCdf ν (y₀ - t) from indicator_of_mem hmem0 _]
            refine hlim_prod.congr' ?_
            filter_upwards [hev_mem] with n hn
            simp [f, hn]
          · exact absurd rfl hne2
          · have hnot0 : t ∉ Ioc u₀' y₀ := fun h ↦ hgt_y.not_ge h.2
            have hev_not : ∀ᶠ n in atTop, t ∉ Ioc (qn n).1.1 (qn n).1.2 :=
              (hy_tend.eventually (Iio_mem_nhds hgt_y)).mono fun n hn hmem ↦ hn.not_ge hmem.2
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev_not] with n hn
            simp [f, f₀, hnot0, hn]
    dsimp only [Function.comp_def, Set.domRestrict_apply]
    rw [heq_int₀]
    exact hlim_Icc.congr' (heq_int.mono fun _ h ↦ h.symm)
  exact hpref_cont.mul hint_cont

end Papers.arxiv_2601_01447

end

end
