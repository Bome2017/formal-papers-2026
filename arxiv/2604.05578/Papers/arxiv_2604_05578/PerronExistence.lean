/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.PerronBarrierComparison
public import Papers.arxiv_2604_05578.Step3Barriers

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Perron Existence and Proposition `main.prop`

Completes Perron's method for `(D_ε)` and proves Proposition `main.prop` (`\label{main.prop}`,
Section 5) of `arXiv:2604.05578` inside `namespace Papers.«arxiv-2604.05578»`:
1. `isThinViscositySupersolution_sSup_perronSet`: bump-perturbation proof that the Perron
   supremum `u` is a viscosity supersolution of `(D_ε)`.
2. `perron_exists_thinViscositySolution`: full Perron existence theorem between `ψSub ≤ ψBar`.
3. `perron_existence_and_bounds_of_strictBarriers`: conditional form of Proposition `main.prop`
   from abstract `C^2` strict barriers.
4. `proposition_main`: unconditional Proposition `main.prop` (`\label{main.prop}`) under
   `IsStandingHypotheses`, instantiated directly from `exists_strictBarriers_thinDomain`
   (`Lemma main.lem`).

## Main declarations

* `Papers.«arxiv-2604.05578».perron_exists_thinViscositySolution`: Perron existence between strict
  barriers `ψSub ≤ ψBar`.
* `Papers.«arxiv-2604.05578».perron_existence_and_bounds_of_strictBarriers`: uniform solvability
  and `L^∞` bound from `C^2` strict barriers.
* `Papers.«arxiv-2604.05578».proposition_main`: Proposition `main.prop` (`\label{main.prop}`).

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`,
Section 5 (`\label{main.prop}`, `\eqref{m.8}`–`\eqref{m.10}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

section PerronSupersolution

private lemma isThinViscositySupersolution_sSup_perronSet {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {gMinus gPlus : SpatialVec N → ℝ}
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) {UgM UgP : Set (SpatialVec N)}
    (hUgM : IsOpen UgM) (hsubM : closure Ω ⊆ UgM) (hcdM : ContDiffOn ℝ 1 gMinus UgM)
    (hUgP : IsOpen UgP) (hsubP : closure Ω ⊆ UgP) (hcdP : ContDiffOn ℝ 1 gPlus UgP)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {ε L_g M_γ : ℝ}
    (hε : 0 < ε) (hLg : 0 ≤ L_g) (hMγ : 0 ≤ M_γ) (hprod : ε * L_g * M_γ < 1)
    (hfM : ∀ x ∈ closure Ω, ‖fderiv ℝ gMinus x‖ ≤ L_g)
    (hfP : ∀ x ∈ closure Ω, ‖fderiv ℝ gPlus x‖ ≤ L_g)
    (hK_sub : closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1))
    (hγP_cont : ContinuousOn γPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hγM_cont : ContinuousOn γMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβP_cont : ContinuousOn βPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβM_cont : ContinuousOn βMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβ_cont : ContinuousOn β (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hγ_snd : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
      (γPlus z).snd = 1 ∧ (γMinus z).snd = -1)
    (hγ_fst : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
      ‖(γPlus z).fst‖ ≤ M_γ ∧ ‖(γMinus z).fst‖ ≤ M_γ)
    {ψSub ψBar : ThinVec N → ℝ}
    (hψSub_cd : IsContDiffOnClosure 2 ψSub (closure (thinDomain Ω gMinus gPlus ε)))
    (hψBar_cd : IsContDiffOnClosure 2 ψBar (closure (thinDomain Ω gMinus gPlus ε)))
    (hψBar_top : ∀ z ∈ topBoundary Ω gPlus ε, 0 < ⟪γPlus z, ∇ ψBar z⟫_ℝ - βPlus z)
    (hψBar_bot : ∀ z ∈ bottomBoundary Ω gMinus ε, 0 < ⟪γMinus z, ∇ ψBar z⟫_ℝ - βMinus z)
    (hψBar_pde : ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      0 < bellmanIsaacsOp σ b c f z (ψBar z) (∇ ψBar z) (TauCeti.hessianOperator ψBar z))
    (hψBar_lat : ∀ z ∈ lateralBoundary Ω gMinus gPlus ε, β z < ψBar z)
    (hψSub_mem : ψSub ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar) :
    let u : ThinVec N → ℝ :=
      fun z ↦ sSup ((fun v ↦ v z) ''
        perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)
    IsThinViscositySupersolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u := by
  intro u
  let K := closure (thinDomain Ω gMinus gPlus ε)
  let uStar := uscEnvelope K u
  let uSub := lscEnvelope K u
  obtain ⟨huStar_mem, huStar_eq⟩ := uscEnvelope_sSup_perronSet_mem hbdd hgM hgP hlt hreg hε
    hK_sub hγP_cont hγM_cont hβP_cont hβM_cont hβ_cont hψSub_cd hψBar_cd hψSub_mem
  have hK_comp : IsCompact K := isCompact_closure_thinDomain hbdd hgM hgP hlt hε
  have hu_sand : ∀ z ∈ K, ψSub z ≤ u z ∧ u z ≤ ψBar z := fun z hz ↦ by
    have h1 := huStar_eq hz
    change uStar z = u z at h1
    rw [← h1]
    exact (mem_perronSet_iff.mp huStar_mem).1 z hz
  obtain ⟨mSub, hmSub⟩ := hK_comp.bddBelow_image hψSub_cd.continuousOn
  obtain ⟨MBar, hMBar⟩ := hK_comp.bddAbove_image hψBar_cd.continuousOn
  have hu_bel : BddBelow (u '' K) := ⟨mSub, by
    rintro _ ⟨z, hz, rfl⟩; exact (hmSub ⟨z, hz, rfl⟩).trans (hu_sand z hz).1⟩
  have hu_abv : BddAbove (u '' K) := ⟨MBar, by
    rintro _ ⟨z, hz, rfl⟩; exact (hu_sand z hz).2.trans (hMBar ⟨z, hz, rfl⟩)⟩
  have hu_loc : IsLocallyBoundedOn u K := isLocallyBoundedOn_of_bddBelow_of_bddAbove hu_bel hu_abv
  have huSub_bel : BddBelow (uSub '' K) := ⟨mSub, by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : mSub ≤ sInf (u '' (univ ∩ K)) :=
      le_csInf ⟨u z, z, ⟨mem_univ z, hz⟩, rfl⟩ fun _ ⟨w, ⟨_, hw⟩, hwr⟩ ↦
        hwr ▸ (hmSub ⟨w, hw, rfl⟩).trans (hu_sand w hw).1
    exact h1.trans (sInf_le_lscEnvelope hz ⟨isOpen_univ, mem_univ z,
      hu_bel.mono (image_mono inter_subset_right)⟩)⟩
  have huSub_abv : BddAbove (uSub '' K) := ⟨MBar, by
    rintro _ ⟨z, hz, rfl⟩
    exact ((lscEnvelope_le hu_loc hz).trans (hu_sand z hz).2).trans (hMBar ⟨z, hz, rfl⟩)⟩
  have huSub_idem : EqOn (lscEnvelope K uSub) uSub K :=
    lscEnvelope_eqOn_of_lowerSemicontinuousOn huSub_bel huSub_abv
      (lowerSemicontinuousOn_lscEnvelope hu_loc)
  by_contra hnot_super
  rw [isThinViscositySupersolution_iff] at hnot_super
  push Not at hnot_super
  obtain ⟨z₀, hz₀, φ, hφ, htouch, hP_pde, hP_top_not, hP_bot_not, hP_lat_not⟩ :=
    hnot_super hu_bel hu_abv
  have hP_top : z₀ ∈ topBoundary Ω gPlus ε → ⟪γPlus z₀, ∇ φ z₀⟫_ℝ - βPlus z₀ < 0 := hP_top_not
  have hP_bot : z₀ ∈ bottomBoundary Ω gMinus ε → ⟪γMinus z₀, ∇ φ z₀⟫_ℝ - βMinus z₀ < 0 :=
    hP_bot_not
  have hP_lat : z₀ ∈ lateralBoundary Ω gMinus gPlus ε → uSub z₀ - β z₀ < 0 := hP_lat_not
  rw [TauCeti.PDE.touchesFromBelowOn_iff] at htouch
  have hz₀_eq : φ z₀ = uSub z₀ := htouch.2.1.symm
  have hge_ev : ∀ᶠ z in 𝓝[K] z₀, φ z ≤ uSub z := htouch.2.2
  obtain ⟨UψB, hUψB, hKUψB, hcdψB⟩ := isContDiffOnClosure_iff.mp hψBar_cd
  have hψB_cd_at : ContDiffAt ℝ 2 ψBar z₀ := hcdψB.contDiffAt (hUψB.mem_nhds (hKUψB hz₀))
  have huSub_lt_ψBar : uSub z₀ < ψBar z₀ := by
    have hle : uSub z₀ ≤ ψBar z₀ := (lscEnvelope_le hu_loc hz₀).trans (hu_sand z₀ hz₀).2
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hφ_ψB_eq : ψBar z₀ = φ z₀ := by rw [hz₀_eq, heq]
    have hφ_le_ψB : ∀ᶠ z in 𝓝[K] z₀, φ z ≤ ψBar z := by
      rw [eventually_nhdsWithin_iff] at hge_ev ⊢
      exact hge_ev.mono fun z hz hzK ↦
        (hz hzK).trans ((lscEnvelope_le hu_loc hzK).trans (hu_sand z hzK).2)
    by_cases hzL : z₀ ∈ lateralBoundary Ω gMinus gPlus ε
    · linarith [hP_lat hzL, hψBar_lat z₀ hzL]
    · by_cases hz_in : z₀ ∈ thinDomain Ω gMinus gPlus ε
      · have hopen_thin : IsOpen (thinDomain Ω gMinus gPlus ε) := isOpen_thinDomain hΩ hgM hgP
        have htouch_B : TauCeti.PDE.TouchesFromBelowOn (thinDomain Ω gMinus gPlus ε) ψBar φ z₀ := by
          refine TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hz_in, hφ_ψB_eq, ?_⟩
          rw [nhdsWithin_eq_nhds.mpr (hopen_thin.mem_nhds hz_in)]
          have hnhds_K : 𝓝[K] z₀ = 𝓝 z₀ :=
            nhdsWithin_eq_nhds.mpr
              (Filter.mem_of_superset (hopen_thin.mem_nhds hz_in) subset_closure)
          rwa [hnhds_K] at hφ_le_ψB
        obtain ⟨hgrad_eq, hhess_le⟩ :=
          TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet hopen_thin hψB_cd_at
            (TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ htouch_B)
        have hanti := bellmanIsaacsOp_antitone_op
          ((isBellmanIsaacsRegular_iff.mp hreg).2.2.2.1 z₀ (hK_sub hz₀))
          (ψBar z₀) (∇ ψBar z₀) hhess_le
        have hpde := hψBar_pde z₀ hz₀
        have hP_pde' : bellmanIsaacsOp σ b c f z₀ (ψBar z₀) (∇ φ z₀)
            (TauCeti.hessianOperator φ z₀) < 0 := by
          have h1 : lscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) u z₀ = ψBar z₀ := heq
          rwa [← h1]
        rw [← hgrad_eq] at hanti hpde
        linarith
      · have hz_fr : z₀ ∈ frontier (thinDomain Ω gMinus gPlus ε) := by
          rw [frontier, (isOpen_thinDomain hΩ hgM hgP).interior_eq]; exact ⟨hz₀, hz_in⟩
        rw [frontier_thinDomain_eq hΩ hgM hgP hlt hε] at hz_fr
        rcases hz_fr with (hzT | hzB) | hzL'
        · have hray := eventually_sub_smul_gammaPlus_mem_thinDomain hΩ hgM hUgP hsubP hcdP hlt
            hε hLg hMγ hprod hfP ⟨hzT, hzL⟩ (hγ_snd z₀ (hK_sub hz₀)).1 (hγ_fst z₀ (hK_sub hz₀)).1
          have hline_tend : Tendsto (fun t : ℝ ↦ z₀ - t • γPlus z₀) (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
            have hcont : Continuous (fun t : ℝ ↦ z₀ - t • γPlus z₀) :=
              continuous_const.sub (continuous_id.smul continuous_const)
            have htend : Tendsto (fun t : ℝ ↦ z₀ - t • γPlus z₀) (𝓝[>] (0 : ℝ))
                (𝓝 (z₀ - (0 : ℝ) • γPlus z₀)) :=
              (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            simpa only [zero_smul, sub_zero] using htend
          have hle_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
              φ (z₀ - t • γPlus z₀) ≤ ψBar (z₀ - t • γPlus z₀) := by
            rw [eventually_nhdsWithin_iff] at hφ_le_ψB
            filter_upwards [hline_tend.eventually hφ_le_ψB, hray] with t ht ht_thin
            exact ht (subset_closure ht_thin)
          have hgrad_le := inner_ray_gradient_le_of_le_along_ray
            (hφ.differentiableAt (by norm_num)) (hψB_cd_at.differentiableAt (by norm_num))
            hφ_ψB_eq.symm hle_ray
          linarith [hψBar_top z₀ hzT, hP_top hzT]
        · have hray := eventually_sub_smul_gammaMinus_mem_thinDomain hΩ hgP hUgM hsubM hcdM hlt
            hε hLg hMγ hprod hfM ⟨hzB, hzL⟩ (hγ_snd z₀ (hK_sub hz₀)).2 (hγ_fst z₀ (hK_sub hz₀)).2
          have hline_tend : Tendsto (fun t : ℝ ↦ z₀ - t • γMinus z₀) (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
            have hcont : Continuous (fun t : ℝ ↦ z₀ - t • γMinus z₀) :=
              continuous_const.sub (continuous_id.smul continuous_const)
            have htend : Tendsto (fun t : ℝ ↦ z₀ - t • γMinus z₀) (𝓝[>] (0 : ℝ))
                (𝓝 (z₀ - (0 : ℝ) • γMinus z₀)) :=
              (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            simpa only [zero_smul, sub_zero] using htend
          have hle_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
              φ (z₀ - t • γMinus z₀) ≤ ψBar (z₀ - t • γMinus z₀) := by
            rw [eventually_nhdsWithin_iff] at hφ_le_ψB
            filter_upwards [hline_tend.eventually hφ_le_ψB, hray] with t ht ht_thin
            exact ht (subset_closure ht_thin)
          have hgrad_le := inner_ray_gradient_le_of_le_along_ray
            (hφ.differentiableAt (by norm_num)) (hψB_cd_at.differentiableAt (by norm_num))
            hφ_ψB_eq.symm hle_ray
          linarith [hψBar_bot z₀ hzB, hP_bot hzB]
        · exact hzL hzL'
  let φ₀ : ThinVec N → ℝ := fun z ↦ φ z - ‖z - z₀‖ ^ 4
  obtain ⟨rU, hrU_pos, hcdφ⟩ := exists_ball_contDiffOn hφ
  have hφ₀_cd_on : ContDiffOn ℝ 2 φ₀ (ball z₀ rU) :=
    hcdφ.sub ((contDiff_quarticNorm z₀).contDiffOn.of_le le_top)
  have hφ₀_cd_at : ContDiffAt ℝ 2 φ₀ z₀ :=
    hφ₀_cd_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrU_pos))
  have hφ₀_eq : φ₀ z₀ = uSub z₀ := by simp [φ₀, hz₀_eq]
  have hgrad_φ₀ : ∇ φ₀ z₀ = ∇ φ z₀ := by
    have h1 := TauCeti.gradient_sub (hφ.differentiableAt (by norm_num))
      ((contDiffAt_two_quarticNorm z₀ z₀).differentiableAt (by norm_num))
    change ∇ (φ - fun z ↦ ‖z - z₀‖ ^ 4) z₀ = ∇ φ z₀ - ∇ (fun z ↦ ‖z - z₀‖ ^ 4) z₀ at h1
    change ∇ (φ - fun z ↦ ‖z - z₀‖ ^ 4) z₀ = ∇ φ z₀
    rw [h1, gradient_quarticNorm_eq]
    simp
  have hhess_φ₀ : TauCeti.hessianOperator φ₀ z₀ = TauCeti.hessianOperator φ z₀ := by
    have h1 := hessianOperator_sub_at hφ (contDiffAt_two_quarticNorm z₀ z₀)
    simpa [φ₀, hessianOperator_quarticNorm_self] using h1
  have hgrad_φ₀_cont : ContinuousAt (∇ φ₀) z₀ :=
    (hφ₀_cd_at.gradient_right (m := 1) (by norm_num)).continuousAt
  have hhess_φ₀_cont : ContinuousAt (TauCeti.hessianOperator φ₀) z₀ :=
    continuousAt_hessianOperator hφ₀_cd_at
  have hev_top : ∀ᶠ z in 𝓝[K] z₀,
      z ∈ topBoundary Ω gPlus ε → ⟪γPlus z, ∇ φ₀ z⟫_ℝ - βPlus z < 0 := by
    by_cases hzT : z₀ ∈ topBoundary Ω gPlus ε
    · have hcont : ContinuousWithinAt (fun z ↦ ⟪γPlus z, ∇ φ₀ z⟫_ℝ - βPlus z) K z₀ :=
        (((hγP_cont z₀ (hK_sub hz₀)).mono hK_sub).inner hgrad_φ₀_cont.continuousWithinAt).sub
          ((hβP_cont z₀ (hK_sub hz₀)).mono hK_sub)
      exact (hcont.eventually (Iio_mem_nhds (by
        change ⟪γPlus z₀, ∇ φ₀ z₀⟫_ℝ - βPlus z₀ < 0
        rw [hgrad_φ₀]; exact hP_top hzT))).mono fun _ hz _ ↦ hz
    · filter_upwards
        [nhdsWithin_le_nhds ((isClosed_topBoundary hgP).isOpen_compl.mem_nhds hzT)] with
        z hz hzT'
      exact (hz hzT').elim
  have hev_bot : ∀ᶠ z in 𝓝[K] z₀,
      z ∈ bottomBoundary Ω gMinus ε → ⟪γMinus z, ∇ φ₀ z⟫_ℝ - βMinus z < 0 := by
    by_cases hzB : z₀ ∈ bottomBoundary Ω gMinus ε
    · have hcont : ContinuousWithinAt (fun z ↦ ⟪γMinus z, ∇ φ₀ z⟫_ℝ - βMinus z) K z₀ :=
        (((hγM_cont z₀ (hK_sub hz₀)).mono hK_sub).inner hgrad_φ₀_cont.continuousWithinAt).sub
          ((hβM_cont z₀ (hK_sub hz₀)).mono hK_sub)
      exact (hcont.eventually (Iio_mem_nhds (by
        change ⟪γMinus z₀, ∇ φ₀ z₀⟫_ℝ - βMinus z₀ < 0
        rw [hgrad_φ₀]; exact hP_bot hzB))).mono fun _ hz _ ↦ hz
    · filter_upwards
        [nhdsWithin_le_nhds ((isClosed_bottomBoundary hgM).isOpen_compl.mem_nhds hzB)] with
        z hz hzB'
      exact (hz hzB').elim
  have hev_lat : ∀ᶠ z in 𝓝[K] z₀,
      z ∈ lateralBoundary Ω gMinus gPlus ε → φ₀ z - β z < 0 := by
    by_cases hzL : z₀ ∈ lateralBoundary Ω gMinus gPlus ε
    · have hcont : ContinuousWithinAt (fun z ↦ φ₀ z - β z) K z₀ :=
        hφ₀_cd_at.continuousAt.continuousWithinAt.sub ((hβ_cont z₀ (hK_sub hz₀)).mono hK_sub)
      exact (hcont.eventually (Iio_mem_nhds (by
        change φ₀ z₀ - β z₀ < 0
        rw [hφ₀_eq]; exact hP_lat hzL))).mono fun _ hz _ ↦ hz
    · filter_upwards [nhdsWithin_le_nhds
        ((isClosed_lateralBoundary hgM hgP).isOpen_compl.mem_nhds hzL)] with z hz hzL'
      exact (hz hzL').elim
  have hev_ψB : ∀ᶠ z in 𝓝[K] z₀, φ₀ z < ψBar z := by
    have hcont : ContinuousWithinAt (fun z ↦ ψBar z - φ₀ z) K z₀ :=
      hψB_cd_at.continuousAt.continuousWithinAt.sub hφ₀_cd_at.continuousAt.continuousWithinAt
    exact (hcont.eventually (Ioi_mem_nhds (by
      change 0 < ψBar z₀ - φ₀ z₀
      rw [hφ₀_eq]; exact sub_pos.mpr huSub_lt_ψBar))).mono fun _ hz ↦ sub_pos.mp hz
  have hev_pde : ∀ᶠ z in 𝓝[K] z₀,
      bellmanIsaacsOp σ b c f z (φ₀ z) (∇ φ₀ z) (TauCeti.hessianOperator φ₀ z) < 0 := by
    let Pprod := thinProd (closure Ω) (Icc (-1 : ℝ) 1)
    have hcont_op : ContinuousWithinAt
        (fun q : ThinVec N × ℝ × ThinVec N × (ThinVec N →L[ℝ] ThinVec N) ↦
          bellmanIsaacsOp σ b c f q.1 q.2.1 q.2.2.1 q.2.2.2)
        (Pprod ×ˢ univ) (z₀, φ₀ z₀, ∇ φ₀ z₀, TauCeti.hessianOperator φ₀ z₀) :=
      continuousOn_bellmanIsaacsOp hreg _ ⟨hK_sub hz₀, mem_univ _⟩
    have hmap : ContinuousWithinAt
        (fun z ↦ (z, φ₀ z, ∇ φ₀ z, TauCeti.hessianOperator φ₀ z)) K z₀ :=
      continuousWithinAt_id.prodMk (hφ₀_cd_at.continuousAt.continuousWithinAt.prodMk
        (hgrad_φ₀_cont.continuousWithinAt.prodMk hhess_φ₀_cont.continuousWithinAt))
    have hcomp : ContinuousWithinAt
        (fun z ↦ bellmanIsaacsOp σ b c f z (φ₀ z) (∇ φ₀ z) (TauCeti.hessianOperator φ₀ z))
        K z₀ :=
      ContinuousWithinAt.comp
        (f := fun z ↦ (z, φ₀ z, ∇ φ₀ z, TauCeti.hessianOperator φ₀ z))
        (g := fun q : ThinVec N × ℝ × ThinVec N × (ThinVec N →L[ℝ] ThinVec N) ↦
          bellmanIsaacsOp σ b c f q.1 q.2.1 q.2.2.1 q.2.2.2)
        hcont_op hmap fun z hz ↦ ⟨hK_sub hz, mem_univ _⟩
    have h0 : bellmanIsaacsOp σ b c f z₀ (φ₀ z₀) (∇ φ₀ z₀) (TauCeti.hessianOperator φ₀ z₀) < 0 := by
      rw [hφ₀_eq, hgrad_φ₀, hhess_φ₀]; exact hP_pde
    exact hcomp.eventually (Iio_mem_nhds h0)
  have hall_ev := hge_ev.and (hev_top.and (hev_bot.and (hev_lat.and (hev_ψB.and hev_pde))))
  rw [eventually_nhdsWithin_iff] at hall_ev
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp
    (hall_ev.and (Metric.ball_mem_nhds z₀ hrU_pos))
  let r_b : ℝ := r₁ / 2
  have hr_b : 0 < r_b := half_pos hr₁_pos
  have hr_b_lt : r_b < r₁ := half_lt_self hr₁_pos
  let Kloc := K ∩ closedBall z₀ r_b
  have hKloc_comp : IsCompact Kloc := hK_comp.inter (isCompact_closedBall z₀ r_b)
  have hKloc_ne : Kloc.Nonempty := ⟨z₀, hz₀, Metric.mem_closedBall_self hr_b.le⟩
  have hKloc_Uφ : closedBall z₀ r_b ⊆ ball z₀ rU := fun z hz ↦
    (hr₁_sub (lt_of_le_of_lt hz hr_b_lt)).2
  have hKloc_props : ∀ z ∈ Kloc,
      φ z ≤ uSub z ∧
      (z ∈ topBoundary Ω gPlus ε → ⟪γPlus z, ∇ φ₀ z⟫_ℝ - βPlus z < 0) ∧
      (z ∈ bottomBoundary Ω gMinus ε → ⟪γMinus z, ∇ φ₀ z⟫_ℝ - βMinus z < 0) ∧
      (z ∈ lateralBoundary Ω gMinus gPlus ε → φ₀ z - β z < 0) ∧
      φ₀ z < ψBar z ∧
      bellmanIsaacsOp σ b c f z (φ₀ z) (∇ φ₀ z) (TauCeti.hessianOperator φ₀ z) < 0 := fun z hz ↦
    (hr₁_sub (lt_of_le_of_lt hz.2 hr_b_lt)).1 hz.1
  have hφ₀_cont_Kloc : ContinuousOn φ₀ Kloc :=
    hφ₀_cd_on.continuousOn.mono (inter_subset_right.trans hKloc_Uφ)
  obtain ⟨zB_min, hzB_min, hzB_min_spec⟩ :=
    hKloc_comp.exists_isMinOn hKloc_ne
      ((hψBar_cd.continuousOn.mono inter_subset_left).sub hφ₀_cont_Kloc)
  let m₁ : ℝ := ψBar zB_min - φ₀ zB_min
  have hm₁ : 0 < m₁ := sub_pos.mpr (hKloc_props zB_min hzB_min).2.2.2.2.1
  let Fop : ThinVec N → ℝ :=
    fun z ↦ bellmanIsaacsOp σ b c f z (φ₀ z) (∇ φ₀ z) (TauCeti.hessianOperator φ₀ z)
  have hFop_cont : ContinuousOn Fop Kloc := by
    have hgrad_on : ContinuousOn (∇ φ₀) Kloc := fun z hz ↦
      ((hφ₀_cd_on.contDiffAt (Metric.isOpen_ball.mem_nhds (hKloc_Uφ hz.2))).gradient_right (m := 1)
        (by norm_num)).continuousAt.continuousWithinAt
    have hhess_on : ContinuousOn (TauCeti.hessianOperator φ₀) Kloc := fun z hz ↦
      (continuousAt_hessianOperator
        (hφ₀_cd_on.contDiffAt (Metric.isOpen_ball.mem_nhds (hKloc_Uφ hz.2)))).continuousWithinAt
    exact (continuousOn_bellmanIsaacsOp hreg).comp
      (continuousOn_id.prodMk (hφ₀_cont_Kloc.prodMk (hgrad_on.prodMk hhess_on)))
      fun z hz ↦ ⟨hK_sub hz.1, mem_univ _⟩
  obtain ⟨zF_max, hzF_max, hzF_max_spec⟩ := hKloc_comp.exists_isMaxOn hKloc_ne hFop_cont
  let m₂ : ℝ := -Fop zF_max
  have hm₂ : 0 < m₂ := neg_pos.mpr (hKloc_props zF_max hzF_max).2.2.2.2.2
  have hlat_gap : ∃ m₃ > 0, ∀ z ∈ Kloc, z ∈ lateralBoundary Ω gMinus gPlus ε → φ₀ z + m₃ ≤ β z := by
    by_cases hlat_ne : (Kloc ∩ lateralBoundary Ω gMinus gPlus ε).Nonempty
    · have hβ_Kloc : ContinuousOn β Kloc := hβ_cont.mono fun z hz ↦ hK_sub hz.1
      obtain ⟨zL_min, hzL_min, hzL_min_spec⟩ :=
        (hKloc_comp.inter_right (isClosed_lateralBoundary hgM hgP)).exists_isMinOn hlat_ne
          ((hβ_Kloc.sub hφ₀_cont_Kloc).mono inter_subset_left)
      refine ⟨β zL_min - φ₀ zL_min,
        sub_pos.mpr (sub_neg.mp ((hKloc_props zL_min hzL_min.1).2.2.2.1 hzL_min.2)),
        fun z hzK hzL ↦ ?_⟩
      have hmin : β zL_min - φ₀ zL_min ≤ β z - φ₀ z := hzL_min_spec ⟨hzK, hzL⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hlat_ne
      exact ⟨1, zero_lt_one, fun z hzK hzL ↦ by
        have : z ∈ Kloc ∩ lateralBoundary Ω gMinus gPlus ε := ⟨hzK, hzL⟩
        rw [hlat_ne] at this; exact this.elim⟩
  obtain ⟨m₃, hm₃, hm₃_spec⟩ := hlat_gap
  have hCF := (isBellmanIsaacsRegular_iff.mp hreg).1
  let δ : ℝ := min (m₁ / 2) (min (m₂ / (2 * C_F)) (min (m₃ / 2) ((r_b / 2) ^ 4 / 2)))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hm₁) (lt_min (by positivity) (lt_min (half_pos hm₃) (by positivity)))
  have hδ_m₁ : δ < m₁ := (min_le_left _ _).trans_lt (half_lt_self hm₁)
  have hδ_m₂ : C_F * δ < m₂ := by
    have hle : δ ≤ m₂ / (2 * C_F) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : C_F * δ ≤ m₂ / 2 := by
      calc C_F * δ ≤ C_F * (m₂ / (2 * C_F)) := mul_le_mul_of_nonneg_left hle hCF.le
        _ = m₂ / 2 := by field_simp [hCF.ne']
    linarith [half_lt_self hm₂]
  have hδ_m₃ : δ < m₃ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hm₃)
  have hδ_quartic : δ < (r_b / 2) ^ 4 :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self (by positivity))
  classical
  let w : ThinVec N → ℝ := fun z ↦ if z ∈ ball z₀ r_b then max (u z) (φ₀ z + δ) else u z
  have hw_eq_u_outside : ∀ z ∈ K, z ∉ closedBall z₀ (r_b / 2) → w z = u z := fun z hzK hz_out ↦ by
    dsimp [w]
    split_ifs with hz_in
    · apply max_eq_left
      have hz_Kloc : z ∈ Kloc := ⟨hzK, Metric.ball_subset_closedBall hz_in⟩
      have hdist_ge : r_b / 2 ≤ ‖z - z₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz_out; exact hz_out.le
      have hpow_ge : (r_b / 2) ^ 4 ≤ ‖z - z₀‖ ^ 4 :=
        pow_le_pow_left₀ (by positivity) hdist_ge 4
      have hφ_le := (hKloc_props z hz_Kloc).1
      have huSub_le : uSub z ≤ u z := lscEnvelope_le hu_loc hzK
      dsimp [φ₀] at hφ_le ⊢; linarith
    · rfl
  have hw_sand : ∀ z ∈ K, ψSub z ≤ w z ∧ w z ≤ ψBar z := fun z hzK ↦ by
    dsimp [w]
    split_ifs with hz_in
    · refine ⟨(hu_sand z hzK).1.trans (le_max_left _ _), max_le (hu_sand z hzK).2 ?_⟩
      have hm1_le : m₁ ≤ ψBar z - φ₀ z := hzB_min_spec ⟨hzK, Metric.ball_subset_closedBall hz_in⟩
      linarith
    · exact hu_sand z hzK
  have hw_bel : BddBelow (w '' K) := ⟨mSub, by
    rintro _ ⟨z, hz, rfl⟩; exact (hmSub ⟨z, hz, rfl⟩).trans (hw_sand z hz).1⟩
  have hw_abv : BddAbove (w '' K) := ⟨MBar, by
    rintro _ ⟨z, hz, rfl⟩; exact (hw_sand z hz).2.trans (hMBar ⟨z, hz, rfl⟩)⟩
  have hw_loc : IsLocallyBoundedOn w K := isLocallyBoundedOn_of_bddBelow_of_bddAbove hw_bel hw_abv
  let wStar := uscEnvelope K w
  have hwStar_eq : EqOn wStar w K := fun z hzK ↦ by
    refine le_antisymm ?_ (le_uscEnvelope hw_loc hzK)
    by_cases hz_mid : z ∈ closedBall z₀ (r_b / 2)
    · have hz_ball : z ∈ ball z₀ r_b :=
        Metric.closedBall_subset_ball (half_lt_self hr_b) hz_mid
      have hagree : ∀ y ∈ ball z₀ r_b ∩ K, w y ≤ max (uStar y) (φ₀ y + δ) := fun y hy ↦ by
        have hy_w : w y = max (u y) (φ₀ y + δ) := by
          dsimp only [w]
          split_ifs with h'
          · rfl
          · exact (h' hy.1).elim
        have hu_eq : u y = uStar y := (huStar_eq hy.2).symm
        rw [hy_w, hu_eq]
      have husc_max : UpperSemicontinuousOn (fun y ↦ max (uStar y) (φ₀ y + δ)) (ball z₀ r_b ∩ K) :=
        ((upperSemicontinuousOn_uscEnvelope hu_loc).mono inter_subset_right).sup
          (((hφ₀_cd_on.continuousOn.mono
            (inter_subset_left.trans (Metric.ball_subset_closedBall.trans hKloc_Uφ))).add
            continuousOn_const).upperSemicontinuousOn)
      have hw_eq_max : w z = max (uStar z) (φ₀ z + δ) := by
        have hz_w : w z = max (u z) (φ₀ z + δ) := by
          dsimp only [w]; split_ifs; rfl
        have hu_eq : u z = uStar z := (huStar_eq hzK).symm
        rw [hz_w, hu_eq]
      rw [hw_eq_max]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨V, hV_sub, hV_open, hzV⟩ := _root_.mem_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (husc_max z ⟨hz_ball, hzK⟩
          (max (uStar z) (φ₀ z + δ) + η) (lt_add_of_pos_right _ hη)))
      have hle : ∀ r ∈ w '' ((V ∩ ball z₀ r_b) ∩ K), r ≤ max (uStar z) (φ₀ z + δ) + η := by
        rintro r ⟨y, ⟨⟨hyV, hyB⟩, hyK⟩, rfl⟩
        exact (hagree y ⟨hyB, hyK⟩).trans (hV_sub hyV ⟨hyB, hyK⟩).le
      exact (uscEnvelope_le_sSup hzK ⟨hV_open.inter Metric.isOpen_ball, ⟨hzV, hz_ball⟩,
        ⟨_, hle⟩⟩).trans (csSup_le ⟨w z, z, ⟨⟨hzV, hz_ball⟩, hzK⟩, rfl⟩ hle)
    · rw [hw_eq_u_outside z hzK hz_mid]
      have hu_eq : u z = uStar z := (huStar_eq hzK).symm
      rw [hu_eq]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨V, hV_sub, hV_open, hzV⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        ((upperSemicontinuousOn_uscEnvelope hu_loc) z hzK (uStar z + η)
          (lt_add_of_pos_right _ hη)))
      let W := V ∩ (closedBall z₀ (r_b / 2))ᶜ
      have hle : ∀ r ∈ w '' (W ∩ K), r ≤ uStar z + η := by
        rintro r ⟨y, ⟨⟨hyV, hy_out⟩, hyK⟩, rfl⟩
        rw [hw_eq_u_outside y hyK hy_out]
        exact (le_uscEnvelope hu_loc hyK).trans (hV_sub hyV hyK).le
      exact (uscEnvelope_le_sSup hzK ⟨hV_open.inter isClosed_closedBall.isOpen_compl,
        ⟨hzV, hz_mid⟩, ⟨_, hle⟩⟩).trans (csSup_le ⟨w z, z, ⟨⟨hzV, hz_mid⟩, hzK⟩, rfl⟩ hle)
  have hw_subsol :
      IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus w := by
    rw [isThinViscositySubsolution_iff]
    refine ⟨hw_bel, hw_abv, fun z hzK ψ hψ htouch ↦ ?_⟩
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
    have hz_eq : w z = ψ z := by
      have hw_e : w z = wStar z := (hwStar_eq hzK).symm
      have ht_e : wStar z = ψ z := htouch.2.1
      exact hw_e.trans ht_e
    have hle_K : ∀ᶠ y in 𝓝[K] z, w y ≤ ψ y := by
      rw [eventually_nhdsWithin_iff] at htouch ⊢
      exact htouch.2.2.mono fun y hy hyK ↦ by
        have hw_e : w y = wStar y := (hwStar_eq hyK).symm
        rw [hw_e]; exact hy hyK
    have hcase_u : w z = u z →
        bellmanIsaacsOp σ b c f z (wStar z) (∇ ψ z) (TauCeti.hessianOperator ψ z) ≤ 0 ∨
        (z ∈ topBoundary Ω gPlus ε ∧ ⟪γPlus z, ∇ ψ z⟫_ℝ - βPlus z ≤ 0) ∨
        (z ∈ bottomBoundary Ω gMinus ε ∧ ⟪γMinus z, ∇ ψ z⟫_ℝ - βMinus z ≤ 0) ∨
        (z ∈ lateralBoundary Ω gMinus gPlus ε ∧ wStar z - β z ≤ 0) := by
      intro hwz_u
      obtain ⟨hb1, hb2, hsub_u⟩ :=
        isThinViscositySubsolution_iff.mp (mem_perronSet_iff.mp huStar_mem).2
      have huStar_idem : EqOn (uscEnvelope K uStar) uStar K :=
        uscEnvelope_eqOn_of_upperSemicontinuousOn hb1 hb2
          (upperSemicontinuousOn_uscEnvelope hu_loc)
      have htouch_u : TauCeti.PDE.TouchesFromAboveOn K (uscEnvelope K uStar) ψ z := by
        refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hzK, ?_, ?_⟩
        · have h1 : uscEnvelope K uStar z = uStar z := huStar_idem hzK
          have h2 : uStar z = u z := huStar_eq hzK
          rw [h1, h2, ← hwz_u, hz_eq]
        · rw [eventually_nhdsWithin_iff] at hle_K ⊢
          exact hle_K.mono fun y hy hyK ↦ by
            have h1 : uscEnvelope K uStar y = uStar y := huStar_idem hyK
            have h2 : uStar y = u y := huStar_eq hyK
            have hle_w : u y ≤ w y := by
              dsimp [w]
              split_ifs
              · exact le_max_left _ _
              · exact le_rfl
            rw [h1, h2]
            exact hle_w.trans (hy hyK)
      have hres := hsub_u z hzK ψ hψ htouch_u
      change bellmanIsaacsOp σ b c f z (uscEnvelope K uStar z) (∇ ψ z)
          (TauCeti.hessianOperator ψ z) ≤ 0 ∨
        (z ∈ topBoundary Ω gPlus ε ∧ ⟪γPlus z, ∇ ψ z⟫_ℝ - βPlus z ≤ 0) ∨
        (z ∈ bottomBoundary Ω gMinus ε ∧ ⟪γMinus z, ∇ ψ z⟫_ℝ - βMinus z ≤ 0) ∨
        (z ∈ lateralBoundary Ω gMinus gPlus ε ∧ uscEnvelope K uStar z - β z ≤ 0) at hres
      have h1 : uscEnvelope K uStar z = u z := (huStar_idem hzK).trans (huStar_eq hzK)
      have h2 : wStar z = w z := hwStar_eq hzK
      rw [h2, hwz_u]
      rwa [h1] at hres
    by_cases hz_mid : z ∈ closedBall z₀ (r_b / 2)
    · have hz_ball : z ∈ ball z₀ r_b :=
        Metric.closedBall_subset_ball (half_lt_self hr_b) hz_mid
      have hz_Kloc : z ∈ Kloc := ⟨hzK, Metric.ball_subset_closedBall hz_ball⟩
      have hwz_max : w z = max (u z) (φ₀ z + δ) := by
        dsimp only [w]; split_ifs; rfl
      rcases le_total (φ₀ z + δ) (u z) with hle | hge
      · exact hcase_u (by rw [hwz_max, max_eq_left hle])
      · have hwz_φ : w z = φ₀ z + δ := by rw [hwz_max, max_eq_right hge]
        have hle_φ : ∀ᶠ y in 𝓝[K] z, φ₀ y + δ ≤ ψ y := by
          rw [eventually_nhdsWithin_iff] at hle_K ⊢
          filter_upwards [hle_K, Metric.isOpen_ball.mem_nhds hz_ball] with y hy hyB hyK
          have hwy : φ₀ y + δ ≤ w y := by
            have hy_w : w y = max (u y) (φ₀ y + δ) := by
              dsimp only [w]; split_ifs; rfl
            rw [hy_w]; exact le_max_right _ _
          exact hwy.trans (hy hyK)
        have hφ_cd_z : ContDiffAt ℝ 2 (fun y ↦ φ₀ y + δ) z :=
          (hφ₀_cd_on.contDiffAt (Metric.isOpen_ball.mem_nhds (hKloc_Uφ hz_Kloc.2))).add
            contDiffAt_const
        have hgrad_φz : ∇ (fun y ↦ φ₀ y + δ) z = ∇ φ₀ z := gradient_add_const φ₀ δ z
        have hhess_φz : TauCeti.hessianOperator (fun y ↦ φ₀ y + δ) z =
            TauCeti.hessianOperator φ₀ z := hessianOperator_add_const φ₀ δ z
        have hwStar_z_eq :
            uscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) w z = φ₀ z + δ :=
          (hwStar_eq hzK).trans hwz_φ
        rw [hwStar_z_eq]
        by_cases hzL : z ∈ lateralBoundary Ω gMinus gPlus ε
        · right; right; right
          refine ⟨hzL, ?_⟩
          have hm3_le := hm₃_spec z hz_Kloc hzL
          linarith
        · by_cases hz_in : z ∈ thinDomain Ω gMinus gPlus ε
          · left
            have hopen_thin : IsOpen (thinDomain Ω gMinus gPlus ε) := isOpen_thinDomain hΩ hgM hgP
            have htouch_thin :
                TauCeti.PDE.TouchesFromAboveOn (thinDomain Ω gMinus gPlus ε)
                  (fun y ↦ φ₀ y + δ) ψ z := by
              refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hz_in, by rw [← hwz_φ, hz_eq], ?_⟩
              rw [nhdsWithin_eq_nhds.mpr (hopen_thin.mem_nhds hz_in)]
              have hnhds_K : 𝓝[K] z = 𝓝 z :=
                nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset (hopen_thin.mem_nhds hz_in)
                  subset_closure)
              rwa [hnhds_K] at hle_φ
            obtain ⟨hgrad_eq, hhess_le⟩ :=
              TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hopen_thin
                hφ_cd_z (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hψ htouch_thin)
            rw [hgrad_eq, hgrad_φz]
            have hanti := bellmanIsaacsOp_antitone_op
              ((isBellmanIsaacsRegular_iff.mp hreg).2.2.2.1 z (hK_sub hzK))
              (φ₀ z + δ) (∇ φ₀ z) hhess_le
            rw [hhess_φz] at hanti
            have hω0 : ω_F 0 = 0 :=
              (isUniformModulus_iff.mp (isBellmanIsaacsRegular_iff.mp hreg).2.1).1
            have hdiff_op := abs_bellmanIsaacsOp_sub_le hreg (hK_sub hzK) (hK_sub hzK)
              (φ₀ z + δ) (φ₀ z) (∇ φ₀ z) (∇ φ₀ z)
              (TauCeti.hessianOperator φ₀ z) (TauCeti.hessianOperator φ₀ z)
            simp only [sub_self, norm_zero, hω0, mul_zero, add_zero, zero_add,
              add_sub_cancel_left, abs_of_pos hδ_pos] at hdiff_op
            have hmax_F : Fop z ≤ Fop zF_max := hzF_max_spec hz_Kloc
            dsimp [Fop, m₂] at hmax_F hδ_m₂
            linarith [(abs_le.mp hdiff_op).2]
          · have hz_fr : z ∈ frontier (thinDomain Ω gMinus gPlus ε) := by
              rw [frontier, (isOpen_thinDomain hΩ hgM hgP).interior_eq]; exact ⟨hzK, hz_in⟩
            rw [frontier_thinDomain_eq hΩ hgM hgP hlt hε] at hz_fr
            rcases hz_fr with (hzT | hzB) | hzL'
            · right; left; refine ⟨hzT, ?_⟩
              have hray := eventually_sub_smul_gammaPlus_mem_thinDomain hΩ hgM hUgP hsubP hcdP hlt
                hε hLg hMγ hprod hfP ⟨hzT, hzL⟩ (hγ_snd z (hK_sub hzK)).1 (hγ_fst z (hK_sub hzK)).1
              have hline_tend : Tendsto (fun t : ℝ ↦ z - t • γPlus z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
                have hcont : Continuous (fun t : ℝ ↦ z - t • γPlus z) :=
                  continuous_const.sub (continuous_id.smul continuous_const)
                have htend : Tendsto (fun t : ℝ ↦ z - t • γPlus z) (𝓝[>] (0 : ℝ))
                    (𝓝 (z - (0 : ℝ) • γPlus z)) :=
                  (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
                simpa only [zero_smul, sub_zero] using htend
              have hle_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
                  φ₀ (z - t • γPlus z) + δ ≤ ψ (z - t • γPlus z) := by
                rw [eventually_nhdsWithin_iff] at hle_φ
                filter_upwards [hline_tend.eventually hle_φ, hray] with t ht ht_thin
                exact ht (subset_closure ht_thin)
              have hgrad_le := inner_ray_gradient_le_of_le_along_ray
                (hφ_cd_z.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num))
                (by rw [← hwz_φ, hz_eq]) hle_ray
              rw [hgrad_φz] at hgrad_le
              linarith [(hKloc_props z hz_Kloc).2.1 hzT]
            · right; right; left; refine ⟨hzB, ?_⟩
              have hray := eventually_sub_smul_gammaMinus_mem_thinDomain hΩ hgP hUgM hsubM hcdM hlt
                hε hLg hMγ hprod hfM ⟨hzB, hzL⟩ (hγ_snd z (hK_sub hzK)).2 (hγ_fst z (hK_sub hzK)).2
              have hline_tend : Tendsto (fun t : ℝ ↦ z - t • γMinus z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
                have hcont : Continuous (fun t : ℝ ↦ z - t • γMinus z) :=
                  continuous_const.sub (continuous_id.smul continuous_const)
                have htend : Tendsto (fun t : ℝ ↦ z - t • γMinus z) (𝓝[>] (0 : ℝ))
                    (𝓝 (z - (0 : ℝ) • γMinus z)) :=
                  (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
                simpa only [zero_smul, sub_zero] using htend
              have hle_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
                  φ₀ (z - t • γMinus z) + δ ≤ ψ (z - t • γMinus z) := by
                rw [eventually_nhdsWithin_iff] at hle_φ
                filter_upwards [hline_tend.eventually hle_φ, hray] with t ht ht_thin
                exact ht (subset_closure ht_thin)
              have hgrad_le := inner_ray_gradient_le_of_le_along_ray
                (hφ_cd_z.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num))
                (by rw [← hwz_φ, hz_eq]) hle_ray
              rw [hgrad_φz] at hgrad_le
              linarith [(hKloc_props z hz_Kloc).2.2.1 hzB]
            · exact (hzL hzL').elim
    · exact hcase_u (hw_eq_u_outside z hzK hz_mid)
  have hw_mem : w ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar :=
    mem_perronSet_iff.mpr ⟨hw_sand, hw_subsol⟩
  have hw_le_u : ∀ y ∈ K, w y ≤ u y := fun y hy ↦ by
    change w y ≤ sSup ((fun v ↦ v y) ''
      perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)
    exact le_csSup ⟨ψBar y, by rintro _ ⟨v, hv, rfl⟩; exact ((mem_perronSet_iff.mp hv).1 y hy).2⟩
      ⟨w, hw_mem, rfl⟩
  have hcont_φ₀ : ContinuousAt φ₀ z₀ := hφ₀_cd_at.continuousAt
  obtain ⟨r_c, hr_c_pos, hr_c_sub⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_φ₀.eventually (Ioi_mem_nhds (by rw [hφ₀_eq]; linarith : uSub z₀ - δ / 2 < φ₀ z₀))).and
      (Metric.ball_mem_nhds z₀ hr_b))
  have hnbhd_c : ball z₀ r_c ∈ lscNbhdSet K u z₀ :=
    ⟨Metric.isOpen_ball, Metric.mem_ball_self hr_c_pos, hu_bel.mono (image_mono inter_subset_right)⟩
  have hinf_le : sInf (u '' (ball z₀ r_c ∩ K)) ≤ uSub z₀ := sInf_le_lscEnvelope hz₀ hnbhd_c
  have hinf_lt : sInf (u '' (ball z₀ r_c ∩ K)) < uSub z₀ + δ / 2 := by linarith
  have hne_c : (u '' (ball z₀ r_c ∩ K)).Nonempty :=
    ⟨u z₀, z₀, ⟨Metric.mem_ball_self hr_c_pos, hz₀⟩, rfl⟩
  obtain ⟨_, ⟨y, ⟨hy_rc, hyK⟩, rfl⟩, huy_lt⟩ := exists_lt_of_csInf_lt hne_c hinf_lt
  have hy_rb : y ∈ ball z₀ r_b := (hr_c_sub hy_rc).2
  have hφy_gt : uSub z₀ - δ / 2 < φ₀ y := (hr_c_sub hy_rc).1
  have hwy_ge : φ₀ y + δ ≤ w y := by
    have hy_w : w y = max (u y) (φ₀ y + δ) := by
      dsimp only [w]; split_ifs; rfl
    rw [hy_w]; exact le_max_right _ _
  have hwy_le : w y ≤ u y := hw_le_u y hyK
  linarith

end PerronSupersolution

section PerronMethod

/-- Perron's method at fixed `ε > 0`: given `C^2` strict sub- and supersolutions `ψSub ≤ ψBar`
satisfying `\eqref{m.1}`–`\eqref{m.6}` and `\eqref{m.8}`, the Perron supremum `u` is a viscosity
solution of `(D_ε)` satisfying `ψSub ≤ u ≤ ψBar` on `closure (thinDomain Ω gMinus gPlus ε)`. -/
theorem perron_exists_thinViscositySolution {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {gMinus gPlus : SpatialVec N → ℝ}
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) {UgM UgP : Set (SpatialVec N)}
    (hUgM : IsOpen UgM) (hsubM : closure Ω ⊆ UgM) (hcdM : ContDiffOn ℝ 1 gMinus UgM)
    (hUgP : IsOpen UgP) (hsubP : closure Ω ⊆ UgP) (hcdP : ContDiffOn ℝ 1 gPlus UgP)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {ε L_g M_γ : ℝ} (hε : 0 < ε) (hLg : 0 ≤ L_g) (hMγ : 0 ≤ M_γ)
    (hprod : ε * L_g * M_γ < 1)
    (hfM : ∀ x ∈ closure Ω, ‖fderiv ℝ gMinus x‖ ≤ L_g)
    (hfP : ∀ x ∈ closure Ω, ‖fderiv ℝ gPlus x‖ ≤ L_g)
    (hK_sub : closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1))
    (hγP_cont : ContinuousOn γPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hγM_cont : ContinuousOn γMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβP_cont : ContinuousOn βPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβM_cont : ContinuousOn βMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβ_cont : ContinuousOn β (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hγ_snd : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
      (γPlus z).snd = 1 ∧ (γMinus z).snd = -1)
    (hγ_fst : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
      ‖(γPlus z).fst‖ ≤ M_γ ∧ ‖(γMinus z).fst‖ ≤ M_γ)
    {ψSub ψBar : ThinVec N → ℝ}
    (hψSub_cd : IsContDiffOnClosure 2 ψSub (closure (thinDomain Ω gMinus gPlus ε)))
    (hψBar_cd : IsContDiffOnClosure 2 ψBar (closure (thinDomain Ω gMinus gPlus ε)))
    (hψBar_top : ∀ z ∈ topBoundary Ω gPlus ε, 0 < ⟪γPlus z, ∇ ψBar z⟫_ℝ - βPlus z)
    (hψBar_bot : ∀ z ∈ bottomBoundary Ω gMinus ε, 0 < ⟪γMinus z, ∇ ψBar z⟫_ℝ - βMinus z)
    (hψBar_pde : ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      0 < bellmanIsaacsOp σ b c f z (ψBar z) (∇ ψBar z) (TauCeti.hessianOperator ψBar z))
    (hψBar_lat : ∀ z ∈ lateralBoundary Ω gMinus gPlus ε, β z < ψBar z)
    (hψSub_top : ∀ z ∈ topBoundary Ω gPlus ε, ⟪γPlus z, ∇ ψSub z⟫_ℝ - βPlus z < 0)
    (hψSub_bot : ∀ z ∈ bottomBoundary Ω gMinus ε, ⟪γMinus z, ∇ ψSub z⟫_ℝ - βMinus z < 0)
    (hψSub_pde : ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      bellmanIsaacsOp σ b c f z (ψSub z) (∇ ψSub z) (TauCeti.hessianOperator ψSub z) < 0)
    (hψSub_lat : ∀ z ∈ lateralBoundary Ω gMinus gPlus ε, ψSub z < β z)
    (hψ_le : ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), ψSub z ≤ ψBar z) :
    ∃ u : ThinVec N → ℝ,
      IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ∧
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), ψSub z ≤ u z ∧ u z ≤ ψBar z := by
  have hψSub_subsol := isThinViscositySubsolution_of_strictSubsolution hΩ hbdd hgM hgP hlt
    hUgM hsubM hcdM hUgP hsubP hcdP hreg hε hLg hMγ hprod hfM hfP hK_sub hγ_snd hγ_fst
    hψSub_cd hψSub_top hψSub_bot hψSub_pde hψSub_lat
  have hψSub_mem :
      ψSub ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar :=
    mem_perronSet_iff.mpr ⟨fun z hz ↦ ⟨le_rfl, hψ_le z hz⟩, hψSub_subsol⟩
  let K := closure (thinDomain Ω gMinus gPlus ε)
  let u : ThinVec N → ℝ :=
    fun z ↦ sSup ((fun v ↦ v z) ''
      perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)
  obtain ⟨huStar_mem, huStar_eq⟩ := uscEnvelope_sSup_perronSet_mem hbdd hgM hgP hlt hreg hε
    hK_sub hγP_cont hγM_cont hβP_cont hβM_cont hβ_cont hψSub_cd hψBar_cd hψSub_mem
  have hu_supersol := isThinViscositySupersolution_sSup_perronSet hΩ hbdd hgM hgP hlt
    hUgM hsubM hcdM hUgP hsubP hcdP hreg hε hLg hMγ hprod hfM hfP hK_sub hγP_cont hγM_cont
    hβP_cont hβM_cont hβ_cont hγ_snd hγ_fst hψSub_cd hψBar_cd hψBar_top hψBar_bot hψBar_pde
    hψBar_lat hψSub_mem
  have hu_sand : ∀ z ∈ K, ψSub z ≤ u z ∧ u z ≤ ψBar z := fun z hz ↦ by
    have h1 := huStar_eq hz
    change uscEnvelope K u z = u z at h1
    rw [← h1]; exact (mem_perronSet_iff.mp huStar_mem).1 z hz
  have hu_subsol :
      IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u := by
    obtain ⟨hb1, hb2, hsub⟩ := isThinViscositySubsolution_iff.mp (mem_perronSet_iff.mp huStar_mem).2
    have hK_comp : IsCompact K := isCompact_closure_thinDomain hbdd hgM hgP hlt hε
    obtain ⟨mSub, hmSub⟩ := hK_comp.bddBelow_image hψSub_cd.continuousOn
    obtain ⟨MBar, hMBar⟩ := hK_comp.bddAbove_image hψBar_cd.continuousOn
    have hu_bel : BddBelow (u '' K) := ⟨mSub, by
      rintro _ ⟨z, hz, rfl⟩; exact (hmSub ⟨z, hz, rfl⟩).trans (hu_sand z hz).1⟩
    have hu_abv : BddAbove (u '' K) := ⟨MBar, by
      rintro _ ⟨z, hz, rfl⟩; exact (hu_sand z hz).2.trans (hMBar ⟨z, hz, rfl⟩)⟩
    have huStar_idem : EqOn (uscEnvelope K (uscEnvelope K u)) (uscEnvelope K u) K :=
      uscEnvelope_eqOn_of_upperSemicontinuousOn hb1 hb2
        (upperSemicontinuousOn_uscEnvelope
          (isLocallyBoundedOn_of_bddBelow_of_bddAbove hu_bel hu_abv))
    rw [isThinViscositySubsolution_iff]
    refine ⟨hu_bel, hu_abv, fun z hz φ hφ htouch ↦ ?_⟩
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
    have htouch' : TauCeti.PDE.TouchesFromAboveOn K (uscEnvelope K (uscEnvelope K u)) φ z := by
      refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hz, by rw [huStar_idem hz, htouch.2.1], ?_⟩
      rw [eventually_nhdsWithin_iff] at htouch ⊢
      exact htouch.2.2.mono fun y hy hyK ↦ by rw [huStar_idem hyK]; exact hy hyK
    have hres := hsub z hz φ hφ htouch'
    rwa [huStar_idem hz] at hres
  exact ⟨u, isThinViscositySolution_iff.mpr ⟨hu_subsol, hu_supersol⟩, hu_sand⟩

/-- Conditional form of **Proposition `main.prop` (`\label{main.prop}`, Section 5)**: under the
standing hypotheses and existence of `C^2` strict supersolutions `ψBar ε` and strict subsolutions
`ψSub ε` satisfying `\eqref{m.1}`–`\eqref{m.8}`, there exist `ε₂ ∈ (0, ε₁)` and `C₀ > 0` such that
for every `ε ∈ (0, ε₂)`:
1. there exists a viscosity solution `u^ε` to `(D_ε)` satisfying `|u^ε| ≤ C₀` on
   `closure (thinDomain Ω gMinus gPlus ε)`; and
2. every viscosity solution `v^ε` to `(D_ε)` satisfies `|v^ε| ≤ C₀` on
   `closure (thinDomain Ω gMinus gPlus ε)`. -/
theorem perron_existence_and_bounds_of_strictBarriers {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus)
    {r ε₁ C : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hε₁ : ε₁ ∈ Ioo (0 : ℝ) 1) (hC : 0 < C)
    {ψBar ψSub : ℝ → ThinVec N → ℝ}
    (hψBar_cd : ∀ ε ∈ Ioo 0 ε₁,
      IsContDiffOnClosure 2 (ψBar ε) (thinProd (closure Ω) (Icc (-r) r)))
    (hψSub_cd : ∀ ε ∈ Ioo 0 ε₁,
      IsContDiffOnClosure 2 (ψSub ε) (thinProd (closure Ω) (Icc (-r) r)))
    (hψBar_top : ∀ ε ∈ Ioo 0 ε₁, ∀ z ∈ topBoundary Ω gPlus ε,
      0 < ⟪γPlus z, ∇ (ψBar ε) z⟫_ℝ - βPlus z)
    (hψBar_bot : ∀ ε ∈ Ioo 0 ε₁, ∀ z ∈ bottomBoundary Ω gMinus ε,
      0 < ⟪γMinus z, ∇ (ψBar ε) z⟫_ℝ - βMinus z)
    (hψBar_pde : ∀ ε ∈ Ioo 0 ε₁, ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      0 < bellmanIsaacsOp σ b c f z (ψBar ε z) (∇ (ψBar ε) z)
        (TauCeti.hessianOperator (ψBar ε) z))
    (hψSub_top : ∀ ε ∈ Ioo 0 ε₁, ∀ z ∈ topBoundary Ω gPlus ε,
      ⟪γPlus z, ∇ (ψSub ε) z⟫_ℝ - βPlus z < 0)
    (hψSub_bot : ∀ ε ∈ Ioo 0 ε₁, ∀ z ∈ bottomBoundary Ω gMinus ε,
      ⟪γMinus z, ∇ (ψSub ε) z⟫_ℝ - βMinus z < 0)
    (hψSub_pde : ∀ ε ∈ Ioo 0 ε₁, ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      bellmanIsaacsOp σ b c f z (ψSub ε z) (∇ (ψSub ε) z)
        (TauCeti.hessianOperator (ψSub ε) z) < 0)
    (hψ_bounds : ∀ ε ∈ Ioo 0 ε₁, ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      -C < ψSub ε z ∧ ψSub ε z < ψBar ε z ∧ ψBar ε z < C)
    (hψ_lat : ∀ ε ∈ Ioo 0 ε₁, ∀ z ∈ thinProd (frontier Ω) (Icc (-r) r),
      ψSub ε z < β z ∧ β z < ψBar ε z) :
    ∃ ε₂ ∈ Ioo (0 : ℝ) ε₁, ∃ C₀ > 0, ∀ ε ∈ Ioo 0 ε₂,
      (∃ u : ThinVec N → ℝ,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ∧
        ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |u z| ≤ C₀) ∧
      (∀ v : ThinVec N → ℝ,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v →
        ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ C₀) := by
  obtain ⟨hL, hM, hreg, hnonneg, hext, hbdy, _, _, hheight⟩ :=
    isStandingHypotheses_iff.mp hstand
  have hc1 : TauCeti.PDE.IsC1Domain hN Ω := (isExteriorSphereDomain_iff.mp hext).1
  have hΩ : IsOpen Ω := hc1.isOpen
  have hbdd : Bornology.IsBounded Ω := hc1.isBounded
  obtain ⟨hgM_cd, hgP_cd, hlt⟩ := isHeightRegularity_iff.mp hheight
  have hgM : ContinuousOn gMinus (closure Ω) := hgM_cd.continuousOn
  have hgP : ContinuousOn gPlus (closure Ω) := hgP_cd.continuousOn
  obtain ⟨hβ_cont, hγP_cont, hγM_cont, hβP_cont, hβM_cont, hγ_snd, _⟩ :=
    isBoundaryRegularity_iff.mp hbdy
  obtain ⟨ε₂, L_g, M_γ, UgM, UgP, hε₂, hLg1, hMγ1, hUgM, hsubM, hcdM, hUgP, hsubP, hcdP,
    hf_bounds, hγ_fst, hε_props⟩ := exists_small_eps_params hbdd hbdy hheight hr hε₁
  refine ⟨ε₂, hε₂, C, hC, fun ε ⟨hε0, hε_lt⟩ ↦ ?_⟩
  have hε_in1 : ε ∈ Ioo 0 ε₁ := ⟨hε0, hε_lt.trans hε₂.2⟩
  obtain ⟨hK_sub_r, hprod⟩ := hε_props ε ⟨hε0, hε_lt⟩
  have hK_sub_1 :
      closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := by
    intro z hz
    obtain ⟨hxcl, hlow, hhigh⟩ := mem_thinProd_iff.mp (hK_sub_r hz)
    have hr1 : 0 < r := hr.1
    have hr2 : r < 1 := hr.2
    exact mem_thinProd_iff.mpr ⟨hxcl, by linarith, by linarith⟩
  have hψBar_cd_K : IsContDiffOnClosure 2 (ψBar ε) (closure (thinDomain Ω gMinus gPlus ε)) := by
    obtain ⟨U, hU, hsubU, hcdU⟩ := isContDiffOnClosure_iff.mp (hψBar_cd ε hε_in1)
    exact isContDiffOnClosure_iff.mpr ⟨U, hU, hK_sub_r.trans hsubU, hcdU⟩
  have hψSub_cd_K : IsContDiffOnClosure 2 (ψSub ε) (closure (thinDomain Ω gMinus gPlus ε)) := by
    obtain ⟨U, hU, hsubU, hcdU⟩ := isContDiffOnClosure_iff.mp (hψSub_cd ε hε_in1)
    exact isContDiffOnClosure_iff.mpr ⟨U, hU, hK_sub_r.trans hsubU, hcdU⟩
  have hlat_K : ∀ z ∈ lateralBoundary Ω gMinus gPlus ε, ψSub ε z < β z ∧ β z < ψBar ε z := by
    intro z hzL
    obtain ⟨hxfr, hlow, hhigh⟩ := mem_lateralBoundary_iff.mp hzL
    have hzK : z ∈ closure (thinDomain Ω gMinus gPlus ε) := by
      rw [closure_thinDomain_eq hgM hgP hlt hε0]
      exact ⟨frontier_subset_closure hxfr, hlow, hhigh⟩
    obtain ⟨_, hr1, hr2⟩ := mem_thinProd_iff.mp (hK_sub_r hzK)
    exact hψ_lat ε hε_in1 z (mem_thinProd_iff.mpr ⟨hxfr, hr1, hr2⟩)
  obtain ⟨u, hu_sol, _⟩ := perron_exists_thinViscositySolution hΩ hbdd hgM hgP hlt
    hUgM hsubM hcdM hUgP hsubP hcdP hreg hε0 (zero_le_one.trans hLg1) (zero_le_one.trans hMγ1)
    hprod (fun x hx ↦ (hf_bounds x hx).1) (fun x hx ↦ (hf_bounds x hx).2) hK_sub_1
    hγP_cont hγM_cont hβP_cont hβM_cont hβ_cont hγ_snd hγ_fst
    hψSub_cd_K hψBar_cd_K (hψBar_top ε hε_in1) (hψBar_bot ε hε_in1) (hψBar_pde ε hε_in1)
    (fun z hz ↦ (hlat_K z hz).2) (hψSub_top ε hε_in1) (hψSub_bot ε hε_in1) (hψSub_pde ε hε_in1)
    (fun z hz ↦ (hlat_K z hz).1) (fun z hz ↦ (hψ_bounds ε hε_in1 z hz).2.1.le)
  have hbound_all : ∀ v : ThinVec N → ℝ,
      IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v →
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ C := by
    intro v hv_sol z hzK
    obtain ⟨hv_sub, hv_sup⟩ := isThinViscositySolution_iff.mp hv_sol
    obtain ⟨hb1, hb2, _⟩ := isThinViscositySubsolution_iff.mp hv_sub
    have hv_loc : IsLocallyBoundedOn v (closure (thinDomain Ω gMinus gPlus ε)) :=
      isLocallyBoundedOn_of_bddBelow_of_bddAbove hb1 hb2
    have h_low : ψSub ε z ≤ v z :=
      (le_lscEnvelope_of_strictSubsolution hΩ hbdd hgM hgP hlt hε0 hreg hnonneg hK_sub_1
        hψSub_cd_K (hψSub_top ε hε_in1) (hψSub_bot ε hε_in1) (hψSub_pde ε hε_in1)
        (fun z' hz' ↦ (hlat_K z' hz').1) hv_sup z hzK).trans (lscEnvelope_le hv_loc hzK)
    have h_high : v z ≤ ψBar ε z :=
      (le_uscEnvelope hv_loc hzK).trans
        (uscEnvelope_le_of_strictSupersolution hΩ hbdd hgM hgP hlt hε0 hreg hnonneg hK_sub_1
          hψBar_cd_K (hψBar_top ε hε_in1) (hψBar_bot ε hε_in1) (hψBar_pde ε hε_in1)
          (fun z' hz' ↦ (hlat_K z' hz').2) hv_sub z hzK)
    obtain ⟨hC1, _, hC2⟩ := hψ_bounds ε hε_in1 z hzK
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨⟨u, hu_sol, hbound_all u hu_sol⟩, hbound_all⟩

/-- Unconditional **Proposition `main.prop` (`\label{main.prop}`, Section 5)**: under the standing
hypotheses `IsStandingHypotheses`, there exist `ε₁ ∈ (0, 1)` and `C₀ > 0` such that for every
`ε ∈ (0, ε₁)`:
1. there exists a viscosity solution `u^ε` to `(D_ε)` on `closure (thinDomain Ω gMinus gPlus ε)`;
2. every viscosity solution `v^ε` to `(D_ε)` satisfies `|v^ε z| ≤ C₀` on
   `closure (thinDomain Ω gMinus gPlus ε)`. -/
theorem proposition_main {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus) :
    ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∃ C₀ > 0, ∀ ε ∈ Ioo 0 ε₁,
      (∃ u : ThinVec N → ℝ,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u) ∧
      (∀ v : ThinVec N → ℝ,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v →
        ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ C₀) := by
  obtain ⟨r, hr, ε₁, hε₁, C, hC, ψBar, ψSub, hbar⟩ := exists_strictBarriers_thinDomain hstand
  obtain ⟨ε₂, hε₂, C₀, hC₀, hprop⟩ := perron_existence_and_bounds_of_strictBarriers hstand hr hε₁ hC
    (fun ε hε ↦ (hbar ε hε).1) (fun ε hε ↦ (hbar ε hε).2.1)
    (fun ε hε ↦ (hbar ε hε).2.2.1) (fun ε hε ↦ (hbar ε hε).2.2.2.1)
    (fun ε hε ↦ (hbar ε hε).2.2.2.2.1) (fun ε hε ↦ (hbar ε hε).2.2.2.2.2.1)
    (fun ε hε ↦ (hbar ε hε).2.2.2.2.2.2.1) (fun ε hε ↦ (hbar ε hε).2.2.2.2.2.2.2.1)
    (fun ε hε ↦ (hbar ε hε).2.2.2.2.2.2.2.2.1) (fun ε hε ↦ (hbar ε hε).2.2.2.2.2.2.2.2.2)
  refine ⟨ε₂, ⟨hε₂.1, hε₂.2.trans hε₁.2⟩, C₀, hC₀, fun ε hε ↦ ?_⟩
  obtain ⟨⟨u, hu, _⟩, hbound⟩ := hprop ε hε
  exact ⟨⟨u, hu⟩, hbound⟩

end PerronMethod

end Papers.arxiv_2604_05578
